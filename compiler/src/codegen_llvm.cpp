// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

#include "codegen_llvm.hpp"

#include "ta/format_v0.h"
#include "ta_runtime/format.h"
#include "ta_runtime/obj.h"

#include <elf.h>
#include <llvm-c/Analysis.h>
#include <llvm-c/Core.h>
#include <llvm-c/Target.h>
#include <llvm-c/TargetMachine.h>

#include <algorithm>
#include <cstring>
#include <map>
#include <set>
#include <unordered_map>

namespace ta_comp {

namespace {

bool append_ta_obj_section(const std::vector<uint8_t> &in_elf,
                           const uint8_t *sec_data, size_t sec_len,
                           std::vector<uint8_t> &out_elf,
                           std::string &out_err) {
  if (in_elf.size() < sizeof(Elf64_Ehdr)) {
    out_err = "LLVM emitted invalid ELF64 object";
    return false;
  }
  Elf64_Ehdr ehdr{};
  std::memcpy(&ehdr, in_elf.data(), sizeof(ehdr));
  if (ehdr.e_shnum == 0 || ehdr.e_shentsize != sizeof(Elf64_Shdr) ||
      ehdr.e_shstrndx >= ehdr.e_shnum) {
    out_err = "LLVM emitted ELF64 without valid section table";
    return false;
  }

  std::vector<Elf64_Shdr> shdrs(ehdr.e_shnum);
  std::memcpy(shdrs.data(), in_elf.data() + ehdr.e_shoff,
              static_cast<size_t>(ehdr.e_shnum) * sizeof(Elf64_Shdr));
  const auto &old_shstr = shdrs[ehdr.e_shstrndx];
  std::vector<uint8_t> shstrtab(
      in_elf.begin() + static_cast<std::ptrdiff_t>(old_shstr.sh_offset),
      in_elf.begin() + static_cast<std::ptrdiff_t>(old_shstr.sh_offset + old_shstr.sh_size));
  if (shstrtab.empty() || shstrtab.back() != '\0') shstrtab.push_back('\0');

  out_elf = in_elf;
  auto align8 = [&]() {
    while (out_elf.size() % 8 != 0) out_elf.push_back(0);
  };

  align8();
  Elf64_Off obj_off = out_elf.size();
  out_elf.insert(out_elf.end(), sec_data, sec_data + sec_len);

  Elf64_Word name_off = static_cast<Elf64_Word>(shstrtab.size());
  const std::string sname = TA_SEC_OBJ;
  shstrtab.insert(shstrtab.end(), sname.begin(), sname.end());
  shstrtab.push_back('\0');

  Elf64_Shdr nsh{};
  nsh.sh_name = name_off;
  nsh.sh_type = SHT_PROGBITS;
  nsh.sh_flags = 0;
  nsh.sh_offset = obj_off;
  nsh.sh_size = sec_len;
  nsh.sh_addralign = 8;
  shdrs.push_back(nsh);

  align8();
  shdrs[ehdr.e_shstrndx].sh_offset = out_elf.size();
  shdrs[ehdr.e_shstrndx].sh_size = shstrtab.size();
  out_elf.insert(out_elf.end(), shstrtab.begin(), shstrtab.end());

  align8();
  ehdr.e_shoff = out_elf.size();
  ehdr.e_shnum = static_cast<Elf64_Half>(shdrs.size());
  size_t sht_pos = out_elf.size();
  out_elf.resize(sht_pos + shdrs.size() * sizeof(Elf64_Shdr));
  std::memcpy(out_elf.data() + sht_pos, shdrs.data(), shdrs.size() * sizeof(Elf64_Shdr));
  std::memcpy(out_elf.data(), &ehdr, sizeof(ehdr));
  return true;
}

class llvm_emitter {
public:
  llvm_emitter(const sema_result &sema, const compile_options &opts)
      : sema_(sema), opts_(opts) {}

  compile_output emit() {
    compile_output out;
    out.module_name = sema_.module_name;

    static bool targets_inited = false;
    if (!targets_inited) {
      LLVMInitializeX86TargetInfo();
      LLVMInitializeX86Target();
      LLVMInitializeX86TargetMC();
      LLVMInitializeX86AsmPrinter();
      targets_inited = true;
    }

    ctx_ = LLVMContextCreate();
    mod_ = LLVMModuleCreateWithNameInContext(sema_.module_name.c_str(), ctx_);
    builder_ = LLVMCreateBuilderInContext(ctx_);

    const char *triple = "x86_64-unknown-linux-gnu";
    LLVMSetTarget(mod_, triple);

    build_llvm_types();
    declare_error_slots();
    declare_functions();

    for (const auto &sf : sema_.functions) {
      if (sf.is_extern) continue;
      if (!emit_function_body(sf)) {
        cleanup();
        out.error = err_;
        return out;
      }
      if (sf.is_test) {
        out.tests.push_back({sf.elf_symbol, sf.test_title});
      }
    }

    char *ver_err = nullptr;
    if (LLVMVerifyModule(mod_, LLVMReturnStatusAction, &ver_err) != 0) {
      out.error = std::string("LLVM IR verification failed: ") + (ver_err ? ver_err : "");
      if (ver_err) LLVMDisposeMessage(ver_err);
      cleanup();
      return out;
    }
    if (ver_err) LLVMDisposeMessage(ver_err);

    if (opts_.emit_llvm_ir) {
      char *ir_txt = LLVMPrintModuleToString(mod_);
      if (ir_txt) {
        out.llvm_ir = ir_txt;
        LLVMDisposeMessage(ir_txt);
      }
    }

    // Emit PIC ELF64 .o into memory buffer
    LLVMTargetRef target = nullptr;
    char *t_err = nullptr;
    if (LLVMGetTargetFromTriple(triple, &target, &t_err) != 0) {
      out.error = std::string("LLVM target lookup failed: ") + (t_err ? t_err : "");
      if (t_err) LLVMDisposeMessage(t_err);
      cleanup();
      return out;
    }
    if (t_err) LLVMDisposeMessage(t_err);

    LLVMTargetMachineRef tm = LLVMCreateTargetMachine(
        target, triple, "x86-64", "",
        LLVMCodeGenLevelDefault, LLVMRelocPIC, LLVMCodeModelDefault);
    if (!tm) {
      out.error = "failed to create LLVM target machine";
      cleanup();
      return out;
    }

    LLVMTargetDataRef dl = LLVMCreateTargetDataLayout(tm);
    LLVMSetModuleDataLayout(mod_, dl);

    LLVMMemoryBufferRef obj_buf = nullptr;
    char *emit_err = nullptr;
    if (LLVMTargetMachineEmitToMemoryBuffer(tm, mod_, LLVMObjectFile, &emit_err, &obj_buf) != 0) {
      out.error = std::string("LLVM object emission failed: ") + (emit_err ? emit_err : "");
      if (emit_err) LLVMDisposeMessage(emit_err);
      LLVMDisposeTargetData(dl);
      LLVMDisposeTargetMachine(tm);
      cleanup();
      return out;
    }
    if (emit_err) LLVMDisposeMessage(emit_err);

    const char *raw_ptr = LLVMGetBufferStart(obj_buf);
    size_t raw_len = LLVMGetBufferSize(obj_buf);
    std::vector<uint8_t> raw_elf(reinterpret_cast<const uint8_t *>(raw_ptr),
                                 reinterpret_cast<const uint8_t *>(raw_ptr) + raw_len);

    LLVMDisposeMemoryBuffer(obj_buf);
    LLVMDisposeTargetData(dl);
    LLVMDisposeTargetMachine(tm);
    cleanup();

    // Build .ta.obj ("TAOB") metadata section and wrap into TAELF .taobj
    std::vector<ta_obj_export_frag_spec_t> exps;
    for (const auto &sf : sema_.functions) {
      if (!sf.export_block.empty()) {
        exps.push_back({sf.export_block.c_str(),
                        sf.export_abi.empty() ? TA_ABI_PROFILE_STD : sf.export_abi.c_str(),
                        sf.export_name.c_str(),
                        sf.elf_symbol.c_str()});
      }
    }

    std::vector<ta_obj_import_req_spec_t> imps;
    for (const auto &req : sema_.import_reqs) {
      ta_obj_import_req_spec_t r{};
      r.alias = req.alias.c_str();
      r.block = req.block.c_str();
      std::memcpy(r.expected_api_hash, req.expected_api_hash.data(), TA_HASH_SIZE);
      r.fn_idx = req.fn_idx;
      r.fn_name = req.fn_name.c_str();
      r.local_sym = req.local_sym.c_str();
      imps.push_back(r);
    }

    std::vector<ta_obj_link_id_req_spec_t> err_lids;
    for (const auto &ed : sema_.errors) {
      ta_obj_link_id_req_spec_t lr{};
      lr.domain_key = ed.export_block.empty() ? "__ta_err_int" : "__ta_err_own";
      lr.entity_key = ed.path.c_str();
      lr.target_sym = ed.slot_symbol.c_str();
      lr.target_offset = 0;
      lr.is_domain_count = 0;
      err_lids.push_back(lr);
    }

    std::vector<const char *> dep_ptrs;
    for (const auto &d : opts_.dep_libs) dep_ptrs.push_back(d.c_str());

    ta_obj_meta_build_input_t min{};
    min.kind = TA_OBJ_KIND_TAOBJ;
    min.target_triplet = opts_.target_triplet.c_str();
    min.compiler_id = opts_.compiler_id.c_str();
    min.module_or_lib_id = sema_.module_name.c_str();
    min.export_frags = exps.empty() ? nullptr : exps.data();
    min.export_frag_count = static_cast<uint32_t>(exps.size());
    min.import_reqs = imps.empty() ? nullptr : imps.data();
    min.import_req_count = static_cast<uint32_t>(imps.size());
    min.link_id_reqs = err_lids.empty() ? nullptr : err_lids.data();
    min.link_id_req_count = static_cast<uint32_t>(err_lids.size());
    min.dep_libs = dep_ptrs.empty() ? nullptr : dep_ptrs.data();
    min.dep_lib_count = static_cast<uint32_t>(dep_ptrs.size());

    ta_buf_t meta_buf{};
    ta_status_t st = ta_build_obj_meta(&min, &meta_buf);
    if (st != TA_OK) {
      out.error = std::string("failed to build .ta.obj: ") + ta_status_str(st);
      return out;
    }

    std::string wrap_err;
    bool wrapped = append_ta_obj_section(raw_elf, meta_buf.data, meta_buf.len,
                                         out.taobj_bytes, wrap_err);
    ta_buf_free(&meta_buf);
    if (!wrapped) {
      out.error = wrap_err;
      return out;
    }

    ta_obj_verify_result_t vres{};
    st = ta_verify_obj_bytes(out.taobj_bytes.data(), out.taobj_bytes.size(), nullptr, &vres);
    ta_obj_verify_result_free(&vres);
    if (st != TA_OK) {
      out.error = std::string("emitted .taobj failed TAELF self-verification: ") + ta_status_str(st);
      return out;
    }

    // Build canonical .taexp export blocks for every public export block
    if (!build_exported_taexps(out.exports, out.error)) {
      return out;
    }

    return out;
  }

private:
  const sema_result &sema_;
  const compile_options &opts_;
  LLVMContextRef ctx_ = nullptr;
  LLVMModuleRef mod_ = nullptr;
  LLVMBuilderRef builder_ = nullptr;
  std::string err_;

  std::vector<LLVMTypeRef> llvm_types_;
  std::unordered_map<std::string, LLVMValueRef> fn_vals_;
  std::unordered_map<std::string, LLVMTypeRef> fn_types_;
  std::unordered_map<std::string, const sem_fn *> fn_by_sym_;
  std::unordered_map<std::string, LLVMValueRef> err_globals_;

  // Per-function codegen state
  const sem_fn *cur_fn_ = nullptr;
  const std::unordered_map<const expr *, expr_info> *cur_einfo_ = nullptr;
  const std::unordered_map<const stmt *, stmt_info> *cur_sinfo_ = nullptr;
  LLVMValueRef cur_llvm_fn_ = nullptr;
  std::vector<std::unordered_map<std::string, std::pair<LLVMValueRef, uint32_t>>> locals_;
  std::vector<std::pair<LLVMBasicBlockRef, LLVMBasicBlockRef>> loop_stack_; // (continue_bb, break_bb)

  void cleanup() {
    if (builder_) LLVMDisposeBuilder(builder_);
    if (mod_) LLVMDisposeModule(mod_);
    if (ctx_) LLVMContextDispose(ctx_);
    builder_ = nullptr;
    mod_ = nullptr;
    ctx_ = nullptr;
  }

  LLVMTypeRef ptr_type() { return LLVMPointerTypeInContext(ctx_, 0); }

  LLVMTypeRef view_struct_type() {
    LLVMTypeRef elems[2] = {ptr_type(), LLVMInt64TypeInContext(ctx_)};
    return LLVMStructTypeInContext(ctx_, elems, 2, 0);
  }

  LLVMValueRef get_trap_fn() {
    LLVMValueRef f = LLVMGetNamedFunction(mod_, "llvm.trap");
    if (!f) {
      LLVMTypeRef fty = LLVMFunctionType(LLVMVoidTypeInContext(ctx_), nullptr, 0, 0);
      f = LLVMAddFunction(mod_, "llvm.trap", fty);
    }
    return f;
  }

  void emit_runtime_trap(const char *bb_prefix) {
    if (cur_fn_ && cur_fn_->is_test) {
      LLVMBuildRet(builder_, LLVMConstInt(LLVMInt32TypeInContext(ctx_), 2, 0));
    } else {
      LLVMTypeRef fty = LLVMFunctionType(LLVMVoidTypeInContext(ctx_), nullptr, 0, 0);
      LLVMBuildCall2(builder_, fty, get_trap_fn(), nullptr, 0, "");
      LLVMBuildUnreachable(builder_);
    }
    (void)bb_prefix;
  }

  void emit_bounds_check(LLVMValueRef idx_val, LLVMValueRef len_val) {
    LLVMValueRef ok_cond = LLVMBuildICmp(builder_, LLVMIntULT, idx_val, len_val, "in_bounds");
    LLVMBasicBlockRef fail_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "oob.trap");
    LLVMBasicBlockRef ok_bb   = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "oob.ok");
    LLVMBuildCondBr(builder_, ok_cond, ok_bb, fail_bb);
    LLVMPositionBuilderAtEnd(builder_, fail_bb);
    emit_runtime_trap("oob");
    LLVMPositionBuilderAtEnd(builder_, ok_bb);
  }

  LLVMValueRef make_view_value(LLVMValueRef ptr_val, LLVMValueRef len_val) {
    LLVMValueRef agg = LLVMGetUndef(view_struct_type());
    agg = LLVMBuildInsertValue(builder_, agg, ptr_val, 0, "v.ptr");
    agg = LLVMBuildInsertValue(builder_, agg, len_val, 1, "v.len");
    return agg;
  }

  void build_llvm_types() {
    llvm_types_.resize(sema_.types.size(), nullptr);
    std::vector<bool> body_done(sema_.types.size(), false);

    // Pass 1: primitives, views, and named struct forward declarations
    for (size_t i = 0; i < sema_.types.size(); ++i) {
      const auto &t = sema_.types[i];
      switch (t.kind) {
        case sem_type_kind::unit:    llvm_types_[i] = LLVMVoidTypeInContext(ctx_); body_done[i] = true; break;
        case sem_type_kind::bool_t:  llvm_types_[i] = LLVMInt1TypeInContext(ctx_); body_done[i] = true; break;
        case sem_type_kind::i8:
        case sem_type_kind::u8:      llvm_types_[i] = LLVMInt8TypeInContext(ctx_); body_done[i] = true; break;
        case sem_type_kind::i16:
        case sem_type_kind::u16:     llvm_types_[i] = LLVMInt16TypeInContext(ctx_); body_done[i] = true; break;
        case sem_type_kind::i32:
        case sem_type_kind::u32:
        case sem_type_kind::error_t: llvm_types_[i] = LLVMInt32TypeInContext(ctx_); body_done[i] = true; break;
        case sem_type_kind::i64:
        case sem_type_kind::u64:
        case sem_type_kind::usize:
        case sem_type_kind::isize:   llvm_types_[i] = LLVMInt64TypeInContext(ctx_); body_done[i] = true; break;
        case sem_type_kind::f32:     llvm_types_[i] = LLVMFloatTypeInContext(ctx_); body_done[i] = true; break;
        case sem_type_kind::f64:     llvm_types_[i] = LLVMDoubleTypeInContext(ctx_); body_done[i] = true; break;
        case sem_type_kind::pointer: llvm_types_[i] = ptr_type(); body_done[i] = true; break;
        case sem_type_kind::view_t:  llvm_types_[i] = view_struct_type(); body_done[i] = true; break;
        case sem_type_kind::variant_t: {
          // Match SysV AMD64 ABI packing: <=8 bytes in single integer register,
          // 9..16 bytes in two 64-bit registers, >16 bytes as aligned array.
          if (t.size <= 1) {
            llvm_types_[i] = LLVMInt8TypeInContext(ctx_);
          } else if (t.size <= 2) {
            llvm_types_[i] = LLVMInt16TypeInContext(ctx_);
          } else if (t.size <= 4) {
            llvm_types_[i] = LLVMInt32TypeInContext(ctx_);
          } else if (t.size <= 8) {
            llvm_types_[i] = LLVMInt64TypeInContext(ctx_);
          } else if (t.size <= 16) {
            LLVMTypeRef two[2] = {LLVMInt64TypeInContext(ctx_), LLVMInt64TypeInContext(ctx_)};
            llvm_types_[i] = LLVMStructTypeInContext(ctx_, two, 2, 0);
          } else {
            uint64_t cnt = (t.size + 7u) / 8u;
            llvm_types_[i] = LLVMArrayType2(LLVMInt64TypeInContext(ctx_), cnt);
          }
          body_done[i] = true;
          break;
        }
        case sem_type_kind::class_t:
        case sem_type_kind::tuple_t:
          llvm_types_[i] = LLVMStructCreateNamed(ctx_, t.name.c_str());
          break;
        case sem_type_kind::array_t:
          break;
      }
    }

    // Pass 2: recursively resolve array_t and struct bodies in dependency order
    auto ensure_type = [&](auto &self_rec, size_t idx) -> LLVMTypeRef {
      if (body_done[idx]) return llvm_types_[idx];
      body_done[idx] = true;
      const auto &t = sema_.types[idx];
      if (t.kind == sem_type_kind::array_t) {
        LLVMTypeRef ety = self_rec(self_rec, t.elem_type_id);
        llvm_types_[idx] = LLVMArrayType2(ety, t.array_len);
        return llvm_types_[idx];
      }
      if (t.kind == sem_type_kind::class_t || t.kind == sem_type_kind::tuple_t) {
        std::vector<LLVMTypeRef> fts;
        for (const auto &f : t.fields) {
          fts.push_back(self_rec(self_rec, f.type_id));
        }
        LLVMStructSetBody(llvm_types_[idx], fts.empty() ? nullptr : fts.data(),
                          static_cast<unsigned>(fts.size()), 0);
        return llvm_types_[idx];
      }
      return llvm_types_[idx];
    };
    for (size_t i = 0; i < sema_.types.size(); ++i) {
      ensure_type(ensure_type, i);
    }
  }

  void declare_error_slots() {
    LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx_);
    for (const auto &ed : sema_.errors) {
      LLVMValueRef g = LLVMAddGlobal(mod_, i32_ty, ed.slot_symbol.c_str());
      LLVMSetInitializer(g, LLVMConstInt(i32_ty, 0, 0));
      LLVMSetSection(g, TA_SEC_ERROR_SLOTS);
      LLVMSetAlignment(g, 4);
      err_globals_[ed.slot_symbol] = g;
    }
  }

  LLVMTypeRef variant_tag_llvm_type(uint8_t tag_bytes) {
    if (tag_bytes == 1) return LLVMInt8TypeInContext(ctx_);
    if (tag_bytes == 2) return LLVMInt16TypeInContext(ctx_);
    return LLVMInt32TypeInContext(ctx_);
  }

  LLVMValueRef maybe_wrap_variant(LLVMValueRef val, uint32_t actual_tid, uint32_t expected_tid) {
    if (actual_tid == expected_tid) return val;
    const auto &vt = sema_.types[expected_tid];
    if (vt.kind != sem_type_kind::variant_t) return val;
    int alt_idx = -1;
    for (size_t i = 0; i < vt.variant_alts.size(); ++i) {
      if (vt.variant_alts[i] == actual_tid) { alt_idx = static_cast<int>(i); break; }
    }
    if (alt_idx < 0) return val;

    LLVMValueRef slot = create_entry_alloca(expected_tid, "var.wrap");
    LLVMBuildStore(builder_, LLVMConstNull(llvm_types_[expected_tid]), slot);
    if (vt.variant_tag_bytes > 0) {
      LLVMTypeRef tty = variant_tag_llvm_type(vt.variant_tag_bytes);
      LLVMBuildStore(builder_, LLVMConstInt(tty, static_cast<unsigned long long>(alt_idx), 0), slot);
    }
    if (sema_.types[actual_tid].kind != sem_type_kind::unit && val) {
      LLVMValueRef off_v = LLVMConstInt(LLVMInt64TypeInContext(ctx_), vt.variant_payload_off, 0);
      LLVMValueRef pptr = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), slot, &off_v, 1, "var.pay");
      LLVMBuildStore(builder_, val, pptr);
    }
    return LLVMBuildLoad2(builder_, llvm_types_[expected_tid], slot, "var.val");
  }

  LLVMValueRef emit_variant_read_tag(LLVMValueRef var_ptr, uint32_t vtid) {
    const auto &vt = sema_.types[vtid];
    LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx_);
    if (vt.variant_tag_bytes == 0) return LLVMConstInt(i32_ty, 0, 0);
    LLVMTypeRef tty = variant_tag_llvm_type(vt.variant_tag_bytes);
    LLVMValueRef raw = LLVMBuildLoad2(builder_, tty, var_ptr, "v.tag");
    if (vt.variant_tag_bytes < 4) return LLVMBuildZExt(builder_, raw, i32_ty, "v.tag32");
    return raw;
  }

  LLVMValueRef emit_variant_extract_payload(LLVMValueRef var_ptr, uint32_t vtid, uint32_t alt_tid) {
    if (sema_.types[alt_tid].kind == sem_type_kind::unit) return nullptr;
    const auto &vt = sema_.types[vtid];
    LLVMValueRef off_v = LLVMConstInt(LLVMInt64TypeInContext(ctx_), vt.variant_payload_off, 0);
    LLVMValueRef pptr = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), var_ptr, &off_v, 1, "v.pay");
    return LLVMBuildLoad2(builder_, llvm_types_[alt_tid], pptr, "v.val");
  }

  void declare_functions() {
    unsigned nounwind_kind = LLVMGetEnumAttributeKindForName("nounwind", 8);
    for (const auto &sf : sema_.functions) {
      if (sf.is_extern && !sf.is_used) continue;
      std::vector<LLVMTypeRef> ptypes;
      for (const auto &p : sf.params) {
        ptypes.push_back((p.is_this || p.is_mut) ? ptr_type() : llvm_types_[p.type_id]);
      }
      LLVMTypeRef fty = LLVMFunctionType(llvm_types_[sf.ret_type_id],
                                         ptypes.empty() ? nullptr : ptypes.data(),
                                         static_cast<unsigned>(ptypes.size()), 0);
      LLVMValueRef fn = LLVMAddFunction(mod_, sf.elf_symbol.c_str(), fty);
      if (nounwind_kind != 0) {
        LLVMAttributeRef attr = LLVMCreateEnumAttribute(ctx_, nounwind_kind, 0);
        LLVMAddAttributeAtIndex(fn, LLVMAttributeFunctionIndex, attr);
      }
      fn_vals_[sf.elf_symbol] = fn;
      fn_types_[sf.elf_symbol] = fty;
      fn_by_sym_[sf.elf_symbol] = &sf;
    }
  }

  bool build_exported_taexps(std::vector<emitted_export_block> &out_exps, std::string &out_err) {
    struct block_group {
      std::string abi = "std";
      std::vector<const sem_fn *> fns;
      std::set<uint32_t> user_tids;
    };
    std::map<std::string, block_group> blocks;

    auto collect_type_rec = [&](auto &self_rec, uint32_t tid, std::set<uint32_t> &set) -> void {
      if (tid <= TA_TYPE_BUILTIN_MAX_DEFINED) return;
      if (set.count(tid)) return;
      set.insert(tid);
      const auto &t = sema_.types[tid];
      if (t.kind == sem_type_kind::view_t || t.kind == sem_type_kind::array_t) {
        self_rec(self_rec, t.elem_type_id, set);
      } else if (t.kind == sem_type_kind::variant_t) {
        for (uint32_t atid : t.variant_alts) {
          self_rec(self_rec, atid, set);
        }
      } else if (t.kind == sem_type_kind::class_t || t.kind == sem_type_kind::tuple_t) {
        for (const auto &f : t.fields) {
          self_rec(self_rec, f.type_id, set);
        }
      }
    };

    for (uint32_t tid = 0; tid < sema_.types.size(); ++tid) {
      const auto &t = sema_.types[tid];
      if (!t.export_block.empty() && t.export_block != "ta_test") {
        auto &bg = blocks[t.export_block];
        if (!t.abi_profile.empty() && t.abi_profile != "native") bg.abi = t.abi_profile;
        collect_type_rec(collect_type_rec, tid, bg.user_tids);
      }
    }

    for (const auto &sf : sema_.functions) {
      if (sf.export_block.empty() || sf.is_test || sf.export_block == "ta_test") continue;
      auto &bg = blocks[sf.export_block];
      if (!sf.export_abi.empty()) bg.abi = sf.export_abi;
      bg.fns.push_back(&sf);
      collect_type_rec(collect_type_rec, sf.ret_type_id, bg.user_tids);
      for (const auto &p : sf.params) {
        collect_type_rec(collect_type_rec, p.type_id, bg.user_tids);
      }
    }

    for (const auto &[blk_name, bg] : blocks) {
      // Sort user types canonically by export name -> TypeId = TA_TYPE_USER_BASE + i
      std::vector<std::pair<std::string, uint32_t>> named_types;
      for (uint32_t tid : bg.user_tids) {
        const auto &t = sema_.types[tid];
        std::string ename = t.export_name.empty() ? t.name : t.export_name;
        named_types.push_back({ename, tid});
      }
      std::sort(named_types.begin(), named_types.end(),
                [](const auto &a, const auto &b) { return a.first < b.first; });

      std::unordered_map<uint32_t, uint32_t> local_to_wire;
      for (size_t i = 0; i < named_types.size(); ++i) {
        local_to_wire[named_types[i].second] = TA_TYPE_USER_BASE + static_cast<uint32_t>(i);
      }

      auto map_tid = [&](uint32_t ltid) -> uint32_t {
        if (ltid <= TA_TYPE_BUILTIN_MAX_DEFINED) return ltid;
        return local_to_wire.at(ltid);
      };

      std::vector<std::vector<ta_type_field_spec_t>> field_storage(named_types.size());
      std::vector<std::vector<uint32_t>> alt_storage(named_types.size());
      std::vector<ta_type_spec_t> type_specs(named_types.size());
      for (size_t i = 0; i < named_types.size(); ++i) {
        const auto &t = sema_.types[named_types[i].second];
        ta_type_spec_t ts{};
        ts.name = named_types[i].first.c_str();
        if (t.kind == sem_type_kind::view_t) {
          ts.kind = TA_TYPE_KIND_VIEW;
          ts.size = 16;
          ts.align = 8;
          ts.elem_type_id = map_tid(t.elem_type_id);
          ts.is_mut = t.is_mut_view ? 1 : 0;
        } else if (t.kind == sem_type_kind::variant_t) {
          auto &as = alt_storage[i];
          as.reserve(t.variant_alts.size());
          for (uint32_t atid : t.variant_alts) as.push_back(map_tid(atid));
          ts.kind = TA_TYPE_KIND_VARIANT;
          ts.size = t.size;
          ts.align = t.align ? t.align : 1u;
          ts.tag_bytes = t.variant_tag_bytes;
          ts.payload_off = t.variant_payload_off;
          ts.alt_type_ids = as.empty() ? nullptr : as.data();
          ts.alt_count = static_cast<uint32_t>(as.size());
        } else {
          auto &fs = field_storage[i];
          fs.reserve(t.fields.size());
          for (const auto &f : t.fields) {
            fs.push_back({t.kind == sem_type_kind::class_t ? f.name.c_str() : "",
                          map_tid(f.type_id), f.offset});
          }
          ts.kind = (t.kind == sem_type_kind::class_t) ? TA_TYPE_KIND_CLASS : TA_TYPE_KIND_TUPLE;
          ts.abi_profile = (t.kind == sem_type_kind::class_t && !t.abi_profile.empty())
                               ? t.abi_profile.c_str()
                               : nullptr;
          ts.size = t.size;
          ts.align = t.align ? t.align : 1u;
          ts.fields = fs.empty() ? nullptr : fs.data();
          ts.field_count = static_cast<uint32_t>(fs.size());
        }
        type_specs[i] = ts;
      }

      std::vector<std::vector<ta_fn_param_spec_t>> param_storage(bg.fns.size());
      std::vector<ta_fn_spec_t> fn_specs(bg.fns.size());
      for (size_t i = 0; i < bg.fns.size(); ++i) {
        const sem_fn *sf = bg.fns[i];
        auto &ps = param_storage[i];
        ps.reserve(sf->params.size());
        for (const auto &p : sf->params) {
          ps.push_back({map_tid(p.type_id),
                        static_cast<uint8_t>(p.is_mut ? TA_PASS_MUT_BORROW : TA_PASS_BORROW)});
        }
        ta_fn_spec_t fs{};
        fs.name = sf->export_name.c_str();
        fs.calling_conv = nullptr;
        fs.flags = 0;
        fs.ret_type_id = map_tid(sf->ret_type_id);
        fs.params = ps.empty() ? nullptr : ps.data();
        fs.param_count = static_cast<uint32_t>(ps.size());
        fn_specs[i] = fs;
      }

      std::vector<const char *> pub_errs;
      for (const auto &ed : sema_.errors) {
        if (ed.export_block == blk_name) pub_errs.push_back(ed.path.c_str());
      }

      ta_export_build_input_t ein{};
      ein.target_triplet = opts_.target_triplet.c_str();
      ein.abi_profile = bg.abi.c_str();
      ein.target_cc = TA_CC_SYSV_AMD64;
      ein.types = type_specs.empty() ? nullptr : type_specs.data();
      ein.type_count = static_cast<uint32_t>(type_specs.size());
      ein.fns = fn_specs.empty() ? nullptr : fn_specs.data();
      ein.fn_count = static_cast<uint32_t>(fn_specs.size());
      ein.pub_errors = pub_errs.empty() ? nullptr : pub_errs.data();
      ein.pub_error_count = static_cast<uint32_t>(pub_errs.size());

      ta_buf_t ebuf{};
      uint8_t api_hash[TA_HASH_SIZE]{};
      ta_status_t st = ta_build_export_block(&ein, &ebuf, api_hash);
      if (st != TA_OK) {
        out_err = "failed to build .taexp for export '" + blk_name + "': " + ta_status_str(st);
        return false;
      }

      // Self-verify canonical TAEX
      ta_export_view_t vchk{};
      st = ta_parse_export_block(ebuf.data, ebuf.len, &vchk);
      ta_export_view_free(&vchk);
      if (st != TA_OK) {
        ta_buf_free(&ebuf);
        out_err = "emitted .taexp for '" + blk_name + "' failed self-verification: " + ta_status_str(st);
        return false;
      }

      emitted_export_block eb;
      eb.block_name = blk_name;
      eb.abi_profile = bg.abi;
      eb.taexp_bytes.assign(ebuf.data, ebuf.data + ebuf.len);
      std::memcpy(eb.api_hash.data(), api_hash, TA_HASH_SIZE);
      ta_buf_free(&ebuf);
      out_exps.push_back(std::move(eb));
    }
    return true;
  }

  LLVMValueRef create_entry_alloca(uint32_t tid, const std::string &name) {
    LLVMBasicBlockRef cur_bb = LLVMGetInsertBlock(builder_);
    LLVMBasicBlockRef entry = LLVMGetEntryBasicBlock(cur_llvm_fn_);
    LLVMValueRef first = LLVMGetFirstInstruction(entry);
    if (first) LLVMPositionBuilderBefore(builder_, first);
    else LLVMPositionBuilderAtEnd(builder_, entry);
    LLVMValueRef a = LLVMBuildAlloca(builder_, llvm_types_[tid], name.c_str());
    LLVMPositionBuilderAtEnd(builder_, cur_bb);
    return a;
  }

  std::pair<LLVMValueRef, uint32_t> lookup_local(const std::string &name) {
    for (auto it = locals_.rbegin(); it != locals_.rend(); ++it) {
      auto fit = it->find(name);
      if (fit != it->end()) return fit->second;
    }
    return {nullptr, 0};
  }

  bool block_terminated() {
    LLVMBasicBlockRef bb = LLVMGetInsertBlock(builder_);
    return LLVMGetBasicBlockTerminator(bb) != nullptr;
  }

  bool emit_function_body(const sem_fn &sf) {
    cur_fn_ = &sf;
    cur_llvm_fn_ = fn_vals_.at(sf.elf_symbol);
    auto eit = sema_.fn_expr_info.find(sf.elf_symbol);
    auto sit = sema_.fn_stmt_info.find(sf.elf_symbol);
    cur_einfo_ = (eit != sema_.fn_expr_info.end()) ? &eit->second : nullptr;
    cur_sinfo_ = (sit != sema_.fn_stmt_info.end()) ? &sit->second : nullptr;

    LLVMBasicBlockRef entry = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "entry");
    LLVMPositionBuilderAtEnd(builder_, entry);

    locals_.clear();
    locals_.emplace_back();
    loop_stack_.clear();

    for (size_t i = 0; i < sf.params.size(); ++i) {
      const auto &p = sf.params[i];
      LLVMValueRef arg = LLVMGetParam(cur_llvm_fn_, static_cast<unsigned>(i));
      if (p.is_this) {
        // `this` is already a pointer to the receiver object
        locals_.back()["this"] = {arg, p.type_id};
      } else if (p.is_mut) {
        // `mut` borrow parameter is already a pointer to caller's storage
        locals_.back()[p.name] = {arg, p.type_id};
      } else {
        LLVMValueRef slot = create_entry_alloca(p.type_id, p.name);
        LLVMBuildStore(builder_, arg, slot);
        locals_.back()[p.name] = {slot, p.type_id};
      }
    }

    if (sf.body) {
      for (const auto &s : *sf.body) {
        if (block_terminated()) break;
        if (!emit_stmt(s.get())) return false;
      }
    }

    if (!block_terminated()) {
      if (sf.is_test) {
        LLVMBuildRet(builder_, LLVMConstInt(LLVMInt32TypeInContext(ctx_), 0, 0));
      } else if (sema_.types[sf.ret_type_id].kind == sem_type_kind::unit) {
        LLVMBuildRetVoid(builder_);
      } else {
        LLVMBuildRet(builder_, LLVMConstNull(llvm_types_[sf.ret_type_id]));
      }
    }
    return true;
  }

  bool emit_block(const std::vector<stmt_ptr> &stmts) {
    locals_.emplace_back();
    for (const auto &s : stmts) {
      if (block_terminated()) break;
      if (!emit_stmt(s.get())) return false;
    }
    locals_.pop_back();
    return true;
  }

  LLVMValueRef emit_lvalue_ptr(const expr *e, uint32_t &out_tid) {
    if (e->kind == expr_kind::this_expr) {
      auto [ptr, tid] = lookup_local("this");
      out_tid = tid;
      return ptr;
    }
    if (e->kind == expr_kind::ident) {
      auto ei = cur_einfo_->at(e);
      if (ei.resolved_symbol == "__implicit_this_field") {
        auto [tptr, ttid] = lookup_local("this");
        out_tid = ei.type_id;
        return LLVMBuildStructGEP2(builder_, llvm_types_[ttid], tptr, ei.field_index, "this_fld");
      }
      auto [ptr, tid] = lookup_local(e->text);
      out_tid = tid;
      return ptr;
    }
    if (e->kind == expr_kind::field) {
      uint32_t base_tid = 0;
      LLVMValueRef base_ptr = emit_lvalue_ptr(e->lhs.get(), base_tid);
      if (!base_ptr) return nullptr;
      auto ei = cur_einfo_->at(e);
      out_tid = ei.type_id;
      return LLVMBuildStructGEP2(builder_, llvm_types_[base_tid], base_ptr, ei.field_index, "fld");
    }
    if (e->kind == expr_kind::index) {
      const auto &ei = cur_einfo_->at(e);
      uint32_t src_tid = cur_einfo_->at(e->lhs.get()).type_id;
      const auto &st = sema_.types[src_tid];
      LLVMValueRef idx_val = emit_expr(e->rhs.get());
      if (!idx_val) return nullptr;

      LLVMValueRef data_ptr = nullptr;
      LLVMValueRef len_val = nullptr;
      if (st.kind == sem_type_kind::view_t) {
        LLVMValueRef vval = emit_expr(e->lhs.get());
        if (!vval) return nullptr;
        data_ptr = LLVMBuildExtractValue(builder_, vval, 0, "v.ptr");
        len_val  = LLVMBuildExtractValue(builder_, vval, 1, "v.len");
      } else {
        uint32_t btid = 0;
        data_ptr = emit_lvalue_ptr(e->lhs.get(), btid);
        if (!data_ptr) {
          LLVMValueRef oval = emit_expr(e->lhs.get());
          if (!oval) return nullptr;
          data_ptr = create_entry_alloca(src_tid, "tmp_seq");
          LLVMBuildStore(builder_, oval, data_ptr);
        }
        uint64_t n = (st.kind == sem_type_kind::array_t) ? st.array_len : st.fields.size();
        len_val = LLVMConstInt(LLVMInt64TypeInContext(ctx_), n, 0);
      }

      emit_bounds_check(idx_val, len_val);
      out_tid = ei.type_id;
      return LLVMBuildGEP2(builder_, llvm_types_[ei.type_id], data_ptr, &idx_val, 1, "el_ptr");
    }
    return nullptr;
  }

  bool emit_stmt(const stmt *s) {
    switch (s->kind) {
      case stmt_kind::var_decl: {
        uint32_t tid = cur_sinfo_->at(s).var_type_id;
        LLVMValueRef val = emit_expr(s->expr1.get());
        if (!val) return false;
        val = maybe_wrap_variant(val, cur_einfo_->at(s->expr1.get()).type_id, tid);
        LLVMValueRef slot = create_entry_alloca(tid, s->name);
        LLVMBuildStore(builder_, val, slot);
        locals_.back()[s->name] = {slot, tid};
        return true;
      }

      case stmt_kind::tuple_destr: {
        LLVMValueRef tval = emit_expr(s->expr1.get());
        if (!tval) return false;
        const auto &tids = cur_sinfo_->at(s).destr_type_ids;
        for (size_t i = 0; i < s->names.size(); ++i) {
          if (s->names[i] == "_") continue;
          LLVMValueRef elem = LLVMBuildExtractValue(builder_, tval, static_cast<unsigned>(i), "tup_el");
          LLVMValueRef slot = create_entry_alloca(tids[i], s->names[i]);
          LLVMBuildStore(builder_, elem, slot);
          locals_.back()[s->names[i]] = {slot, tids[i]};
        }
        return true;
      }

      case stmt_kind::assign: {
        uint32_t ltid = 0;
        LLVMValueRef lptr = emit_lvalue_ptr(s->expr1.get(), ltid);
        if (!lptr) { err_ = "failed to emit lvalue address"; return false; }
        LLVMValueRef rval = emit_expr(s->expr2.get());
        if (!rval) return false;
        rval = maybe_wrap_variant(rval, cur_einfo_->at(s->expr2.get()).type_id, ltid);
        if (s->assign_op != token_kind::eq) {
          LLVMValueRef cur_v = LLVMBuildLoad2(builder_, llvm_types_[ltid], lptr, "lhs_cur");
          sem_type_kind k = sema_.types[ltid].kind;
          if (s->assign_op == token_kind::plus_eq) {
            rval = is_float_type(k) ? LLVMBuildFAdd(builder_, cur_v, rval, "fadd")
                                    : LLVMBuildAdd(builder_, cur_v, rval, "add");
          } else if (s->assign_op == token_kind::minus_eq) {
            rval = is_float_type(k) ? LLVMBuildFSub(builder_, cur_v, rval, "fsub")
                                    : LLVMBuildSub(builder_, cur_v, rval, "sub");
          } else if (s->assign_op == token_kind::star_eq) {
            rval = is_float_type(k) ? LLVMBuildFMul(builder_, cur_v, rval, "fmul")
                                    : LLVMBuildMul(builder_, cur_v, rval, "mul");
          }
        }
        LLVMBuildStore(builder_, rval, lptr);
        return true;
      }

      case stmt_kind::expr_stmt:
        emit_expr(s->expr1.get());
        return err_.empty();

      case stmt_kind::return_stmt: {
        if (!s->expr1) {
          LLVMBuildRetVoid(builder_);
        } else {
          LLVMValueRef v = emit_expr(s->expr1.get());
          if (!v) return false;
          v = maybe_wrap_variant(v, cur_einfo_->at(s->expr1.get()).type_id, cur_fn_->ret_type_id);
          LLVMBuildRet(builder_, v);
        }
        return true;
      }

      case stmt_kind::if_stmt: {
        const stmt_info *si_ptr = nullptr;
        if (cur_sinfo_) {
          auto sit = cur_sinfo_->find(s);
          if (sit != cur_sinfo_->end()) si_ptr = &sit->second;
        }
        if (s->is_const_if && si_ptr) {
          if (si_ptr->const_if_taken == 1) {
            return emit_block(s->body);
          }
          if (si_ptr->const_if_taken == 2) {
            return s->else_body.empty() ? true : emit_block(s->else_body);
          }
        }
        LLVMValueRef cond = emit_expr(s->expr1.get());
        if (!cond) return false;
        LLVMBasicBlockRef then_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "if.then");
        LLVMBasicBlockRef else_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "if.else");
        LLVMBasicBlockRef end_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "if.end");
        LLVMBuildCondBr(builder_, cond, then_bb, s->else_body.empty() ? end_bb : else_bb);

        // Save original variant variable pointer before entering narrowed scopes
        LLVMValueRef orig_vptr = nullptr;
        if (si_ptr && !si_ptr->narrow_var.empty()) {
          orig_vptr = lookup_local(si_ptr->narrow_var).first;
        }

        LLVMPositionBuilderAtEnd(builder_, then_bb);
        if (si_ptr && !si_ptr->narrow_var.empty() && orig_vptr) {
          locals_.emplace_back();
          LLVMValueRef pval = emit_variant_extract_payload(orig_vptr, si_ptr->narrow_src_tid, si_ptr->narrow_then_tid);
          if (pval) {
            LLVMValueRef nslot = create_entry_alloca(si_ptr->narrow_then_tid, si_ptr->narrow_var);
            LLVMBuildStore(builder_, pval, nslot);
            locals_.back()[si_ptr->narrow_var] = {nslot, si_ptr->narrow_then_tid};
          }
          for (const auto &bs : s->body) {
            if (block_terminated()) break;
            if (!emit_stmt(bs.get())) { locals_.pop_back(); return false; }
          }
          locals_.pop_back();
        } else {
          if (!emit_block(s->body)) return false;
        }
        if (!block_terminated()) LLVMBuildBr(builder_, end_bb);

        if (!s->else_body.empty()) {
          LLVMPositionBuilderAtEnd(builder_, else_bb);
          if (si_ptr && si_ptr->has_else_narrow && !si_ptr->narrow_var.empty() && orig_vptr) {
            locals_.emplace_back();
            LLVMValueRef pval = emit_variant_extract_payload(orig_vptr, si_ptr->narrow_src_tid, si_ptr->narrow_else_tid);
            if (pval) {
              LLVMValueRef nslot = create_entry_alloca(si_ptr->narrow_else_tid, si_ptr->narrow_var);
              LLVMBuildStore(builder_, pval, nslot);
              locals_.back()[si_ptr->narrow_var] = {nslot, si_ptr->narrow_else_tid};
            }
            for (const auto &bs : s->else_body) {
              if (block_terminated()) break;
              if (!emit_stmt(bs.get())) { locals_.pop_back(); return false; }
            }
            locals_.pop_back();
          } else {
            if (!emit_block(s->else_body)) return false;
          }
          if (!block_terminated()) LLVMBuildBr(builder_, end_bb);
        } else {
          LLVMDeleteBasicBlock(else_bb);
        }

        LLVMPositionBuilderAtEnd(builder_, end_bb);
        return true;
      }

      case stmt_kind::match_stmt: {
        const auto &si = cur_sinfo_->at(s);
        uint32_t vtid = si.match_src_tid;
        LLVMValueRef vptr = nullptr;
        if (!si.match_var.empty()) {
          vptr = lookup_local(si.match_var).first;
        }
        if (!vptr) {
          LLVMValueRef vval = emit_expr(s->expr1.get());
          if (!vval) return false;
          vptr = create_entry_alloca(vtid, "match.tmp");
          LLVMBuildStore(builder_, vval, vptr);
        }
        LLVMValueRef tag = emit_variant_read_tag(vptr, vtid);

        LLVMBasicBlockRef end_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "match.end");
        std::vector<LLVMBasicBlockRef> arm_bbs;
        LLVMBasicBlockRef default_bb = nullptr;
        for (size_t i = 0; i < s->match_arms.size(); ++i) {
          LLVMBasicBlockRef bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "match.arm");
          arm_bbs.push_back(bb);
          if (si.match_arms[i].is_else) default_bb = bb;
        }
        LLVMBasicBlockRef unreach_bb = nullptr;
        if (!default_bb) {
          unreach_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "match.unreach");
          default_bb = unreach_bb;
        }

        LLVMValueRef sw = LLVMBuildSwitch(builder_, tag, default_bb,
                                          static_cast<unsigned>(s->match_arms.size()));
        LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx_);
        for (size_t i = 0; i < s->match_arms.size(); ++i) {
          if (!si.match_arms[i].is_else) {
            LLVMAddCase(sw, LLVMConstInt(i32_ty, si.match_arms[i].alt_index, 0), arm_bbs[i]);
          }
        }

        for (size_t i = 0; i < s->match_arms.size(); ++i) {
          LLVMPositionBuilderAtEnd(builder_, arm_bbs[i]);
          const auto &ai = si.match_arms[i];
          if (!ai.is_else && !si.match_var.empty()) {
            locals_.emplace_back();
            LLVMValueRef pval = emit_variant_extract_payload(vptr, vtid, ai.arm_tid);
            if (pval) {
              LLVMValueRef nslot = create_entry_alloca(ai.arm_tid, si.match_var);
              LLVMBuildStore(builder_, pval, nslot);
              locals_.back()[si.match_var] = {nslot, ai.arm_tid};
            }
            for (const auto &bs : s->match_arms[i].body) {
              if (block_terminated()) break;
              if (!emit_stmt(bs.get())) { locals_.pop_back(); return false; }
            }
            locals_.pop_back();
          } else {
            if (!emit_block(s->match_arms[i].body)) return false;
          }
          if (!block_terminated()) LLVMBuildBr(builder_, end_bb);
        }

        if (unreach_bb) {
          LLVMPositionBuilderAtEnd(builder_, unreach_bb);
          LLVMBuildUnreachable(builder_);
        }
        LLVMPositionBuilderAtEnd(builder_, end_bb);
        return true;
      }

      case stmt_kind::while_stmt: {
        LLVMBasicBlockRef cond_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "while.cond");
        LLVMBasicBlockRef body_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "while.body");
        LLVMBasicBlockRef end_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "while.end");

        LLVMBuildBr(builder_, cond_bb);
        LLVMPositionBuilderAtEnd(builder_, cond_bb);
        LLVMValueRef cond = emit_expr(s->expr1.get());
        if (!cond) return false;
        LLVMBuildCondBr(builder_, cond, body_bb, end_bb);

        LLVMPositionBuilderAtEnd(builder_, body_bb);
        loop_stack_.push_back({cond_bb, end_bb});
        bool ok_b = emit_block(s->body);
        loop_stack_.pop_back();
        if (!ok_b) return false;
        if (!block_terminated()) LLVMBuildBr(builder_, cond_bb);

        LLVMPositionBuilderAtEnd(builder_, end_bb);
        return true;
      }

      case stmt_kind::for_range: {
        uint32_t it_tid = cur_sinfo_->at(s).var_type_id;
        LLVMTypeRef ity = llvm_types_[it_tid];
        LLVMValueRef start_v = emit_expr(s->expr1.get());
        LLVMValueRef end_v = emit_expr(s->expr2.get());
        if (!start_v || !end_v) return false;

        LLVMValueRef iv_slot = create_entry_alloca(it_tid, s->name);
        LLVMBuildStore(builder_, start_v, iv_slot);

        LLVMBasicBlockRef cond_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "for.cond");
        LLVMBasicBlockRef body_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "for.body");
        LLVMBasicBlockRef step_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "for.step");
        LLVMBasicBlockRef end_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "for.end");

        LLVMBuildBr(builder_, cond_bb);
        LLVMPositionBuilderAtEnd(builder_, cond_bb);
        LLVMValueRef cur_i = LLVMBuildLoad2(builder_, ity, iv_slot, "for.i");
        bool is_signed = is_signed_int(sema_.types[it_tid].kind);
        LLVMIntPredicate pred = s->range_inclusive
                                    ? (is_signed ? LLVMIntSLE : LLVMIntULE)
                                    : (is_signed ? LLVMIntSLT : LLVMIntULT);
        LLVMValueRef cond = LLVMBuildICmp(builder_, pred, cur_i, end_v, "for.cmp");
        LLVMBuildCondBr(builder_, cond, body_bb, end_bb);

        LLVMPositionBuilderAtEnd(builder_, body_bb);
        locals_.emplace_back();
        locals_.back()[s->name] = {iv_slot, it_tid};
        loop_stack_.push_back({step_bb, end_bb});
        bool ok_b = true;
        for (const auto &bs : s->body) {
          if (block_terminated()) break;
          if (!emit_stmt(bs.get())) { ok_b = false; break; }
        }
        loop_stack_.pop_back();
        locals_.pop_back();
        if (!ok_b) return false;
        if (!block_terminated()) LLVMBuildBr(builder_, step_bb);

        LLVMPositionBuilderAtEnd(builder_, step_bb);
        LLVMValueRef cur_s = LLVMBuildLoad2(builder_, ity, iv_slot, "for.i2");
        LLVMValueRef next_i = LLVMBuildAdd(builder_, cur_s, LLVMConstInt(ity, 1, 0), "for.next");
        LLVMBuildStore(builder_, next_i, iv_slot);
        LLVMBuildBr(builder_, cond_bb);

        LLVMPositionBuilderAtEnd(builder_, end_bb);
        return true;
      }

      case stmt_kind::for_each: {
        const auto &si = cur_sinfo_->at(s);
        if (s->is_const_for) {
          LLVMValueRef tup_val = nullptr;
          if (!si.is_const_for_type_tuple) {
            tup_val = emit_expr(s->expr1.get());
            if (!tup_val) return false;
          }
          const auto *saved_e = cur_einfo_;
          const auto *saved_s = cur_sinfo_;
          for (const auto &it : si.const_for_iters) {
            auto eit = sema_.fn_expr_info.find(it.sub_key);
            auto sit = sema_.fn_stmt_info.find(it.sub_key);
            cur_einfo_ = (eit != sema_.fn_expr_info.end()) ? &eit->second : nullptr;
            cur_sinfo_ = (sit != sema_.fn_stmt_info.end()) ? &sit->second : nullptr;

            locals_.emplace_back();
            if (!it.is_type_iter) {
              LLVMValueRef ev = LLVMBuildExtractValue(builder_, tup_val, it.field_idx, "fc.el");
              LLVMValueRef slot = create_entry_alloca(it.elem_tid, s->name);
              LLVMBuildStore(builder_, ev, slot);
              locals_.back()[s->name] = {slot, it.elem_tid};
            }
            bool ok_b = true;
            for (const auto &bs : s->body) {
              if (block_terminated()) break;
              if (!emit_stmt(bs.get())) { ok_b = false; break; }
            }
            locals_.pop_back();
            if (!ok_b) {
              cur_einfo_ = saved_e;
              cur_sinfo_ = saved_s;
              return false;
            }
          }
          cur_einfo_ = saved_e;
          cur_sinfo_ = saved_s;
          return true;
        }
        const auto &st = sema_.types[si.iter_src_tid];
        LLVMValueRef data_ptr = nullptr;
        LLVMValueRef len_val = nullptr;
        if (st.kind == sem_type_kind::view_t) {
          LLVMValueRef vval = emit_expr(s->expr1.get());
          if (!vval) return false;
          data_ptr = LLVMBuildExtractValue(builder_, vval, 0, "fe.ptr");
          len_val  = LLVMBuildExtractValue(builder_, vval, 1, "fe.len");
        } else {
          uint32_t btid = 0;
          data_ptr = emit_lvalue_ptr(s->expr1.get(), btid);
          if (!data_ptr) {
            LLVMValueRef oval = emit_expr(s->expr1.get());
            if (!oval) return false;
            data_ptr = create_entry_alloca(si.iter_src_tid, "fe.seq");
            LLVMBuildStore(builder_, oval, data_ptr);
          }
          uint64_t n = (st.kind == sem_type_kind::array_t) ? st.array_len : st.fields.size();
          len_val = LLVMConstInt(LLVMInt64TypeInContext(ctx_), n, 0);
        }

        LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx_);
        LLVMValueRef idx_slot = create_entry_alloca(12 /* usize */, "fe.idx");
        LLVMBuildStore(builder_, LLVMConstInt(i64_ty, 0, 0), idx_slot);
        LLVMValueRef el_slot = create_entry_alloca(si.iter_elem_tid, s->name);

        LLVMBasicBlockRef cond_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "fe.cond");
        LLVMBasicBlockRef body_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "fe.body");
        LLVMBasicBlockRef step_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "fe.step");
        LLVMBasicBlockRef end_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "fe.end");

        LLVMBuildBr(builder_, cond_bb);
        LLVMPositionBuilderAtEnd(builder_, cond_bb);
        LLVMValueRef cur_i = LLVMBuildLoad2(builder_, i64_ty, idx_slot, "fe.i");
        LLVMValueRef cond = LLVMBuildICmp(builder_, LLVMIntULT, cur_i, len_val, "fe.cmp");
        LLVMBuildCondBr(builder_, cond, body_bb, end_bb);

        LLVMPositionBuilderAtEnd(builder_, body_bb);
        LLVMValueRef eptr = LLVMBuildGEP2(builder_, llvm_types_[si.iter_elem_tid], data_ptr, &cur_i, 1, "fe.ep");
        LLVMValueRef eval = LLVMBuildLoad2(builder_, llvm_types_[si.iter_elem_tid], eptr, "fe.ev");
        LLVMBuildStore(builder_, eval, el_slot);

        locals_.emplace_back();
        locals_.back()[s->name] = {el_slot, si.iter_elem_tid};
        loop_stack_.push_back({step_bb, end_bb});
        bool ok_b = true;
        for (const auto &bs : s->body) {
          if (block_terminated()) break;
          if (!emit_stmt(bs.get())) { ok_b = false; break; }
        }
        loop_stack_.pop_back();
        locals_.pop_back();
        if (!ok_b) return false;
        if (!block_terminated()) LLVMBuildBr(builder_, step_bb);

        LLVMPositionBuilderAtEnd(builder_, step_bb);
        LLVMValueRef cur_s = LLVMBuildLoad2(builder_, i64_ty, idx_slot, "fe.i2");
        LLVMValueRef next_i = LLVMBuildAdd(builder_, cur_s, LLVMConstInt(i64_ty, 1, 0), "fe.next");
        LLVMBuildStore(builder_, next_i, idx_slot);
        LLVMBuildBr(builder_, cond_bb);

        LLVMPositionBuilderAtEnd(builder_, end_bb);
        return true;
      }

      case stmt_kind::do_block:
        return emit_block(s->body);

      case stmt_kind::break_stmt:
        LLVMBuildBr(builder_, loop_stack_.back().second);
        return true;

      case stmt_kind::continue_stmt:
        LLVMBuildBr(builder_, loop_stack_.back().first);
        return true;
    }
    return true;
  }

  LLVMValueRef emit_expr(const expr *e) {
    const auto &ei = cur_einfo_->at(e);
    LLVMTypeRef lty = llvm_types_[ei.type_id];

    // Compile-time constant folding straight to LLVM constants!
    if (ei.is_const_int && is_int_type(sema_.types[ei.type_id].kind)) {
      return LLVMConstInt(lty, static_cast<unsigned long long>(ei.const_int),
                          is_signed_int(sema_.types[ei.type_id].kind) ? 1 : 0);
    }
    if (ei.is_const_float && is_float_type(sema_.types[ei.type_id].kind)) {
      return LLVMConstReal(lty, ei.const_float);
    }
    if (ei.is_const_bool && sema_.types[ei.type_id].kind == sem_type_kind::bool_t) {
      return LLVMConstInt(LLVMInt1TypeInContext(ctx_), ei.const_bool ? 1 : 0, 0);
    }

    switch (e->kind) {
      case expr_kind::string_lit: {
        LLVMValueRef str_const = LLVMConstStringInContext2(ctx_, e->text.data(), e->text.size(), 1);
        LLVMValueRef gv = LLVMAddGlobal(mod_, LLVMTypeOf(str_const), ".str");
        LLVMSetInitializer(gv, str_const);
        LLVMSetGlobalConstant(gv, 1);
        LLVMSetLinkage(gv, LLVMPrivateLinkage);
        LLVMSetUnnamedAddress(gv, LLVMGlobalUnnamedAddr);
        LLVMValueRef len_v = LLVMConstInt(LLVMInt64TypeInContext(ctx_), e->text.size(), 0);
        return make_view_value(gv, len_v);
      }

      case expr_kind::this_expr:
      case expr_kind::ident: {
        if (ei.is_error_slot) {
          LLVMValueRef g = err_globals_.at(ei.resolved_symbol);
          return LLVMBuildLoad2(builder_, LLVMInt32TypeInContext(ctx_), g, "err_id");
        }
        if (ei.is_fn_args_tuple) {
          LLVMValueRef agg = LLVMGetUndef(lty);
          unsigned idx = 0;
          for (const auto &p : cur_fn_->params) {
            if (p.is_this) continue;
            auto [pptr, ptid] = lookup_local(p.name);
            LLVMValueRef pv = LLVMBuildLoad2(builder_, llvm_types_[ptid], pptr, "arg.ld");
            agg = LLVMBuildInsertValue(builder_, agg, pv, idx++, "args.ins");
          }
          return agg;
        }
        uint32_t ltid = 0;
        LLVMValueRef ptr = emit_lvalue_ptr(e, ltid);
        return LLVMBuildLoad2(builder_, llvm_types_[ltid], ptr, "ld");
      }

      case expr_kind::is_type: {
        if (ei.is_runtime_variant_is) {
          uint32_t vtid = cur_einfo_->at(e->lhs.get()).type_id;
          uint32_t ltid = 0;
          LLVMValueRef vptr = emit_lvalue_ptr(e->lhs.get(), ltid);
          if (!vptr) {
            LLVMValueRef vval = emit_expr(e->lhs.get());
            if (!vval) return nullptr;
            vptr = create_entry_alloca(vtid, "is.tmp");
            LLVMBuildStore(builder_, vval, vptr);
          }
          LLVMValueRef tag = emit_variant_read_tag(vptr, vtid);
          return LLVMBuildICmp(builder_, LLVMIntEQ, tag,
                               LLVMConstInt(LLVMInt32TypeInContext(ctx_), ei.variant_alt_index, 0),
                               "var.is");
        }
        return LLVMConstInt(LLVMInt1TypeInContext(ctx_), ei.const_bool ? 1 : 0, 0);
      }

      case expr_kind::index: {
        uint32_t etid = 0;
        LLVMValueRef ptr = emit_lvalue_ptr(e, etid);
        if (!ptr) return nullptr;
        return LLVMBuildLoad2(builder_, llvm_types_[etid], ptr, "idx_ld");
      }

      case expr_kind::tuple_lit: {
        if (e->elems.empty()) {
          return LLVMConstNull(lty);
        }
        const auto &dt = sema_.types[ei.type_id];
        LLVMValueRef agg = LLVMGetUndef(lty);
        for (size_t i = 0; i < e->elems.size(); ++i) {
          LLVMValueRef ev = emit_expr(e->elems[i].get());
          if (!ev) return nullptr;
          uint32_t exp_etid = (dt.kind == sem_type_kind::array_t)
                                  ? dt.elem_type_id
                                  : (i < dt.fields.size() ? dt.fields[i].type_id
                                                          : cur_einfo_->at(e->elems[i].get()).type_id);
          ev = maybe_wrap_variant(ev, cur_einfo_->at(e->elems[i].get()).type_id, exp_etid);
          agg = LLVMBuildInsertValue(builder_, agg, ev, static_cast<unsigned>(i), "ins");
        }
        return agg;
      }

      case expr_kind::field: {
        LLVMValueRef base = emit_expr(e->lhs.get());
        if (!base) return nullptr;
        return LLVMBuildExtractValue(builder_, base, ei.field_index, "ext");
      }

      case expr_kind::unary: {
        LLVMValueRef v = emit_expr(e->lhs.get());
        if (!v) return nullptr;
        if (e->op == token_kind::minus) {
          return is_float_type(sema_.types[ei.type_id].kind)
                     ? LLVMBuildFNeg(builder_, v, "fneg")
                     : LLVMBuildNeg(builder_, v, "neg");
        }
        if (e->op == token_kind::bang) {
          return LLVMBuildXor(builder_, v, LLVMConstInt(LLVMInt1TypeInContext(ctx_), 1, 0), "not");
        }
        return nullptr;
      }

      case expr_kind::binary: {
        LLVMValueRef l = emit_expr(e->lhs.get());
        LLVMValueRef r = emit_expr(e->rhs.get());
        if (!l || !r) return nullptr;
        uint32_t ltid = cur_einfo_->at(e->lhs.get()).type_id;
        sem_type_kind lk = sema_.types[ltid].kind;
        bool is_flt = is_float_type(lk);
        bool is_sgn = is_signed_int(lk);

        switch (e->op) {
          case token_kind::plus:    return is_flt ? LLVMBuildFAdd(builder_, l, r, "fadd") : LLVMBuildAdd(builder_, l, r, "add");
          case token_kind::minus:   return is_flt ? LLVMBuildFSub(builder_, l, r, "fsub") : LLVMBuildSub(builder_, l, r, "sub");
          case token_kind::star:    return is_flt ? LLVMBuildFMul(builder_, l, r, "fmul") : LLVMBuildMul(builder_, l, r, "mul");
          case token_kind::slash:
            if (is_flt) return LLVMBuildFDiv(builder_, l, r, "fdiv");
            return is_sgn ? LLVMBuildSDiv(builder_, l, r, "sdiv") : LLVMBuildUDiv(builder_, l, r, "udiv");
          case token_kind::percent:
            return is_sgn ? LLVMBuildSRem(builder_, l, r, "srem") : LLVMBuildURem(builder_, l, r, "urem");
          case token_kind::amp:
          case token_kind::amp_amp:   return LLVMBuildAnd(builder_, l, r, "and");
          case token_kind::pipe:
          case token_kind::pipe_pipe: return LLVMBuildOr(builder_, l, r, "or");
          case token_kind::caret:     return LLVMBuildXor(builder_, l, r, "xor");
          case token_kind::shl:       return LLVMBuildShl(builder_, l, r, "shl");
          case token_kind::shr:       return is_sgn ? LLVMBuildAShr(builder_, l, r, "ashr") : LLVMBuildLShr(builder_, l, r, "lshr");
          case token_kind::eq_eq:     return is_flt ? LLVMBuildFCmp(builder_, LLVMRealOEQ, l, r, "feq") : LLVMBuildICmp(builder_, LLVMIntEQ, l, r, "eq");
          case token_kind::bang_eq:   return is_flt ? LLVMBuildFCmp(builder_, LLVMRealONE, l, r, "fne") : LLVMBuildICmp(builder_, LLVMIntNE, l, r, "ne");
          case token_kind::lt:        return is_flt ? LLVMBuildFCmp(builder_, LLVMRealOLT, l, r, "flt") : LLVMBuildICmp(builder_, is_sgn ? LLVMIntSLT : LLVMIntULT, l, r, "lt");
          case token_kind::lt_eq:     return is_flt ? LLVMBuildFCmp(builder_, LLVMRealOLE, l, r, "fle") : LLVMBuildICmp(builder_, is_sgn ? LLVMIntSLE : LLVMIntULE, l, r, "le");
          case token_kind::gt:        return is_flt ? LLVMBuildFCmp(builder_, LLVMRealOGT, l, r, "fgt") : LLVMBuildICmp(builder_, is_sgn ? LLVMIntSGT : LLVMIntUGT, l, r, "gt");
          case token_kind::gt_eq:     return is_flt ? LLVMBuildFCmp(builder_, LLVMRealOGE, l, r, "fge") : LLVMBuildICmp(builder_, is_sgn ? LLVMIntSGE : LLVMIntUGE, l, r, "ge");
          default: return nullptr;
        }
      }

      case expr_kind::call: {
        // Built-in assert(cond) -> returns 1 from test fn on failure
        if (ei.is_assert) {
          LLVMValueRef cond = emit_expr(e->elems[0].get());
          if (!cond) return nullptr;
          LLVMBasicBlockRef fail_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "assert.fail");
          LLVMBasicBlockRef ok_bb   = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "assert.ok");
          LLVMBuildCondBr(builder_, cond, ok_bb, fail_bb);

          LLVMPositionBuilderAtEnd(builder_, fail_bb);
          if (cur_fn_->is_test) {
            LLVMBuildRet(builder_, LLVMConstInt(LLVMInt32TypeInContext(ctx_), 1, 0));
          } else {
            LLVMBuildUnreachable(builder_);
          }

          LLVMPositionBuilderAtEnd(builder_, ok_bb);
          return nullptr;
        }

        // Built-in view / unsafe_view / slice operations
        if (ei.builtin == expr_builtin_op::view_to_ro) {
          return emit_expr(e->lhs->lhs.get());
        }
        if (ei.builtin == expr_builtin_op::view_from_agg) {
          uint32_t stid = cur_einfo_->at(e->lhs->lhs.get()).type_id;
          const auto &st = sema_.types[stid];
          uint32_t ltid = 0;
          LLVMValueRef base_ptr = emit_lvalue_ptr(e->lhs->lhs.get(), ltid);
          if (!base_ptr) {
            LLVMValueRef oval = emit_expr(e->lhs->lhs.get());
            if (!oval) return nullptr;
            base_ptr = create_entry_alloca(stid, "tmp_view_src");
            LLVMBuildStore(builder_, oval, base_ptr);
          }
          uint64_t n = (st.kind == sem_type_kind::array_t) ? st.array_len : st.fields.size();
          return make_view_value(base_ptr, LLVMConstInt(LLVMInt64TypeInContext(ctx_), n, 0));
        }
        if (ei.builtin == expr_builtin_op::view_slice) {
          LLVMValueRef vval = emit_expr(e->lhs->lhs.get());
          LLVMValueRef s_val = emit_expr(e->elems[0].get());
          LLVMValueRef e_val = emit_expr(e->elems[1].get());
          if (!vval || !s_val || !e_val) return nullptr;
          LLVMValueRef ptr_v = LLVMBuildExtractValue(builder_, vval, 0, "sl.ptr");
          LLVMValueRef len_v = LLVMBuildExtractValue(builder_, vval, 1, "sl.len");
          // Check start <= end && end <= len
          LLVMValueRef c1 = LLVMBuildICmp(builder_, LLVMIntULE, s_val, e_val, "sl.c1");
          LLVMValueRef c2 = LLVMBuildICmp(builder_, LLVMIntULE, e_val, len_v, "sl.c2");
          LLVMValueRef ok_c = LLVMBuildAnd(builder_, c1, c2, "sl.ok");
          LLVMBasicBlockRef fail_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "sl.trap");
          LLVMBasicBlockRef ok_bb   = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "sl.cont");
          LLVMBuildCondBr(builder_, ok_c, ok_bb, fail_bb);
          LLVMPositionBuilderAtEnd(builder_, fail_bb);
          emit_runtime_trap("slice");
          LLVMPositionBuilderAtEnd(builder_, ok_bb);
          LLVMValueRef new_ptr = LLVMBuildGEP2(builder_, llvm_types_[ei.target_elem_tid], ptr_v, &s_val, 1, "sl.nptr");
          LLVMValueRef new_len = LLVMBuildSub(builder_, e_val, s_val, "sl.nlen");
          return make_view_value(new_ptr, new_len);
        }
        if (ei.builtin == expr_builtin_op::unsafe_view || ei.builtin == expr_builtin_op::unsafe_view_mut) {
          LLVMValueRef ptr_v = emit_expr(e->elems[1].get());
          LLVMValueRef len_v = emit_expr(e->elems[2].get());
          if (!ptr_v || !len_v) return nullptr;
          LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx_);
          LLVMValueRef addr_i = LLVMBuildPtrToInt(builder_, ptr_v, i64_ty, "uv.addr");
          const auto &et = sema_.types[ei.target_elem_tid];
          uint64_t align_mask = (et.align > 1) ? static_cast<uint64_t>(et.align - 1u) : 0u;
          uint64_t max_elems = (et.size > 0) ? (UINT64_MAX / et.size) : UINT64_MAX;

          // 1. len == 0 || addr != 0
          LLVMValueRef len_zero = LLVMBuildICmp(builder_, LLVMIntEQ, len_v, LLVMConstInt(i64_ty, 0, 0), "uv.lz");
          LLVMValueRef non_null = LLVMBuildICmp(builder_, LLVMIntNE, addr_i, LLVMConstInt(i64_ty, 0, 0), "uv.nn");
          LLVMValueRef c_null = LLVMBuildOr(builder_, len_zero, non_null, "uv.cnull");
          // 2. (addr & (align - 1)) == 0
          LLVMValueRef rem = LLVMBuildAnd(builder_, addr_i, LLVMConstInt(i64_ty, align_mask, 0), "uv.rem");
          LLVMValueRef c_align = LLVMBuildICmp(builder_, LLVMIntEQ, rem, LLVMConstInt(i64_ty, 0, 0), "uv.calign");
          // 3. len <= max_elems (no byte size overflow)
          LLVMValueRef c_ovf = LLVMBuildICmp(builder_, LLVMIntULE, len_v, LLVMConstInt(i64_ty, max_elems, 0), "uv.covf");

          LLVMValueRef ok_all = LLVMBuildAnd(builder_, LLVMBuildAnd(builder_, c_null, c_align, "uv.c12"), c_ovf, "uv.ok");
          LLVMBasicBlockRef fail_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "uv.trap");
          LLVMBasicBlockRef ok_bb   = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "uv.cont");
          LLVMBuildCondBr(builder_, ok_all, ok_bb, fail_bb);
          LLVMPositionBuilderAtEnd(builder_, fail_bb);
          emit_runtime_trap("unsafe_view");
          LLVMPositionBuilderAtEnd(builder_, ok_bb);
          return make_view_value(ptr_v, len_v);
        }

        // Explicit scalar cast `i64(x)` / `f64(x)` / `usize(ptr)` / `pointer(addr)` ...
        if (ei.is_scalar_cast) {
          LLVMValueRef src = emit_expr(e->elems[0].get());
          if (!src) return nullptr;
          uint32_t stid = cur_einfo_->at(e->elems[0].get()).type_id;
          uint32_t dtid = ei.type_id;
          if (stid == dtid) return src;

          sem_type_kind sk = sema_.types[stid].kind;
          sem_type_kind dk = sema_.types[dtid].kind;
          LLVMTypeRef dty = llvm_types_[dtid];

          if (sk == sem_type_kind::pointer && is_int_type(dk)) {
            return LLVMBuildPtrToInt(builder_, src, dty, "ptoi");
          }
          if (is_int_type(sk) && dk == sem_type_kind::pointer) {
            return LLVMBuildIntToPtr(builder_, src, dty, "itop");
          }
          if (dk == sem_type_kind::bool_t) {
            if (is_float_type(sk)) return LLVMBuildFCmp(builder_, LLVMRealONE, src, LLVMConstReal(llvm_types_[stid], 0.0), "ftob");
            return LLVMBuildICmp(builder_, LLVMIntNE, src, LLVMConstInt(llvm_types_[stid], 0, 0), "itob");
          }
          if (is_int_type(sk) && is_int_type(dk)) {
            uint32_t sb = sema_.types[stid].size * 8u;
            uint32_t db = sema_.types[dtid].size * 8u;
            if (db < sb) return LLVMBuildTrunc(builder_, src, dty, "trunc");
            if (db > sb) return is_signed_int(sk) ? LLVMBuildSExt(builder_, src, dty, "sext")
                                                  : LLVMBuildZExt(builder_, src, dty, "zext");
            return src;
          }
          if (sk == sem_type_kind::bool_t && is_int_type(dk)) {
            return LLVMBuildZExt(builder_, src, dty, "btoi");
          }
          if (is_int_type(sk) && is_float_type(dk)) {
            return is_signed_int(sk) ? LLVMBuildSIToFP(builder_, src, dty, "sitofp")
                                     : LLVMBuildUIToFP(builder_, src, dty, "uitofp");
          }
          if (is_float_type(sk) && is_int_type(dk)) {
            return is_signed_int(dk) ? LLVMBuildFPToSI(builder_, src, dty, "fptosi")
                                     : LLVMBuildFPToUI(builder_, src, dty, "fptoui");
          }
          if (is_float_type(sk) && is_float_type(dk)) {
            return (dk == sem_type_kind::f64) ? LLVMBuildFPExt(builder_, src, dty, "fpext")
                                              : LLVMBuildFPTrunc(builder_, src, dty, "fptrunc");
          }
          return src;
        }

        // Method or free function call (uses runtime_arg_indices to omit `type`/`const` args!)
        std::vector<LLVMValueRef> args;
        if (ei.is_method_call) {
          uint32_t otid = 0;
          LLVMValueRef optr = emit_lvalue_ptr(e->lhs->lhs.get(), otid);
          if (!optr) {
            // Rvalue receiver: spill into temp alloca
            LLVMValueRef oval = emit_expr(e->lhs->lhs.get());
            otid = cur_einfo_->at(e->lhs->lhs.get()).type_id;
            optr = create_entry_alloca(otid, "tmp_this");
            LLVMBuildStore(builder_, oval, optr);
          }
          args.push_back(optr);
        }
        const sem_fn *callee_sem = fn_by_sym_.count(ei.resolved_symbol) ? fn_by_sym_.at(ei.resolved_symbol) : nullptr;
        size_t p_offset = ei.is_method_call ? 1u : 0u;
        for (size_t k = 0; k < ei.runtime_arg_indices.size(); ++k) {
          uint32_t aidx = ei.runtime_arg_indices[k];
          if (aidx == UINT32_MAX && k == ei.va_param_slot) {
            // Pack variadic `vaargs` arguments into tuple `va_tuple_tid`
            const auto &vtup = sema_.types[ei.va_tuple_tid];
            LLVMValueRef pack = (ei.va_arg_count == 0)
                                    ? LLVMConstNull(llvm_types_[ei.va_tuple_tid])
                                    : LLVMGetUndef(llvm_types_[ei.va_tuple_tid]);
            for (uint32_t j = 0; j < ei.va_arg_count; ++j) {
              const expr *ae = e->elems[ei.va_arg_start + j].get();
              LLVMValueRef av = emit_expr(ae);
              if (!av) return nullptr;
              av = maybe_wrap_variant(av, cur_einfo_->at(ae).type_id, vtup.fields[j].type_id);
              pack = LLVMBuildInsertValue(builder_, pack, av, j, "va.ins");
            }
            args.push_back(pack);
            continue;
          }
          bool pass_mut = (k < ei.runtime_arg_is_mut.size()) && ei.runtime_arg_is_mut[k];
          if (pass_mut) {
            uint32_t ltid = 0;
            LLVMValueRef aptr = emit_lvalue_ptr(e->elems[aidx].get(), ltid);
            if (!aptr) { err_ = "failed to get address of mut argument"; return nullptr; }
            args.push_back(aptr);
          } else {
            LLVMValueRef av = emit_expr(e->elems[aidx].get());
            if (!av) return nullptr;
            if (callee_sem && (p_offset + k) < callee_sem->params.size()) {
              av = maybe_wrap_variant(av, cur_einfo_->at(e->elems[aidx].get()).type_id,
                                      callee_sem->params[p_offset + k].type_id);
            }
            args.push_back(av);
          }
        }

        LLVMValueRef callee = fn_vals_.at(ei.resolved_symbol);
        LLVMTypeRef fty = fn_types_.at(ei.resolved_symbol);
        const char *res_name = (sema_.types[ei.type_id].kind == sem_type_kind::unit) ? "" : "call";
        return LLVMBuildCall2(builder_, fty, callee,
                              args.empty() ? nullptr : args.data(),
                              static_cast<unsigned>(args.size()), res_name);
      }

      default:
        err_ = "unsupported expression in LLVM codegen";
        return nullptr;
    }
  }
};

} // namespace

compile_output emit_llvm_taobj(const sema_result &sema, const compile_options &opts) {
  llvm_emitter em(sema, opts);
  return em.emit();
}

} // namespace ta_comp
