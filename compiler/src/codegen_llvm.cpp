// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

#include "codegen_llvm.hpp"

#include "ta/format_v0.h"
#include "ta_runtime/format.h"
#include "ta_runtime/obj.h"

#include <elf.h>
#include <llvm-c/Analysis.h>
#include <llvm-c/Core.h>
#include <llvm-c/Error.h>
#include <llvm-c/Target.h>
#include <llvm-c/TargetMachine.h>
#include <llvm-c/Transforms/PassBuilder.h>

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
    declare_link_id_slots();
    declare_global_functors();
    declare_module_consts();
    declare_static_vars();
    declare_rt_hooks();
    declare_functions();
    emit_witness_tables();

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

    LLVMCodeGenOptLevel cg_opt = LLVMCodeGenLevelDefault;
    if (opts_.opt_level == "O0") cg_opt = LLVMCodeGenLevelNone;
    else if (opts_.opt_level == "O1") cg_opt = LLVMCodeGenLevelLess;
    else if (opts_.opt_level == "O3") cg_opt = LLVMCodeGenLevelAggressive;

    LLVMTargetMachineRef tm = LLVMCreateTargetMachine(
        target, triple, "x86-64", "",
        cg_opt, LLVMRelocPIC, LLVMCodeModelDefault);
    if (!tm) {
      out.error = "failed to create LLVM target machine";
      cleanup();
      return out;
    }

    LLVMTargetDataRef dl = LLVMCreateTargetDataLayout(tm);
    LLVMSetModuleDataLayout(mod_, dl);

    if (!opts_.opt_level.empty() && opts_.opt_level != "O0") {
      std::string passes = "default<" + opts_.opt_level + ">";
      LLVMPassBuilderOptionsRef pbo = LLVMCreatePassBuilderOptions();
      LLVMErrorRef perr = LLVMRunPasses(mod_, passes.c_str(), tm, pbo);
      LLVMDisposePassBuilderOptions(pbo);
      if (perr) {
        char *msg = LLVMGetErrorMessage(perr);
        out.error = std::string("LLVM optimization passes failed: ") + (msg ? msg : "");
        if (msg) LLVMDisposeErrorMessage(msg);
        LLVMDisposeTargetData(dl);
        LLVMDisposeTargetMachine(tm);
        cleanup();
        return out;
      }
    }

    // Emit freestanding hidden weak definitions for memset/memcpy/memmove (and memcmp/bcmp
    // if referenced) AFTER optimization passes so LLVM ISel lowering of `@llvm.memset` /
    // `@llvm.memcpy` / large zero-init stores never emits external PLT/JUMP_SLOT relocations!
    emit_freestanding_mem_builtins();

    if (opts_.emit_llvm_ir) {
      char *ir_txt = LLVMPrintModuleToString(mod_);
      if (ir_txt) {
        out.llvm_ir = ir_txt;
        LLVMDisposeMessage(ir_txt);
      }
    }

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
    for (const auto &req : sema_.link_id_reqs) {
      ta_obj_link_id_req_spec_t lr{};
      lr.domain_key = req.domain_key.c_str();
      lr.entity_key = req.entity_key.c_str();
      lr.target_sym = req.slot_symbol.c_str();
      lr.target_offset = 0;
      lr.is_domain_count = req.is_domain_count ? 1 : 0;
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
  std::unordered_map<std::string, LLVMValueRef> lid_globals_;
  std::unordered_map<std::string, LLVMValueRef> global_functor_vals_;
  std::unordered_map<std::string, LLVMValueRef> module_const_vals_;
  std::unordered_map<std::string, LLVMValueRef> static_var_vals_;
  LLVMValueRef rt_hooks_global_ = nullptr;
  std::unordered_map<uint32_t, LLVMValueRef> unique_deleters_;
  std::unordered_map<uint32_t, LLVMValueRef> shared_deleters_;
  std::unordered_map<uint64_t, LLVMValueRef> unique_with_deleters_;
  std::unordered_map<uint64_t, LLVMValueRef> shared_with_deleters_;
  std::unordered_map<uint64_t, LLVMValueRef> witness_globals_;

  struct local_slot {
    LLVMValueRef ptr = nullptr;
    uint32_t tid = 0;
    LLVMValueRef alive_flag = nullptr; // i1* if owned droppable (or narrowed alias sharing parent's flag)
  };
  struct drop_item {
    LLVMValueRef ptr = nullptr;
    uint32_t tid = 0;
    LLVMValueRef alive_flag = nullptr;
  };
  struct cleanup_item {
    enum class kind_t { drop, defer, errdefer };
    kind_t kind = kind_t::drop;
    drop_item drop{};
    const stmt *defer_stmt = nullptr;
  };
  struct scope_frame {
    std::unordered_map<std::string, local_slot> vars;
    std::vector<cleanup_item> cleanups; // unified LIFO stack of RAII drops + defer + errdefer
  };
  struct loop_ctx {
    LLVMBasicBlockRef cont_bb = nullptr;
    LLVMBasicBlockRef break_bb = nullptr;
    size_t scope_depth = 0;
  };

  // Per-function codegen state
  const sem_fn *cur_fn_ = nullptr;
  const std::unordered_map<const expr *, expr_info> *cur_einfo_ = nullptr;
  const std::unordered_map<const stmt *, stmt_info> *cur_sinfo_ = nullptr;
  LLVMValueRef cur_llvm_fn_ = nullptr;
  LLVMValueRef fn_drop_err_slot_ = nullptr; // i32* storing first non-zero dtor error in this function
  std::vector<LLVMValueRef> cur_ctor_field_flags_; // i1* per field for fallible `ctor : error`
  std::vector<LLVMValueRef> with_alloc_ptrs_;
  std::vector<scope_frame> scopes_;
  std::vector<loop_ctx> loop_stack_;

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

  LLVMTypeRef unique_struct_type() {
    LLVMTypeRef elems[2] = {ptr_type(), ptr_type()};
    return LLVMStructTypeInContext(ctx_, elems, 2, 0);
  }

  // Build an LLVM aggregate type whose ABI size and alignment match (sz, al) exactly on x86-64.
  LLVMTypeRef make_aligned_blob_type(uint32_t sz, uint32_t al, const char *named) {
    uint32_t eff_al = (al == 16u || al == 8u || al == 4u || al == 2u) ? al : 1u;
    uint32_t eff_sz = sz ? sz : 1u;
    LLVMTypeRef align_el = LLVMInt8TypeInContext(ctx_);
    if (eff_al == 16u) align_el = LLVMInt128TypeInContext(ctx_);
    else if (eff_al == 8u) align_el = LLVMInt64TypeInContext(ctx_);
    else if (eff_al == 4u) align_el = LLVMInt32TypeInContext(ctx_);
    else if (eff_al == 2u) align_el = LLVMInt16TypeInContext(ctx_);

    uint32_t full_cnt = eff_sz / eff_al;
    uint32_t rem_bytes = eff_sz % eff_al;
    std::vector<LLVMTypeRef> elems;
    if (full_cnt > 0) elems.push_back(LLVMArrayType2(align_el, full_cnt));
    if (rem_bytes > 0) elems.push_back(LLVMArrayType2(LLVMInt8TypeInContext(ctx_), rem_bytes));
    if (elems.empty()) elems.push_back(LLVMInt8TypeInContext(ctx_));
    if (named) {
      LLVMTypeRef st = LLVMStructCreateNamed(ctx_, named);
      LLVMStructSetBody(st, elems.data(), static_cast<unsigned>(elems.size()), 0);
      return st;
    }
    return LLVMStructTypeInContext(ctx_, elems.data(), static_cast<unsigned>(elems.size()), 0);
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
        case sem_type_kind::u8:
        case sem_type_kind::c8:      llvm_types_[i] = LLVMInt8TypeInContext(ctx_); body_done[i] = true; break;
        case sem_type_kind::i16:
        case sem_type_kind::u16:
        case sem_type_kind::c16:     llvm_types_[i] = LLVMInt16TypeInContext(ctx_); body_done[i] = true; break;
        case sem_type_kind::i32:
        case sem_type_kind::u32:
        case sem_type_kind::c32:
        case sem_type_kind::error_t: llvm_types_[i] = LLVMInt32TypeInContext(ctx_); body_done[i] = true; break;
        case sem_type_kind::i64:
        case sem_type_kind::u64:
        case sem_type_kind::usize:
        case sem_type_kind::isize:   llvm_types_[i] = LLVMInt64TypeInContext(ctx_); body_done[i] = true; break;
        case sem_type_kind::i128:
        case sem_type_kind::u128:    llvm_types_[i] = LLVMInt128TypeInContext(ctx_); body_done[i] = true; break;
        case sem_type_kind::f32:     llvm_types_[i] = LLVMFloatTypeInContext(ctx_); body_done[i] = true; break;
        case sem_type_kind::f64:     llvm_types_[i] = LLVMDoubleTypeInContext(ctx_); body_done[i] = true; break;
        case sem_type_kind::pointer:  llvm_types_[i] = ptr_type(); body_done[i] = true; break;
        case sem_type_kind::ref_t:    llvm_types_[i] = ptr_type(); body_done[i] = true; break;
        case sem_type_kind::view_t:   llvm_types_[i] = view_struct_type(); body_done[i] = true; break;
        case sem_type_kind::unique_t: llvm_types_[i] = unique_struct_type(); body_done[i] = true; break;
        case sem_type_kind::shared_t: llvm_types_[i] = ptr_type(); body_done[i] = true; break;
        case sem_type_kind::runtime_iface_t:
          // All runtime I forms (borrow, mut borrow, unique, shared) are strictly 16 bytes { data, wit }
          llvm_types_[i] = unique_struct_type();
          body_done[i] = true;
          break;
        case sem_type_kind::variant_t: {
          // Preserve exact Sema size & alignment AND SysV AMD64 packing for scalar/16B-align8 variants
          uint32_t al = t.align ? t.align : 1u;
          if (t.size == 1 && al == 1) {
            llvm_types_[i] = LLVMInt8TypeInContext(ctx_);
          } else if (t.size == 2 && al == 2) {
            llvm_types_[i] = LLVMInt16TypeInContext(ctx_);
          } else if (t.size == 4 && al == 4) {
            llvm_types_[i] = LLVMInt32TypeInContext(ctx_);
          } else if (t.size == 8 && al == 8) {
            llvm_types_[i] = LLVMInt64TypeInContext(ctx_);
          } else if (t.size == 16 && al == 8) {
            LLVMTypeRef two[2] = {LLVMInt64TypeInContext(ctx_), LLVMInt64TypeInContext(ctx_)};
            llvm_types_[i] = LLVMStructTypeInContext(ctx_, two, 2, 0);
          } else {
            llvm_types_[i] = make_aligned_blob_type(t.size, al, nullptr);
          }
          body_done[i] = true;
          break;
        }
        case sem_type_kind::class_t:
        case sem_type_kind::tuple_t:
          llvm_types_[i] = LLVMStructCreateNamed(ctx_, t.name.c_str());
          break;
        case sem_type_kind::union_t: {
          llvm_types_[i] = make_aligned_blob_type(t.size, t.align ? t.align : 1u, t.name.c_str());
          body_done[i] = true;
          break;
        }
        case sem_type_kind::fn_ptr_t:
          llvm_types_[i] = ptr_type();
          body_done[i] = true;
          break;
        case sem_type_kind::enum_t:
        case sem_type_kind::flags_t:
        case sem_type_kind::array_t:
          break;
      }
    }

    // Pass 2: recursively resolve array_t, enum_t, flags_t, and struct bodies in dependency order
    auto ensure_type = [&](auto &self_rec, size_t idx) -> LLVMTypeRef {
      if (body_done[idx]) return llvm_types_[idx];
      body_done[idx] = true;
      const auto &t = sema_.types[idx];
      if (t.kind == sem_type_kind::enum_t || t.kind == sem_type_kind::flags_t) {
        llvm_types_[idx] = self_rec(self_rec, t.underlying_tid);
        return llvm_types_[idx];
      }
      if (t.kind == sem_type_kind::array_t) {
        LLVMTypeRef ety = self_rec(self_rec, t.elem_type_id);
        llvm_types_[idx] = LLVMArrayType2(ety, t.array_len);
        return llvm_types_[idx];
      }
      if (t.kind == sem_type_kind::class_t || t.kind == sem_type_kind::tuple_t) {
        std::vector<LLVMTypeRef> fts;
        for (const auto &f : t.fields) {
          fts.push_back(f.is_ref_capture ? ptr_type() : self_rec(self_rec, f.type_id));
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

  void declare_global_functors() {
    for (const auto &gf : sema_.global_functors) {
      const auto &ct = sema_.types[gf.class_tid];
      auto def_it = sema_.fn_expr_info.find("__field_defaults__" + ct.name);
      std::vector<LLVMValueRef> fvals;
      for (const auto &f : ct.fields) {
        LLVMTypeRef fty = llvm_types_[f.type_id];
        LLVMValueRef cval = LLVMConstNull(fty);
        if (f.default_expr && def_it != sema_.fn_expr_info.end()) {
          auto eit = def_it->second.find(f.default_expr);
          if (eit != def_it->second.end()) {
            const auto &dei = eit->second;
            sem_type_kind fk = sema_.types[f.type_id].kind;
            if (dei.is_const_int && (is_int_type(fk) || fk == sem_type_kind::enum_t || fk == sem_type_kind::flags_t)) {
              sem_type_kind uk = (fk == sem_type_kind::enum_t || fk == sem_type_kind::flags_t)
                                     ? sema_.types[sema_.types[f.type_id].underlying_tid].kind
                                     : fk;
              cval = LLVMConstInt(fty, static_cast<unsigned long long>(dei.const_int),
                                  is_signed_int(uk) ? 1 : 0);
            } else if (dei.is_const_float && is_float_type(fk)) {
              cval = LLVMConstReal(fty, dei.const_float);
            } else if (dei.is_const_bool && fk == sem_type_kind::bool_t) {
              cval = LLVMConstInt(LLVMInt1TypeInContext(ctx_), dei.const_bool ? 1 : 0, 0);
            }
          }
        }
        fvals.push_back(cval);
      }
      LLVMValueRef init_c = fvals.empty()
                                ? LLVMConstNull(llvm_types_[gf.class_tid])
                                : LLVMConstNamedStruct(llvm_types_[gf.class_tid], fvals.data(),
                                                       static_cast<unsigned>(fvals.size()));
      LLVMValueRef g = LLVMAddGlobal(mod_, llvm_types_[gf.class_tid], gf.global_sym.c_str());
      LLVMSetInitializer(g, init_c);
      LLVMSetLinkage(g, LLVMPrivateLinkage);
      LLVMSetGlobalConstant(g, gf.is_mut ? 0 : 1);
      LLVMSetAlignment(g, ct.align ? ct.align : 1u);
      global_functor_vals_[gf.global_sym] = g;
    }
  }

  LLVMValueRef make_const_str_view_for_elem(const std::string &utf8, uint32_t elem_tid) {
    sem_type_kind ek = sema_.types[elem_tid].kind;
    if (ek == sem_type_kind::c16) {
      std::vector<LLVMValueRef> units;
      LLVMTypeRef i16_ty = LLVMInt16TypeInContext(ctx_);
      size_t pos = 0;
      while (pos < utf8.size()) {
        uint8_t b0 = static_cast<uint8_t>(utf8[pos]);
        uint32_t cp = 0;
        if (b0 < 0x80u) { cp = b0; pos += 1; }
        else if ((b0 & 0xE0u) == 0xC0u && pos + 2 <= utf8.size()) {
          cp = ((b0 & 0x1Fu) << 6) | (static_cast<uint8_t>(utf8[pos + 1]) & 0x3Fu);
          pos += 2;
        } else if ((b0 & 0xF0u) == 0xE0u && pos + 3 <= utf8.size()) {
          cp = ((b0 & 0x0Fu) << 12) | ((static_cast<uint8_t>(utf8[pos + 1]) & 0x3Fu) << 6) |
               (static_cast<uint8_t>(utf8[pos + 2]) & 0x3Fu);
          pos += 3;
        } else if ((b0 & 0xF8u) == 0xF0u && pos + 4 <= utf8.size()) {
          cp = ((b0 & 0x07u) << 18) | ((static_cast<uint8_t>(utf8[pos + 1]) & 0x3Fu) << 12) |
               ((static_cast<uint8_t>(utf8[pos + 2]) & 0x3Fu) << 6) |
               (static_cast<uint8_t>(utf8[pos + 3]) & 0x3Fu);
          pos += 4;
        } else { cp = b0; pos += 1; }
        if (cp <= 0xFFFFu) {
          units.push_back(LLVMConstInt(i16_ty, cp, 0));
        } else {
          uint32_t u = cp - 0x10000u;
          units.push_back(LLVMConstInt(i16_ty, 0xD800u + (u >> 10), 0));
          units.push_back(LLVMConstInt(i16_ty, 0xDC00u + (u & 0x3FFu), 0));
        }
      }
      LLVMValueRef arr_c = LLVMConstArray2(i16_ty, units.empty() ? nullptr : units.data(), units.size());
      LLVMValueRef gv = LLVMAddGlobal(mod_, LLVMTypeOf(arr_c), ".str16");
      LLVMSetInitializer(gv, arr_c);
      LLVMSetGlobalConstant(gv, 1);
      LLVMSetLinkage(gv, LLVMPrivateLinkage);
      LLVMSetAlignment(gv, 2);
      LLVMValueRef vals[2] = {gv, LLVMConstInt(LLVMInt64TypeInContext(ctx_), units.size(), 0)};
      return LLVMConstStructInContext(ctx_, vals, 2, 0);
    }
    if (ek == sem_type_kind::c32) {
      std::vector<LLVMValueRef> units;
      LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx_);
      size_t pos = 0;
      while (pos < utf8.size()) {
        uint8_t b0 = static_cast<uint8_t>(utf8[pos]);
        uint32_t cp = 0;
        if (b0 < 0x80u) { cp = b0; pos += 1; }
        else if ((b0 & 0xE0u) == 0xC0u && pos + 2 <= utf8.size()) {
          cp = ((b0 & 0x1Fu) << 6) | (static_cast<uint8_t>(utf8[pos + 1]) & 0x3Fu);
          pos += 2;
        } else if ((b0 & 0xF0u) == 0xE0u && pos + 3 <= utf8.size()) {
          cp = ((b0 & 0x0Fu) << 12) | ((static_cast<uint8_t>(utf8[pos + 1]) & 0x3Fu) << 6) |
               (static_cast<uint8_t>(utf8[pos + 2]) & 0x3Fu);
          pos += 3;
        } else if ((b0 & 0xF8u) == 0xF0u && pos + 4 <= utf8.size()) {
          cp = ((b0 & 0x07u) << 18) | ((static_cast<uint8_t>(utf8[pos + 1]) & 0x3Fu) << 12) |
               ((static_cast<uint8_t>(utf8[pos + 2]) & 0x3Fu) << 6) |
               (static_cast<uint8_t>(utf8[pos + 3]) & 0x3Fu);
          pos += 4;
        } else { cp = b0; pos += 1; }
        units.push_back(LLVMConstInt(i32_ty, cp, 0));
      }
      LLVMValueRef arr_c = LLVMConstArray2(i32_ty, units.empty() ? nullptr : units.data(), units.size());
      LLVMValueRef gv = LLVMAddGlobal(mod_, LLVMTypeOf(arr_c), ".str32");
      LLVMSetInitializer(gv, arr_c);
      LLVMSetGlobalConstant(gv, 1);
      LLVMSetLinkage(gv, LLVMPrivateLinkage);
      LLVMSetAlignment(gv, 4);
      LLVMValueRef vals[2] = {gv, LLVMConstInt(LLVMInt64TypeInContext(ctx_), units.size(), 0)};
      return LLVMConstStructInContext(ctx_, vals, 2, 0);
    }
    LLVMValueRef str_const = LLVMConstStringInContext2(ctx_, utf8.data(), utf8.size(), 1);
    LLVMValueRef gv = LLVMAddGlobal(mod_, LLVMTypeOf(str_const), ".str");
    LLVMSetInitializer(gv, str_const);
    LLVMSetGlobalConstant(gv, 1);
    LLVMSetLinkage(gv, LLVMPrivateLinkage);
    LLVMSetUnnamedAddress(gv, LLVMGlobalUnnamedAddr);
    LLVMValueRef vals[2] = {gv, LLVMConstInt(LLVMInt64TypeInContext(ctx_), utf8.size(), 0)};
    return LLVMConstStructInContext(ctx_, vals, 2, 0);
  }

  void declare_static_vars() {
    for (const auto &sv : sema_.static_vars) {
      const auto &st = sema_.types[sv.type_id];
      LLVMTypeRef sty = llvm_types_[sv.type_id];
      LLVMValueRef init_c = LLVMConstNull(sty);
      if (!sv.zero_init) {
        if (sv.init.is_int) {
          if (st.kind == sem_type_kind::pointer) {
            LLVMValueRef iv = LLVMConstInt(LLVMInt64TypeInContext(ctx_),
                                           static_cast<unsigned long long>(sv.init.ival), 0);
            init_c = (sv.init.ival == 0) ? LLVMConstNull(sty) : LLVMConstIntToPtr(iv, sty);
          } else {
            sem_type_kind uk = (st.kind == sem_type_kind::enum_t || st.kind == sem_type_kind::flags_t)
                                   ? sema_.types[st.underlying_tid].kind
                                   : st.kind;
            init_c = LLVMConstInt(sty, static_cast<unsigned long long>(sv.init.ival),
                                  is_signed_int(uk) ? 1 : 0);
          }
        } else if (sv.init.is_float) {
          init_c = LLVMConstReal(sty, sv.init.fval);
        } else if (sv.init.is_bool) {
          init_c = LLVMConstInt(LLVMInt1TypeInContext(ctx_), sv.init.bval ? 1 : 0, 0);
        } else if (sv.init.is_str && st.kind == sem_type_kind::view_t) {
          init_c = make_const_str_view_for_elem(sv.init.sval, st.elem_type_id);
        }
      }
      LLVMValueRef g = LLVMAddGlobal(mod_, sty, sv.global_sym.c_str());
      LLVMSetInitializer(g, init_c);
      LLVMSetLinkage(g, LLVMPrivateLinkage);
      LLVMSetGlobalConstant(g, sv.is_mut ? 0 : 1);
      LLVMSetAlignment(g, st.align ? st.align : 1u);
      static_var_vals_[sv.global_sym] = g;
    }
  }

  void declare_module_consts() {
    for (const auto &mc : sema_.module_consts) {
      if (!mc.is_array) continue;
      const auto &at = sema_.types[mc.type_id];
      uint32_t etid = at.elem_type_id;
      LLVMTypeRef ety = llvm_types_[etid];
      sem_type_kind ek = sema_.types[etid].kind;
      std::vector<LLVMValueRef> elems;
      elems.reserve(mc.array_elems.size());
      for (const auto &ce : mc.array_elems) {
        if (ce.is_int) {
          sem_type_kind uk = (ek == sem_type_kind::enum_t || ek == sem_type_kind::flags_t)
                                 ? sema_.types[sema_.types[etid].underlying_tid].kind
                                 : ek;
          elems.push_back(LLVMConstInt(ety, static_cast<unsigned long long>(ce.ival),
                                       is_signed_int(uk) ? 1 : 0));
        } else if (ce.is_float) {
          elems.push_back(LLVMConstReal(ety, ce.fval));
        } else if (ce.is_bool) {
          elems.push_back(LLVMConstInt(LLVMInt1TypeInContext(ctx_), ce.bval ? 1 : 0, 0));
        } else if (ce.is_str && ek == sem_type_kind::view_t) {
          elems.push_back(make_const_str_view_for_elem(ce.sval, sema_.types[etid].elem_type_id));
        } else {
          elems.push_back(LLVMConstNull(ety));
        }
      }
      LLVMValueRef arr_c = LLVMConstArray2(ety, elems.empty() ? nullptr : elems.data(), elems.size());
      LLVMValueRef g = LLVMAddGlobal(mod_, llvm_types_[mc.type_id], mc.global_sym.c_str());
      LLVMSetInitializer(g, arr_c);
      LLVMSetGlobalConstant(g, 1);
      LLVMSetLinkage(g, LLVMPrivateLinkage);
      LLVMSetAlignment(g, at.align ? at.align : 1u);
      module_const_vals_[mc.global_sym] = g;
    }
  }

  void declare_rt_hooks() {
    if (!sema_.uses_rt_hooks) return;
    LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx_);
    LLVMTypeRef arr_ty = LLVMArrayType2(i64_ty, 3);
    LLVMValueRef zeros[3] = {
        LLVMConstInt(i64_ty, 0, 0),
        LLVMConstInt(i64_ty, 0, 0),
        LLVMConstInt(i64_ty, 0, 0)
    };
    LLVMValueRef g = LLVMAddGlobal(mod_, arr_ty, "__ta_rt_hooks");
    LLVMSetInitializer(g, LLVMConstArray2(i64_ty, zeros, 3));
    LLVMSetGlobalConstant(g, 0);
    LLVMSetLinkage(g, LLVMPrivateLinkage);
    LLVMSetSection(g, TA_SEC_RT_HOOKS);
    LLVMSetAlignment(g, 8);
    rt_hooks_global_ = g;
  }

  void declare_link_id_slots() {
    LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx_);
    for (const auto &req : sema_.link_id_reqs) {
      LLVMValueRef g = LLVMAddGlobal(mod_, i64_ty, req.slot_symbol.c_str());
      LLVMSetInitializer(g, LLVMConstInt(i64_ty, UINT64_MAX, 0));
      LLVMSetGlobalConstant(g, 0);
      LLVMSetLinkage(g, LLVMExternalLinkage);
      LLVMSetSection(g, ".data");
      LLVMSetAlignment(g, 8);
      lid_globals_[req.slot_symbol] = g;
    }
  }

  LLVMValueRef emit_str_lit_view(const std::string &s) {
    LLVMValueRef str_const = LLVMConstStringInContext2(ctx_, s.data(), s.size(), 1);
    LLVMValueRef gv = LLVMAddGlobal(mod_, LLVMTypeOf(str_const), ".str");
    LLVMSetInitializer(gv, str_const);
    LLVMSetGlobalConstant(gv, 1);
    LLVMSetLinkage(gv, LLVMPrivateLinkage);
    LLVMSetUnnamedAddress(gv, LLVMGlobalUnnamedAddr);
    LLVMValueRef len_v = LLVMConstInt(LLVMInt64TypeInContext(ctx_), s.size(), 0);
    return make_view_value(gv, len_v);
  }

  LLVMValueRef emit_tavl_const(const tavl_value &v, uint32_t tid) {
    switch (v.kind) {
      case tavl_kind::bool_v:
        return LLVMConstInt(LLVMInt1TypeInContext(ctx_), v.bool_val ? 1 : 0, 0);
      case tavl_kind::int_v:
        return LLVMConstInt(llvm_types_[tid], static_cast<unsigned long long>(v.int_val), 1);
      case tavl_kind::float_v:
        return LLVMConstReal(llvm_types_[tid], v.float_val);
      case tavl_kind::str_v:
        return emit_str_lit_view(v.str_val);
      case tavl_kind::object_v: {
        const auto &st = sema_.types[tid];
        LLVMValueRef agg = LLVMGetUndef(llvm_types_[tid]);
        for (size_t i = 0; i < v.fields.size() && i < st.fields.size(); ++i) {
          LLVMValueRef fv = emit_tavl_const(v.fields[i].second, st.fields[i].type_id);
          agg = LLVMBuildInsertValue(builder_, agg, fv, static_cast<unsigned>(i), "tv.ins");
        }
        return agg;
      }
      case tavl_kind::tuple_v: {
        const auto &st = sema_.types[tid];
        LLVMValueRef agg = LLVMGetUndef(llvm_types_[tid]);
        if (v.is_named_tuple) {
          for (size_t i = 0; i < v.fields.size() && i < st.fields.size(); ++i) {
            LLVMValueRef fv = emit_tavl_const(v.fields[i].second, st.fields[i].type_id);
            agg = LLVMBuildInsertValue(builder_, agg, fv, static_cast<unsigned>(i), "tv.ins");
          }
        } else {
          for (size_t i = 0; i < v.elems.size() && i < st.fields.size(); ++i) {
            LLVMValueRef fv = emit_tavl_const(v.elems[i], st.fields[i].type_id);
            agg = LLVMBuildInsertValue(builder_, agg, fv, static_cast<unsigned>(i), "tv.ins");
          }
        }
        return agg;
      }
      case tavl_kind::array_v: {
        const auto &st = sema_.types[tid];
        LLVMValueRef agg = LLVMGetUndef(llvm_types_[tid]);
        for (size_t i = 0; i < v.elems.size(); ++i) {
          uint32_t etid = (st.kind == sem_type_kind::array_t) ? st.elem_type_id : st.fields[i].type_id;
          LLVMValueRef fv = emit_tavl_const(v.elems[i], etid);
          agg = LLVMBuildInsertValue(builder_, agg, fv, static_cast<unsigned>(i), "tv.ins");
        }
        return agg;
      }
    }
    return LLVMConstNull(llvm_types_[tid]);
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

  LLVMValueRef emit_variant_payload_ptr(LLVMValueRef var_ptr, uint32_t vtid) {
    const auto &vt = sema_.types[vtid];
    LLVMValueRef off_v = LLVMConstInt(LLVMInt64TypeInContext(ctx_), vt.variant_payload_off, 0);
    return LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), var_ptr, &off_v, 1, "v.pay");
  }

  LLVMValueRef emit_variant_extract_payload(LLVMValueRef var_ptr, uint32_t vtid, uint32_t alt_tid) {
    if (sema_.types[alt_tid].kind == sem_type_kind::unit) return nullptr;
    LLVMValueRef pptr = emit_variant_payload_ptr(var_ptr, vtid);
    return LLVMBuildLoad2(builder_, llvm_types_[alt_tid], pptr, "v.val");
  }

  void emit_freestanding_mem_builtins() {
    LLVMTypeRef pty = ptr_type();
    LLVMTypeRef i8_ty = LLVMInt8TypeInContext(ctx_);
    LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx_);
    LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx_);
    unsigned nounwind_kind = LLVMGetEnumAttributeKindForName("nounwind", 8);

    auto setup_fn = [&](const char *name, LLVMTypeRef fty) -> LLVMValueRef {
      LLVMValueRef fn = LLVMGetNamedFunction(mod_, name);
      if (fn && LLVMGetFirstBasicBlock(fn) != nullptr) return nullptr; // already defined
      if (!fn) fn = LLVMAddFunction(mod_, name, fty);
      LLVMSetLinkage(fn, LLVMWeakAnyLinkage);
      LLVMSetVisibility(fn, LLVMHiddenVisibility);
      if (nounwind_kind != 0) {
        LLVMAddAttributeAtIndex(fn, LLVMAttributeFunctionIndex,
                                LLVMCreateEnumAttribute(ctx_, nounwind_kind, 0));
      }
      LLVMAddAttributeAtIndex(fn, LLVMAttributeFunctionIndex,
                              LLVMCreateStringAttribute(ctx_, "no-builtins", 11, "", 0));
      return fn;
    };

    // 1. ptr @memset(ptr %dst, i32 %val, i64 %len)
    {
      LLVMTypeRef ps[3] = {pty, i32_ty, i64_ty};
      LLVMValueRef fn = setup_fn("memset", LLVMFunctionType(pty, ps, 3, 0));
      if (fn) {
        LLVMBasicBlockRef entry = LLVMAppendBasicBlockInContext(ctx_, fn, "entry");
        LLVMBasicBlockRef cond = LLVMAppendBasicBlockInContext(ctx_, fn, "cond");
        LLVMBasicBlockRef body = LLVMAppendBasicBlockInContext(ctx_, fn, "body");
        LLVMBasicBlockRef done = LLVMAppendBasicBlockInContext(ctx_, fn, "done");
        LLVMPositionBuilderAtEnd(builder_, entry);
        LLVMValueRef dst = LLVMGetParam(fn, 0);
        LLVMValueRef bval = LLVMBuildTrunc(builder_, LLVMGetParam(fn, 1), i8_ty, "b");
        LLVMValueRef len = LLVMGetParam(fn, 2);
        LLVMValueRef idx_slot = LLVMBuildAlloca(builder_, i64_ty, "i");
        LLVMBuildStore(builder_, LLVMConstInt(i64_ty, 0, 0), idx_slot);
        LLVMBuildBr(builder_, cond);
        LLVMPositionBuilderAtEnd(builder_, cond);
        LLVMValueRef i = LLVMBuildLoad2(builder_, i64_ty, idx_slot, "iv");
        LLVMBuildCondBr(builder_, LLVMBuildICmp(builder_, LLVMIntULT, i, len, "c"), body, done);
        LLVMPositionBuilderAtEnd(builder_, body);
        LLVMValueRef p = LLVMBuildGEP2(builder_, i8_ty, dst, &i, 1, "p");
        LLVMBuildStore(builder_, bval, p);
        LLVMBuildStore(builder_, LLVMBuildAdd(builder_, i, LLVMConstInt(i64_ty, 1, 0), "ni"), idx_slot);
        LLVMBuildBr(builder_, cond);
        LLVMPositionBuilderAtEnd(builder_, done);
        LLVMBuildRet(builder_, dst);
      }
    }

    // 2. ptr @memcpy(ptr %dst, ptr %src, i64 %len)
    {
      LLVMTypeRef ps[3] = {pty, pty, i64_ty};
      LLVMValueRef fn = setup_fn("memcpy", LLVMFunctionType(pty, ps, 3, 0));
      if (fn) {
        LLVMBasicBlockRef entry = LLVMAppendBasicBlockInContext(ctx_, fn, "entry");
        LLVMBasicBlockRef cond = LLVMAppendBasicBlockInContext(ctx_, fn, "cond");
        LLVMBasicBlockRef body = LLVMAppendBasicBlockInContext(ctx_, fn, "body");
        LLVMBasicBlockRef done = LLVMAppendBasicBlockInContext(ctx_, fn, "done");
        LLVMPositionBuilderAtEnd(builder_, entry);
        LLVMValueRef dst = LLVMGetParam(fn, 0);
        LLVMValueRef src = LLVMGetParam(fn, 1);
        LLVMValueRef len = LLVMGetParam(fn, 2);
        LLVMValueRef idx_slot = LLVMBuildAlloca(builder_, i64_ty, "i");
        LLVMBuildStore(builder_, LLVMConstInt(i64_ty, 0, 0), idx_slot);
        LLVMBuildBr(builder_, cond);
        LLVMPositionBuilderAtEnd(builder_, cond);
        LLVMValueRef i = LLVMBuildLoad2(builder_, i64_ty, idx_slot, "iv");
        LLVMBuildCondBr(builder_, LLVMBuildICmp(builder_, LLVMIntULT, i, len, "c"), body, done);
        LLVMPositionBuilderAtEnd(builder_, body);
        LLVMValueRef sp = LLVMBuildGEP2(builder_, i8_ty, src, &i, 1, "sp");
        LLVMValueRef dp = LLVMBuildGEP2(builder_, i8_ty, dst, &i, 1, "dp");
        LLVMBuildStore(builder_, LLVMBuildLoad2(builder_, i8_ty, sp, "v"), dp);
        LLVMBuildStore(builder_, LLVMBuildAdd(builder_, i, LLVMConstInt(i64_ty, 1, 0), "ni"), idx_slot);
        LLVMBuildBr(builder_, cond);
        LLVMPositionBuilderAtEnd(builder_, done);
        LLVMBuildRet(builder_, dst);
      }
    }

    // 3. ptr @memmove(ptr %dst, ptr %src, i64 %len)
    {
      LLVMTypeRef ps[3] = {pty, pty, i64_ty};
      LLVMValueRef fn = setup_fn("memmove", LLVMFunctionType(pty, ps, 3, 0));
      if (fn) {
        LLVMBasicBlockRef entry = LLVMAppendBasicBlockInContext(ctx_, fn, "entry");
        LLVMBasicBlockRef fwd_c = LLVMAppendBasicBlockInContext(ctx_, fn, "fwd.c");
        LLVMBasicBlockRef fwd_b = LLVMAppendBasicBlockInContext(ctx_, fn, "fwd.b");
        LLVMBasicBlockRef bwd_c = LLVMAppendBasicBlockInContext(ctx_, fn, "bwd.c");
        LLVMBasicBlockRef bwd_b = LLVMAppendBasicBlockInContext(ctx_, fn, "bwd.b");
        LLVMBasicBlockRef done = LLVMAppendBasicBlockInContext(ctx_, fn, "done");
        LLVMPositionBuilderAtEnd(builder_, entry);
        LLVMValueRef dst = LLVMGetParam(fn, 0);
        LLVMValueRef src = LLVMGetParam(fn, 1);
        LLVMValueRef len = LLVMGetParam(fn, 2);
        LLVMValueRef idx_slot = LLVMBuildAlloca(builder_, i64_ty, "i");
        LLVMValueRef di = LLVMBuildPtrToInt(builder_, dst, i64_ty, "di");
        LLVMValueRef si = LLVMBuildPtrToInt(builder_, src, i64_ty, "si");
        LLVMValueRef is_bwd = LLVMBuildICmp(builder_, LLVMIntUGT, di, si, "bwd");
        LLVMBuildStore(builder_, LLVMBuildSelect(builder_, is_bwd, len, LLVMConstInt(i64_ty, 0, 0), "init"), idx_slot);
        LLVMBuildCondBr(builder_, is_bwd, bwd_c, fwd_c);

        LLVMPositionBuilderAtEnd(builder_, fwd_c);
        LLVMValueRef fi = LLVMBuildLoad2(builder_, i64_ty, idx_slot, "fi");
        LLVMBuildCondBr(builder_, LLVMBuildICmp(builder_, LLVMIntULT, fi, len, "fc"), fwd_b, done);
        LLVMPositionBuilderAtEnd(builder_, fwd_b);
        LLVMValueRef fsp = LLVMBuildGEP2(builder_, i8_ty, src, &fi, 1, "fsp");
        LLVMValueRef fdp = LLVMBuildGEP2(builder_, i8_ty, dst, &fi, 1, "fdp");
        LLVMBuildStore(builder_, LLVMBuildLoad2(builder_, i8_ty, fsp, "fv"), fdp);
        LLVMBuildStore(builder_, LLVMBuildAdd(builder_, fi, LLVMConstInt(i64_ty, 1, 0), "nfi"), idx_slot);
        LLVMBuildBr(builder_, fwd_c);

        LLVMPositionBuilderAtEnd(builder_, bwd_c);
        LLVMValueRef bi = LLVMBuildLoad2(builder_, i64_ty, idx_slot, "bi");
        LLVMBuildCondBr(builder_, LLVMBuildICmp(builder_, LLVMIntUGT, bi, LLVMConstInt(i64_ty, 0, 0), "bc"), bwd_b, done);
        LLVMPositionBuilderAtEnd(builder_, bwd_b);
        LLVMValueRef nbi = LLVMBuildSub(builder_, bi, LLVMConstInt(i64_ty, 1, 0), "nbi");
        LLVMValueRef bsp = LLVMBuildGEP2(builder_, i8_ty, src, &nbi, 1, "bsp");
        LLVMValueRef bdp = LLVMBuildGEP2(builder_, i8_ty, dst, &nbi, 1, "bdp");
        LLVMBuildStore(builder_, LLVMBuildLoad2(builder_, i8_ty, bsp, "bv"), bdp);
        LLVMBuildStore(builder_, nbi, idx_slot);
        LLVMBuildBr(builder_, bwd_c);

        LLVMPositionBuilderAtEnd(builder_, done);
        LLVMBuildRet(builder_, dst);
      }
    }

    // 4. i32 @memcmp / @bcmp (only if referenced by LLVM optimizer)
    for (const char *cname : {"memcmp", "bcmp"}) {
      if (!LLVMGetNamedFunction(mod_, cname)) continue;
      LLVMTypeRef ps[3] = {pty, pty, i64_ty};
      LLVMValueRef fn = setup_fn(cname, LLVMFunctionType(i32_ty, ps, 3, 0));
      if (!fn) continue;
      LLVMBasicBlockRef entry = LLVMAppendBasicBlockInContext(ctx_, fn, "entry");
      LLVMBasicBlockRef cond = LLVMAppendBasicBlockInContext(ctx_, fn, "cond");
      LLVMBasicBlockRef body = LLVMAppendBasicBlockInContext(ctx_, fn, "body");
      LLVMBasicBlockRef diff = LLVMAppendBasicBlockInContext(ctx_, fn, "diff");
      LLVMBasicBlockRef step = LLVMAppendBasicBlockInContext(ctx_, fn, "step");
      LLVMBasicBlockRef done = LLVMAppendBasicBlockInContext(ctx_, fn, "done");
      LLVMPositionBuilderAtEnd(builder_, entry);
      LLVMValueRef a = LLVMGetParam(fn, 0);
      LLVMValueRef b = LLVMGetParam(fn, 1);
      LLVMValueRef len = LLVMGetParam(fn, 2);
      LLVMValueRef idx_slot = LLVMBuildAlloca(builder_, i64_ty, "i");
      LLVMBuildStore(builder_, LLVMConstInt(i64_ty, 0, 0), idx_slot);
      LLVMBuildBr(builder_, cond);
      LLVMPositionBuilderAtEnd(builder_, cond);
      LLVMValueRef i = LLVMBuildLoad2(builder_, i64_ty, idx_slot, "iv");
      LLVMBuildCondBr(builder_, LLVMBuildICmp(builder_, LLVMIntULT, i, len, "c"), body, done);
      LLVMPositionBuilderAtEnd(builder_, body);
      LLVMValueRef ap = LLVMBuildGEP2(builder_, i8_ty, a, &i, 1, "ap");
      LLVMValueRef bp = LLVMBuildGEP2(builder_, i8_ty, b, &i, 1, "bp");
      LLVMValueRef av = LLVMBuildZExt(builder_, LLVMBuildLoad2(builder_, i8_ty, ap, "ab"), i32_ty, "ai");
      LLVMValueRef bv = LLVMBuildZExt(builder_, LLVMBuildLoad2(builder_, i8_ty, bp, "bb"), i32_ty, "bi");
      LLVMBuildCondBr(builder_, LLVMBuildICmp(builder_, LLVMIntNE, av, bv, "ne"), diff, step);
      LLVMPositionBuilderAtEnd(builder_, diff);
      LLVMBuildRet(builder_, LLVMBuildSub(builder_, av, bv, "d"));
      LLVMPositionBuilderAtEnd(builder_, step);
      LLVMBuildStore(builder_, LLVMBuildAdd(builder_, i, LLVMConstInt(i64_ty, 1, 0), "ni"), idx_slot);
      LLVMBuildBr(builder_, cond);
      LLVMPositionBuilderAtEnd(builder_, done);
      LLVMBuildRet(builder_, LLVMConstInt(i32_ty, 0, 0));
    }
  }

  LLVMValueRef udivrem128_fn_ = nullptr;

  LLVMValueRef get_or_emit_udivrem128() {
    if (udivrem128_fn_) return udivrem128_fn_;
    LLVMTypeRef i128_ty = LLVMInt128TypeInContext(ctx_);
    LLVMTypeRef i32_ty  = LLVMInt32TypeInContext(ctx_);
    LLVMTypeRef ret_elems[2] = {i128_ty, i128_ty};
    LLVMTypeRef ret_ty = LLVMStructTypeInContext(ctx_, ret_elems, 2, 0);
    LLVMTypeRef p_tys[2] = {i128_ty, i128_ty};
    LLVMTypeRef fty = LLVMFunctionType(ret_ty, p_tys, 2, 0);
    LLVMValueRef fn = LLVMAddFunction(mod_, "__ta_udivrem128", fty);
    LLVMSetLinkage(fn, LLVMPrivateLinkage);
    unsigned nounwind_kind = LLVMGetEnumAttributeKindForName("nounwind", 8);
    if (nounwind_kind != 0) {
      LLVMAddAttributeAtIndex(fn, LLVMAttributeFunctionIndex,
                              LLVMCreateEnumAttribute(ctx_, nounwind_kind, 0));
    }
    udivrem128_fn_ = fn;

    LLVMBasicBlockRef saved_bb = LLVMGetInsertBlock(builder_);
    LLVMBasicBlockRef entry = LLVMAppendBasicBlockInContext(ctx_, fn, "entry");
    LLVMBasicBlockRef loop  = LLVMAppendBasicBlockInContext(ctx_, fn, "loop");
    LLVMBasicBlockRef sub_b = LLVMAppendBasicBlockInContext(ctx_, fn, "sub");
    LLVMBasicBlockRef next  = LLVMAppendBasicBlockInContext(ctx_, fn, "next");
    LLVMBasicBlockRef done  = LLVMAppendBasicBlockInContext(ctx_, fn, "done");

    LLVMPositionBuilderAtEnd(builder_, entry);
    LLVMValueRef num = LLVMGetParam(fn, 0);
    LLVMValueRef den = LLVMGetParam(fn, 1);
    LLVMValueRef q_slot = LLVMBuildAlloca(builder_, i128_ty, "q");
    LLVMValueRef r_slot = LLVMBuildAlloca(builder_, i128_ty, "r");
    LLVMValueRef i_slot = LLVMBuildAlloca(builder_, i32_ty, "i");
    LLVMBuildStore(builder_, LLVMConstInt(i128_ty, 0, 0), q_slot);
    LLVMBuildStore(builder_, LLVMConstInt(i128_ty, 0, 0), r_slot);
    LLVMBuildStore(builder_, LLVMConstInt(i32_ty, 128, 0), i_slot);
    LLVMBuildBr(builder_, loop);

    LLVMPositionBuilderAtEnd(builder_, loop);
    LLVMValueRef cnt = LLVMBuildLoad2(builder_, i32_ty, i_slot, "cnt");
    LLVMValueRef bit_idx = LLVMBuildSub(builder_, cnt, LLVMConstInt(i32_ty, 1, 0), "bidx");
    LLVMBuildStore(builder_, bit_idx, i_slot);
    LLVMValueRef r_cur = LLVMBuildLoad2(builder_, i128_ty, r_slot, "rc");
    LLVMValueRef r_shl = LLVMBuildShl(builder_, r_cur, LLVMConstInt(i128_ty, 1, 0), "rsh");
    LLVMValueRef bidx128 = LLVMBuildZExt(builder_, bit_idx, i128_ty, "b128");
    LLVMValueRef n_bit = LLVMBuildAnd(builder_, LLVMBuildLShr(builder_, num, bidx128, "nsh"),
                                      LLVMConstInt(i128_ty, 1, 0), "nbit");
    LLVMValueRef r_new = LLVMBuildOr(builder_, r_shl, n_bit, "rn");
    LLVMBuildStore(builder_, r_new, r_slot);
    LLVMValueRef ge = LLVMBuildICmp(builder_, LLVMIntUGE, r_new, den, "ge");
    LLVMBuildCondBr(builder_, ge, sub_b, next);

    LLVMPositionBuilderAtEnd(builder_, sub_b);
    LLVMValueRef r_sub = LLVMBuildSub(builder_, r_new, den, "rsub");
    LLVMBuildStore(builder_, r_sub, r_slot);
    LLVMValueRef q_cur = LLVMBuildLoad2(builder_, i128_ty, q_slot, "qc");
    LLVMValueRef q_bit = LLVMBuildShl(builder_, LLVMConstInt(i128_ty, 1, 0), bidx128, "qbit");
    LLVMBuildStore(builder_, LLVMBuildOr(builder_, q_cur, q_bit, "qn"), q_slot);
    LLVMBuildBr(builder_, next);

    LLVMPositionBuilderAtEnd(builder_, next);
    LLVMValueRef more = LLVMBuildICmp(builder_, LLVMIntNE, bit_idx, LLVMConstInt(i32_ty, 0, 0), "more");
    LLVMBuildCondBr(builder_, more, loop, done);

    LLVMPositionBuilderAtEnd(builder_, done);
    LLVMValueRef q_fin = LLVMBuildLoad2(builder_, i128_ty, q_slot, "qf");
    LLVMValueRef r_fin = LLVMBuildLoad2(builder_, i128_ty, r_slot, "rf");
    LLVMValueRef res = LLVMGetUndef(ret_ty);
    res = LLVMBuildInsertValue(builder_, res, q_fin, 0, "res0");
    res = LLVMBuildInsertValue(builder_, res, r_fin, 1, "res1");
    LLVMBuildRet(builder_, res);

    if (saved_bb) LLVMPositionBuilderAtEnd(builder_, saved_bb);
    return fn;
  }

  static uint32_t int_kind_bits(sem_type_kind k) {
    switch (k) {
      case sem_type_kind::i8:  case sem_type_kind::u8:  case sem_type_kind::c8:  return 8u;
      case sem_type_kind::i16: case sem_type_kind::u16: case sem_type_kind::c16: return 16u;
      case sem_type_kind::i32: case sem_type_kind::u32: case sem_type_kind::c32: return 32u;
      case sem_type_kind::i64: case sem_type_kind::u64:
      case sem_type_kind::isize: case sem_type_kind::usize: return 64u;
      case sem_type_kind::i128: case sem_type_kind::u128: return 128u;
      default: return 64u;
    }
  }

  LLVMValueRef emit_checked_int_div_rem(LLVMValueRef l, LLVMValueRef r, sem_type_kind k, bool is_rem) {
    LLVMTypeRef ty = LLVMTypeOf(l);
    bool is_sgn = is_signed_int(k);
    uint32_t bits = int_kind_bits(k);

    LLVMValueRef zero = LLVMConstInt(ty, 0, 0);
    LLVMValueRef is_zero = LLVMBuildICmp(builder_, LLVMIntEQ, r, zero, "div.z");
    LLVMValueRef bad = is_zero;
    if (is_sgn) {
      LLVMValueRef neg1 = LLVMConstAllOnes(ty);
      LLVMValueRef int_min = LLVMBuildShl(builder_, LLVMConstInt(ty, 1, 0),
                                          LLVMConstInt(ty, bits - 1u, 0), "div.min");
      LLVMValueRef ovf = LLVMBuildAnd(builder_,
                                      LLVMBuildICmp(builder_, LLVMIntEQ, l, int_min, "div.ismin"),
                                      LLVMBuildICmp(builder_, LLVMIntEQ, r, neg1, "div.isneg1"),
                                      "div.ovf");
      bad = LLVMBuildOr(builder_, is_zero, ovf, "div.bad");
    }
    LLVMBasicBlockRef trap_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "div.trap");
    LLVMBasicBlockRef ok_bb   = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "div.ok");
    LLVMBuildCondBr(builder_, bad, trap_bb, ok_bb);
    LLVMPositionBuilderAtEnd(builder_, trap_bb);
    emit_runtime_trap("div");
    LLVMPositionBuilderAtEnd(builder_, ok_bb);

    if (bits == 128u) {
      LLVMValueRef helper = get_or_emit_udivrem128();
      LLVMTypeRef i128_ty = LLVMInt128TypeInContext(ctx_);
      LLVMTypeRef ret_elems[2] = {i128_ty, i128_ty};
      LLVMTypeRef hty = LLVMFunctionType(LLVMStructTypeInContext(ctx_, ret_elems, 2, 0),
                                         ret_elems, 2, 0);
      if (!is_sgn) {
        LLVMValueRef args[2] = {l, r};
        LLVMValueRef qr = LLVMBuildCall2(builder_, hty, helper, args, 2, "udr128");
        return LLVMBuildExtractValue(builder_, qr, is_rem ? 1u : 0u, is_rem ? "urem128" : "udiv128");
      }
      LLVMValueRef l_neg = LLVMBuildICmp(builder_, LLVMIntSLT, l, zero, "ln");
      LLVMValueRef r_neg = LLVMBuildICmp(builder_, LLVMIntSLT, r, zero, "rn");
      LLVMValueRef abs_l = LLVMBuildSelect(builder_, l_neg, LLVMBuildNeg(builder_, l, "nl"), l, "al");
      LLVMValueRef abs_r = LLVMBuildSelect(builder_, r_neg, LLVMBuildNeg(builder_, r, "nr"), r, "ar");
      LLVMValueRef args[2] = {abs_l, abs_r};
      LLVMValueRef qr = LLVMBuildCall2(builder_, hty, helper, args, 2, "sdr128");
      LLVMValueRef raw = LLVMBuildExtractValue(builder_, qr, is_rem ? 1u : 0u, "sr128");
      LLVMValueRef need_neg = is_rem ? l_neg : LLVMBuildXor(builder_, l_neg, r_neg, "qneg");
      return LLVMBuildSelect(builder_, need_neg, LLVMBuildNeg(builder_, raw, "nres"), raw,
                             is_rem ? "srem128" : "sdiv128");
    }

    if (is_rem) {
      return is_sgn ? LLVMBuildSRem(builder_, l, r, "srem") : LLVMBuildURem(builder_, l, r, "urem");
    }
    return is_sgn ? LLVMBuildSDiv(builder_, l, r, "sdiv") : LLVMBuildUDiv(builder_, l, r, "udiv");
  }

  LLVMValueRef emit_checked_int_shift(LLVMValueRef l, LLVMValueRef r, sem_type_kind k, bool is_right) {
    LLVMTypeRef ty = LLVMTypeOf(l);
    uint32_t bits = int_kind_bits(k);
    LLVMValueRef oob = LLVMBuildICmp(builder_, LLVMIntUGE, r, LLVMConstInt(ty, bits, 0), "sh.oob");
    LLVMBasicBlockRef trap_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "sh.trap");
    LLVMBasicBlockRef ok_bb   = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "sh.ok");
    LLVMBuildCondBr(builder_, oob, trap_bb, ok_bb);
    LLVMPositionBuilderAtEnd(builder_, trap_bb);
    emit_runtime_trap("sh");
    LLVMPositionBuilderAtEnd(builder_, ok_bb);
    if (!is_right) return LLVMBuildShl(builder_, l, r, "shl");
    return is_signed_int(k) ? LLVMBuildAShr(builder_, l, r, "ashr")
                            : LLVMBuildLShr(builder_, l, r, "lshr");
  }

  bool fn_pure_has_mut_param(const sem_fn &sf) const {
    for (const auto &p : sf.params) {
      const auto &pt = sema_.types[p.type_id];
      if (p.is_mut) return true;
      if (pt.kind == sem_type_kind::ref_t && pt.is_mut_ref) return true;
      if (pt.kind == sem_type_kind::view_t && pt.is_mut_view) return true;
      if (pt.kind == sem_type_kind::pointer) return true;
      if (pt.kind == sem_type_kind::runtime_iface_t &&
          (pt.runtime_own == TA_OWN_MUT_BORROW || pt.runtime_own == TA_OWN_UNIQUE)) {
        return true;
      }
    }
    return false;
  }

  bool fn_pure_reads_memory(const sem_fn &sf) const {
    if (sf.is_extern) return true;
    for (const auto &p : sf.params) {
      const auto &pt = sema_.types[p.type_id];
      if (param_passed_by_ptr(p, pt, sf.is_copy)) return true;
      if (pt.kind == sem_type_kind::view_t || pt.kind == sem_type_kind::runtime_iface_t ||
          pt.kind == sem_type_kind::unique_t || pt.kind == sem_type_kind::shared_t ||
          pt.kind == sem_type_kind::ref_t ||
          pt.kind == sem_type_kind::pointer || pt.is_move_only) {
        return true;
      }
    }
    auto eit = sema_.fn_expr_info.find(sf.elf_symbol);
    if (eit != sema_.fn_expr_info.end()) {
      for (const auto &[ep, ei] : eit->second) {
        (void)ep;
        if (ei.is_error_slot || ei.is_const_str ||
            ei.builtin == expr_builtin_op::link_id_slot ||
            ei.builtin == expr_builtin_op::enum_name_op ||
            ei.builtin == expr_builtin_op::enum_from_name_op ||
            ei.builtin == expr_builtin_op::str_eq ||
            ei.builtin == expr_builtin_op::str_ne) {
          return true;
        }
      }
    }
    return false;
  }

  struct abi_slot_desc {
    enum class mode_t { direct, by_ptr, coerced_single, coerced_pair, indirect_sret, indirect_byval, ignore };
    mode_t mode = mode_t::direct;
    LLVMTypeRef ty0 = nullptr;
    LLVMTypeRef ty1 = nullptr;
    uint32_t orig_tid = 0;
    unsigned llvm_arg_idx = 0; // 0-based index into LLVM function parameter list
  };
  struct fn_abi_desc {
    bool is_c_abi = false;
    abi_slot_desc ret;
    std::vector<abi_slot_desc> params;
  };
  std::unordered_map<std::string, fn_abi_desc> fn_abis_;

  enum class sysv_eb_class : uint8_t { no_class = 0, sse = 1, integer = 2, memory = 3 };

  static sysv_eb_class merge_sysv_eb(sysv_eb_class a, sysv_eb_class b) {
    if (a == b) return a;
    if (a == sysv_eb_class::no_class) return b;
    if (b == sysv_eb_class::no_class) return a;
    if (a == sysv_eb_class::memory || b == sysv_eb_class::memory) return sysv_eb_class::memory;
    if (a == sysv_eb_class::integer || b == sysv_eb_class::integer) return sysv_eb_class::integer;
    return sysv_eb_class::sse;
  }

  void classify_sysv_rec(uint32_t tid, uint32_t base_off, sysv_eb_class eb[2], bool eb_has_f64[2]) {
    const auto &t = sema_.types[tid];
    auto add_range = [&](uint32_t off, uint32_t sz, sysv_eb_class cls, bool is_f64) {
      if (sz == 0) return;
      uint32_t end = off + sz;
      if (off < 8u && end > 0u) {
        eb[0] = merge_sysv_eb(eb[0], cls);
        if (is_f64) eb_has_f64[0] = true;
      }
      if (end > 8u && off < 16u) {
        eb[1] = merge_sysv_eb(eb[1], cls);
        if (is_f64) eb_has_f64[1] = true;
      }
    };
    switch (t.kind) {
      case sem_type_kind::unit: return;
      case sem_type_kind::bool_t:
      case sem_type_kind::i8: case sem_type_kind::u8: case sem_type_kind::c8:
      case sem_type_kind::i16: case sem_type_kind::u16: case sem_type_kind::c16:
      case sem_type_kind::i32: case sem_type_kind::u32: case sem_type_kind::c32:
      case sem_type_kind::i64: case sem_type_kind::u64:
      case sem_type_kind::isize: case sem_type_kind::usize:
      case sem_type_kind::i128: case sem_type_kind::u128:
      case sem_type_kind::pointer: case sem_type_kind::error_t:
      case sem_type_kind::ref_t: case sem_type_kind::shared_t: case sem_type_kind::fn_ptr_t:
        add_range(base_off, t.size, sysv_eb_class::integer, false);
        return;
      case sem_type_kind::f32:
        add_range(base_off, 4u, sysv_eb_class::sse, false);
        return;
      case sem_type_kind::f64:
        add_range(base_off, 8u, sysv_eb_class::sse, true);
        return;
      case sem_type_kind::enum_t:
      case sem_type_kind::flags_t:
        classify_sysv_rec(t.underlying_tid, base_off, eb, eb_has_f64);
        return;
      case sem_type_kind::view_t:
      case sem_type_kind::unique_t:
      case sem_type_kind::runtime_iface_t:
        add_range(base_off, 16u, sysv_eb_class::integer, false);
        return;
      case sem_type_kind::class_t:
      case sem_type_kind::tuple_t:
        for (const auto &f : t.fields) {
          classify_sysv_rec(f.type_id, base_off + f.offset, eb, eb_has_f64);
        }
        return;
      case sem_type_kind::union_t:
        for (const auto &f : t.fields) {
          classify_sysv_rec(f.type_id, base_off, eb, eb_has_f64);
        }
        return;
      case sem_type_kind::variant_t:
        add_range(base_off, t.size, sysv_eb_class::integer, false);
        return;
      case sem_type_kind::array_t: {
        uint32_t esz = sema_.types[t.elem_type_id].size;
        for (uint64_t k = 0; k < t.array_len && base_off + k * esz < 16u; ++k) {
          classify_sysv_rec(t.elem_type_id, static_cast<uint32_t>(base_off + k * esz), eb, eb_has_f64);
        }
        return;
      }
    }
  }

  abi_slot_desc classify_c_aggregate(uint32_t tid, bool is_return) {
    abi_slot_desc d;
    d.orig_tid = tid;
    const auto &t = sema_.types[tid];
    bool is_agg = (t.kind == sem_type_kind::class_t || t.kind == sem_type_kind::tuple_t ||
                   t.kind == sem_type_kind::union_t || t.kind == sem_type_kind::variant_t ||
                   t.kind == sem_type_kind::array_t || t.kind == sem_type_kind::view_t ||
                   t.kind == sem_type_kind::unique_t || t.kind == sem_type_kind::runtime_iface_t);
    if (!is_agg) {
      d.mode = abi_slot_desc::mode_t::direct;
      d.ty0 = llvm_types_[tid];
      return d;
    }
    if (t.size == 0) {
      d.mode = is_return ? abi_slot_desc::mode_t::direct : abi_slot_desc::mode_t::ignore;
      d.ty0 = is_return ? LLVMVoidTypeInContext(ctx_) : nullptr;
      return d;
    }
    if (t.size > 16u) {
      d.mode = is_return ? abi_slot_desc::mode_t::indirect_sret : abi_slot_desc::mode_t::indirect_byval;
      d.ty0 = ptr_type();
      return d;
    }
    sysv_eb_class eb[2] = {sysv_eb_class::no_class, sysv_eb_class::no_class};
    bool eb_f64[2] = {false, false};
    classify_sysv_rec(tid, 0, eb, eb_f64);
    if (eb[0] == sysv_eb_class::memory || eb[1] == sysv_eb_class::memory) {
      d.mode = is_return ? abi_slot_desc::mode_t::indirect_sret : abi_slot_desc::mode_t::indirect_byval;
      d.ty0 = ptr_type();
      return d;
    }
    auto eb_type = [&](int idx, uint32_t bytes) -> LLVMTypeRef {
      if (eb[idx] == sysv_eb_class::sse) {
        if (eb_f64[idx]) return LLVMDoubleTypeInContext(ctx_);
        if (bytes <= 4u) return LLVMFloatTypeInContext(ctx_);
        return LLVMVectorType(LLVMFloatTypeInContext(ctx_), 2);
      }
      return LLVMIntTypeInContext(ctx_, bytes * 8u);
    };
    if (t.size <= 8u) {
      d.mode = abi_slot_desc::mode_t::coerced_single;
      d.ty0 = eb_type(0, t.size);
      return d;
    }
    d.mode = abi_slot_desc::mode_t::coerced_pair;
    d.ty0 = eb_type(0, 8u);
    d.ty1 = eb_type(1, t.size - 8u);
    return d;
  }

  abi_slot_desc compute_std_ret_abi(uint32_t ret_tid) {
    abi_slot_desc d;
    d.orig_tid = ret_tid;
    const auto &rt = sema_.types[ret_tid];
    if (rt.kind == sem_type_kind::variant_t && rt.size >= 1u && rt.size <= 8u &&
        llvm_types_[ret_tid] != LLVMIntTypeInContext(ctx_, rt.size * 8u)) {
      d.mode = abi_slot_desc::mode_t::coerced_single;
      d.ty0 = LLVMIntTypeInContext(ctx_, rt.size * 8u);
    } else if (rt.kind == sem_type_kind::variant_t && rt.size >= 9u && rt.size <= 16u &&
               (rt.align ? rt.align : 1u) <= 8u && !(rt.size == 16u && rt.align == 8u)) {
      d.mode = abi_slot_desc::mode_t::coerced_pair;
      d.ty0 = LLVMInt64TypeInContext(ctx_);
      d.ty1 = LLVMIntTypeInContext(ctx_, (rt.size - 8u) * 8u);
    } else {
      d.mode = abi_slot_desc::mode_t::direct;
      d.ty0 = llvm_types_[ret_tid];
    }
    return d;
  }

  LLVMTypeRef abi_ret_llvm_type(const abi_slot_desc &rabi) {
    if (rabi.mode == abi_slot_desc::mode_t::indirect_sret) return LLVMVoidTypeInContext(ctx_);
    if (rabi.mode == abi_slot_desc::mode_t::coerced_pair) {
      LLVMTypeRef pair_t[2] = {rabi.ty0, rabi.ty1};
      return LLVMStructTypeInContext(ctx_, pair_t, 2, 0);
    }
    return rabi.ty0;
  }

  LLVMValueRef uncoerce_abi_ret(LLVMValueRef raw_ret, uint32_t ret_tid, const abi_slot_desc &rabi) {
    if (rabi.mode != abi_slot_desc::mode_t::coerced_single &&
        rabi.mode != abi_slot_desc::mode_t::coerced_pair) {
      return raw_ret;
    }
    uint32_t sz = sema_.types[ret_tid].size;
    uint32_t al = sema_.types[ret_tid].align ? sema_.types[ret_tid].align : 1u;
    if (al < 8u) al = 8u;
    LLVMValueRef raw = create_entry_alloca_type(
        LLVMArrayType2(LLVMInt8TypeInContext(ctx_), sz < 16u ? 16u : sz), "abi.cr");
    LLVMSetAlignment(raw, al);
    if (rabi.mode == abi_slot_desc::mode_t::coerced_single) {
      LLVMBuildStore(builder_, raw_ret, raw);
    } else {
      LLVMBuildStore(builder_, LLVMBuildExtractValue(builder_, raw_ret, 0, "abi.cr0"), raw);
      LLVMValueRef off8 = LLVMConstInt(LLVMInt64TypeInContext(ctx_), 8, 0);
      LLVMValueRef p1 = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), raw, &off8, 1, "abi.crp1");
      LLVMBuildStore(builder_, LLVMBuildExtractValue(builder_, raw_ret, 1, "abi.cr1"), p1);
    }
    return LLVMBuildLoad2(builder_, llvm_types_[ret_tid], raw, "abi.cr.ld");
  }

  fn_abi_desc compute_fn_abi(const sem_fn &sf) {
    fn_abi_desc desc;
    desc.is_c_abi = (sf.export_abi == "C");
    desc.ret = desc.is_c_abi ? classify_c_aggregate(sf.ret_type_id, true)
                             : compute_std_ret_abi(sf.ret_type_id);

    unsigned cur_arg = (desc.ret.mode == abi_slot_desc::mode_t::indirect_sret) ? 1u : 0u;
    desc.params.reserve(sf.params.size());
    for (const auto &p : sf.params) {
      abi_slot_desc pd;
      pd.orig_tid = p.type_id;
      pd.llvm_arg_idx = cur_arg;
      bool by_ptr = param_passed_by_ptr(p, sema_.types[p.type_id], sf.is_copy, desc.is_c_abi);
      if (by_ptr) {
        pd.mode = abi_slot_desc::mode_t::by_ptr;
        pd.ty0 = ptr_type();
        cur_arg += 1u;
      } else if (desc.is_c_abi) {
        pd = classify_c_aggregate(p.type_id, false);
        pd.llvm_arg_idx = cur_arg;
        if (pd.mode == abi_slot_desc::mode_t::coerced_pair) cur_arg += 2u;
        else if (pd.mode != abi_slot_desc::mode_t::ignore) cur_arg += 1u;
      } else {
        pd.mode = abi_slot_desc::mode_t::direct;
        pd.ty0 = llvm_types_[p.type_id];
        cur_arg += 1u;
      }
      desc.params.push_back(pd);
    }
    return desc;
  }

  void declare_functions() {
    unsigned nounwind_kind = LLVMGetEnumAttributeKindForName("nounwind", 8);
    unsigned memory_kind   = LLVMGetEnumAttributeKindForName("memory", 6);
    unsigned nosync_kind   = LLVMGetEnumAttributeKindForName("nosync", 6);
    unsigned nofree_kind   = LLVMGetEnumAttributeKindForName("nofree", 6);
    unsigned sret_kind     = LLVMGetEnumAttributeKindForName("sret", 4);
    unsigned byval_kind    = LLVMGetEnumAttributeKindForName("byval", 5);
    unsigned align_kind    = LLVMGetEnumAttributeKindForName("align", 5);
    for (const auto &sf : sema_.functions) {
      if (sf.is_extern && !sf.is_used) continue;
      fn_abi_desc abi = compute_fn_abi(sf);
      std::vector<LLVMTypeRef> ptypes;
      if (abi.ret.mode == abi_slot_desc::mode_t::indirect_sret) {
        ptypes.push_back(ptr_type());
      }
      for (const auto &pd : abi.params) {
        if (pd.mode == abi_slot_desc::mode_t::ignore) continue;
        ptypes.push_back(pd.ty0);
        if (pd.mode == abi_slot_desc::mode_t::coerced_pair) ptypes.push_back(pd.ty1);
      }
      LLVMTypeRef ret_ty = nullptr;
      if (abi.ret.mode == abi_slot_desc::mode_t::indirect_sret) {
        ret_ty = LLVMVoidTypeInContext(ctx_);
      } else if (abi.ret.mode == abi_slot_desc::mode_t::coerced_pair) {
        LLVMTypeRef pair_t[2] = {abi.ret.ty0, abi.ret.ty1};
        ret_ty = LLVMStructTypeInContext(ctx_, pair_t, 2, 0);
      } else {
        ret_ty = abi.ret.ty0;
      }
      LLVMTypeRef fty = LLVMFunctionType(ret_ty,
                                         ptypes.empty() ? nullptr : ptypes.data(),
                                         static_cast<unsigned>(ptypes.size()), 0);
      LLVMValueRef fn = LLVMAddFunction(mod_, sf.elf_symbol.c_str(), fty);
      if (abi.ret.mode == abi_slot_desc::mode_t::indirect_sret && sret_kind != 0) {
        LLVMAddAttributeAtIndex(fn, 1, LLVMCreateTypeAttribute(ctx_, sret_kind, llvm_types_[sf.ret_type_id]));
        if (align_kind != 0) {
          uint32_t al = sema_.types[sf.ret_type_id].align ? sema_.types[sf.ret_type_id].align : 1u;
          LLVMAddAttributeAtIndex(fn, 1, LLVMCreateEnumAttribute(ctx_, align_kind, al));
        }
      }
      for (const auto &pd : abi.params) {
        if (pd.mode == abi_slot_desc::mode_t::indirect_byval && byval_kind != 0) {
          unsigned attr_idx = pd.llvm_arg_idx + 1u;
          LLVMAddAttributeAtIndex(fn, attr_idx, LLVMCreateTypeAttribute(ctx_, byval_kind, llvm_types_[pd.orig_tid]));
          if (align_kind != 0) {
            uint32_t al = sema_.types[pd.orig_tid].align ? sema_.types[pd.orig_tid].align : 1u;
            LLVMAddAttributeAtIndex(fn, attr_idx, LLVMCreateEnumAttribute(ctx_, align_kind, al));
          }
        }
      }
      if (nounwind_kind != 0) {
        LLVMAttributeRef attr = LLVMCreateEnumAttribute(ctx_, nounwind_kind, 0);
        LLVMAddAttributeAtIndex(fn, LLVMAttributeFunctionIndex, attr);
      }
      if (sf.is_pure) {
        if (memory_kind != 0 && !fn_pure_has_mut_param(sf)) {
          uint64_t mem_bits = fn_pure_reads_memory(sf) ? 0x555ULL : 0ULL;
          LLVMAddAttributeAtIndex(fn, LLVMAttributeFunctionIndex,
                                  LLVMCreateEnumAttribute(ctx_, memory_kind, mem_bits));
        }
        if (nosync_kind != 0) {
          LLVMAddAttributeAtIndex(fn, LLVMAttributeFunctionIndex,
                                  LLVMCreateEnumAttribute(ctx_, nosync_kind, 0));
        }
        if (nofree_kind != 0) {
          LLVMAddAttributeAtIndex(fn, LLVMAttributeFunctionIndex,
                                  LLVMCreateEnumAttribute(ctx_, nofree_kind, 0));
        }
      }
      fn_vals_[sf.elf_symbol] = fn;
      fn_types_[sf.elf_symbol] = fty;
      fn_by_sym_[sf.elf_symbol] = &sf;
      fn_abis_[sf.elf_symbol] = std::move(abi);
    }
  }

  void emit_witness_tables() {
    LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx_);
    LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx_);
    LLVMTypeRef p_ty   = ptr_type();

    for (const auto &w : sema_.witnesses) {
      const auto &ct = sema_.types[w.class_tid];
      uint32_t al = ct.align ? ct.align : 1u;
      uint32_t pay_off = round_up_u32(16u, al);
      uint32_t flags = ct.drop_has_error ? 1u : 0u;

      LLVMTypeRef f_arr_ty = LLVMArrayType2(i64_ty, w.field_offsets.size());
      LLVMTypeRef m_arr_ty = LLVMArrayType2(p_ty, w.method_symbols.size());
      LLVMTypeRef elems_ty[8] = {i32_ty, i32_ty, i32_ty, i32_ty, p_ty, i64_ty, f_arr_ty, m_arr_ty};
      LLVMTypeRef wty = LLVMStructTypeInContext(ctx_, elems_ty, 8, 0);

      std::vector<LLVMValueRef> f_vals;
      f_vals.reserve(w.field_offsets.size());
      for (uint64_t off : w.field_offsets) {
        f_vals.push_back(LLVMConstInt(i64_ty, off, 0));
      }
      std::vector<LLVMValueRef> m_vals;
      m_vals.reserve(w.method_symbols.size());
      for (const auto &msym : w.method_symbols) {
        m_vals.push_back(fn_vals_.at(msym));
      }

      uint64_t methods_off = 32u + 8u * w.field_offsets.size();
      LLVMValueRef init_elems[8] = {
          LLVMConstInt(i32_ty, ct.size, 0),
          LLVMConstInt(i32_ty, al, 0),
          LLVMConstInt(i32_ty, pay_off, 0),
          LLVMConstInt(i32_ty, flags, 0),
          LLVMConstNull(p_ty),
          LLVMConstInt(i64_ty, methods_off, 0),
          LLVMConstArray2(i64_ty, f_vals.empty() ? nullptr : f_vals.data(), f_vals.size()),
          LLVMConstArray2(p_ty, m_vals.empty() ? nullptr : m_vals.data(), m_vals.size())
      };
      LLVMValueRef init = LLVMConstStructInContext(ctx_, init_elems, 8, 0);

      LLVMValueRef gv = LLVMAddGlobal(mod_, wty, w.global_sym.c_str());
      LLVMSetInitializer(gv, init);
      LLVMSetLinkage(gv, LLVMPrivateLinkage);
      LLVMSetAlignment(gv, 8);
      // Place in .data.rel.ro (RW segment under -z norelro) so R_X86_64_RELATIVE relocs on method_ptrs pass TAELF W^X!
      LLVMSetSection(gv, ".data.rel.ro");

      uint64_t key = (static_cast<uint64_t>(w.class_tid) << 32) | static_cast<uint64_t>(w.iface_idx);
      witness_globals_[key] = gv;
    }
  }

  bool build_exported_taexps(std::vector<emitted_export_block> &out_exps, std::string &out_err) {
    struct block_group {
      std::string abi = "std";
      std::vector<const sem_fn *> fns;
      std::set<uint32_t> user_tids;
      std::set<uint32_t> user_ifaces;
    };
    std::map<std::string, block_group> blocks;

    auto collect_iface_rec = [&](auto &self_type, auto &self_iface, uint32_t iidx, block_group &bg) -> void {
      if (bg.user_ifaces.count(iidx)) return;
      bg.user_ifaces.insert(iidx);
      const auto &ifc = sema_.ifaces[iidx];
      for (const auto &f : ifc.fields) {
        self_type(self_type, self_iface, f.type_id, bg);
      }
      for (const auto &m : ifc.methods) {
        self_type(self_type, self_iface, m.ret_type, bg);
        for (uint32_t pt : m.param_types) {
          self_type(self_type, self_iface, pt, bg);
        }
      }
    };

    auto collect_type_rec = [&](auto &self_type, auto &self_iface, uint32_t tid, block_group &bg) -> void {
      if (tid <= TA_TYPE_BUILTIN_MAX_DEFINED) return;
      const auto &t = sema_.types[tid];
      if (t.kind == sem_type_kind::enum_t || t.kind == sem_type_kind::flags_t) return;
      if (bg.user_tids.count(tid)) return;
      bg.user_tids.insert(tid);
      if (t.kind == sem_type_kind::view_t || t.kind == sem_type_kind::ref_t ||
          t.kind == sem_type_kind::array_t ||
          t.kind == sem_type_kind::unique_t || t.kind == sem_type_kind::shared_t) {
        self_type(self_type, self_iface, t.elem_type_id, bg);
      } else if (t.kind == sem_type_kind::runtime_iface_t) {
        self_iface(self_type, self_iface, t.runtime_iface_idx, bg);
      } else if (t.kind == sem_type_kind::variant_t) {
        for (uint32_t atid : t.variant_alts) {
          self_type(self_type, self_iface, atid, bg);
        }
      } else if (t.kind == sem_type_kind::fn_ptr_t) {
        self_type(self_type, self_iface, t.fn_ptr_ret, bg);
        for (uint32_t ptid : t.fn_ptr_params) {
          self_type(self_type, self_iface, ptid, bg);
        }
      } else if (t.kind == sem_type_kind::class_t || t.kind == sem_type_kind::tuple_t ||
                 t.kind == sem_type_kind::union_t) {
        for (const auto &f : t.fields) {
          self_type(self_type, self_iface, f.type_id, bg);
        }
      }
    };

    for (uint32_t iidx = 0; iidx < sema_.ifaces.size(); ++iidx) {
      const auto &ifc = sema_.ifaces[iidx];
      if (!ifc.export_block.empty() && ifc.export_block != "ta_test") {
        auto &bg = blocks[ifc.export_block];
        collect_iface_rec(collect_type_rec, collect_iface_rec, iidx, bg);
      }
    }

    for (uint32_t tid = 0; tid < sema_.types.size(); ++tid) {
      const auto &t = sema_.types[tid];
      if (!t.export_block.empty() && t.export_block != "ta_test") {
        auto &bg = blocks[t.export_block];
        if (!t.abi_profile.empty() && t.abi_profile != "native") bg.abi = t.abi_profile;
        collect_type_rec(collect_type_rec, collect_iface_rec, tid, bg);
      }
    }

    for (const auto &sf : sema_.functions) {
      if (sf.export_block.empty() || sf.is_test || sf.export_block == "ta_test") continue;
      auto &bg = blocks[sf.export_block];
      if (!sf.export_abi.empty()) bg.abi = sf.export_abi;
      bg.fns.push_back(&sf);
      collect_type_rec(collect_type_rec, collect_iface_rec, sf.ret_type_id, bg);
      for (const auto &p : sf.params) {
        collect_type_rec(collect_type_rec, collect_iface_rec, p.type_id, bg);
      }
    }

    for (const auto &[blk_name, bg] : blocks) {
      // Sort user interfaces canonically by export name -> wire iface_idx = 0..K-1
      std::vector<std::pair<std::string, uint32_t>> named_ifaces;
      for (uint32_t iidx : bg.user_ifaces) {
        const auto &ifc = sema_.ifaces[iidx];
        std::string ename = ifc.export_name.empty() ? ifc.name : ifc.export_name;
        named_ifaces.push_back({ename, iidx});
      }
      std::sort(named_ifaces.begin(), named_ifaces.end(),
                [](const auto &a, const auto &b) { return a.first < b.first; });
      std::unordered_map<uint32_t, uint32_t> local_iface_to_wire;
      for (size_t i = 0; i < named_ifaces.size(); ++i) {
        local_iface_to_wire[named_ifaces[i].second] = static_cast<uint32_t>(i);
      }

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
        const auto &lt = sema_.types[ltid];
        if (lt.kind == sem_type_kind::enum_t || lt.kind == sem_type_kind::flags_t) {
          return lt.underlying_tid;
        }
        return local_to_wire.at(ltid);
      };

      std::vector<std::vector<ta_type_field_spec_t>> field_storage(named_types.size());
      std::vector<std::vector<uint32_t>> alt_storage(named_types.size());
      std::vector<std::vector<ta_fn_param_spec_t>> fnptr_param_storage(named_types.size());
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
        } else if (t.kind == sem_type_kind::ref_t) {
          ts.kind = TA_TYPE_KIND_REF;
          ts.size = 8;
          ts.align = 8;
          ts.elem_type_id = map_tid(t.elem_type_id);
          ts.is_mut = t.is_mut_ref ? 1 : 0;
        } else if (t.kind == sem_type_kind::array_t) {
          ts.kind = TA_TYPE_KIND_ARRAY;
          ts.size = t.size;
          ts.align = t.align ? t.align : 1u;
          ts.elem_type_id = map_tid(t.elem_type_id);
          ts.array_len = t.array_len;
        } else if (t.kind == sem_type_kind::fn_ptr_t) {
          auto &fps = fnptr_param_storage[i];
          fps.reserve(t.fn_ptr_params.size());
          for (size_t pi = 0; pi < t.fn_ptr_params.size(); ++pi) {
            bool pm = (pi < t.fn_ptr_param_mut.size() && t.fn_ptr_param_mut[pi]);
            fps.push_back({map_tid(t.fn_ptr_params[pi]),
                           static_cast<uint8_t>(pm ? TA_PASS_MUT_BORROW : TA_PASS_BORROW)});
          }
          ts.kind = TA_TYPE_KIND_FN_PTR;
          ts.size = 8;
          ts.align = 8;
          ts.fn_ret_tid = map_tid(t.fn_ptr_ret);
          ts.fn_params = fps.empty() ? nullptr : fps.data();
          ts.fn_param_cnt = static_cast<uint32_t>(fps.size());
        } else if (t.kind == sem_type_kind::unique_t) {
          ts.kind = TA_TYPE_KIND_UNIQUE;
          ts.size = 16;
          ts.align = 8;
          ts.elem_type_id = map_tid(t.elem_type_id);
        } else if (t.kind == sem_type_kind::shared_t) {
          ts.kind = TA_TYPE_KIND_SHARED;
          ts.size = 8;
          ts.align = 8;
          ts.elem_type_id = map_tid(t.elem_type_id);
        } else if (t.kind == sem_type_kind::runtime_iface_t) {
          ts.kind = TA_TYPE_KIND_RUNTIME_IFACE;
          ts.size = 16;
          ts.align = 8;
          ts.iface_idx = local_iface_to_wire.at(t.runtime_iface_idx);
          ts.ownership = t.runtime_own;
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
        } else if (t.kind == sem_type_kind::union_t) {
          auto &fs = field_storage[i];
          fs.reserve(t.fields.size());
          for (const auto &f : t.fields) {
            fs.push_back({f.name.c_str(), map_tid(f.type_id), 0});
          }
          ts.kind = TA_TYPE_KIND_UNION;
          ts.size = t.size;
          ts.align = t.align ? t.align : 1u;
          ts.fields = fs.empty() ? nullptr : fs.data();
          ts.field_count = static_cast<uint32_t>(fs.size());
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

      std::vector<std::vector<ta_iface_field_spec_t>> if_field_storage(named_ifaces.size());
      std::vector<std::vector<ta_iface_method_spec_t>> if_method_storage(named_ifaces.size());
      std::vector<std::vector<std::vector<ta_fn_param_spec_t>>> if_mparam_storage(named_ifaces.size());
      std::vector<ta_iface_spec_t> iface_specs(named_ifaces.size());
      for (size_t i = 0; i < named_ifaces.size(); ++i) {
        const auto &ifc = sema_.ifaces[named_ifaces[i].second];
        auto &ifs = if_field_storage[i];
        ifs.reserve(ifc.fields.size());
        for (const auto &f : ifc.fields) {
          ifs.push_back({f.name.c_str(), map_tid(f.type_id), static_cast<uint8_t>(f.is_mut ? 1 : 0)});
        }
        auto &ims = if_method_storage[i];
        auto &imps = if_mparam_storage[i];
        ims.reserve(ifc.methods.size());
        imps.resize(ifc.methods.size());
        for (size_t m = 0; m < ifc.methods.size(); ++m) {
          const auto &meth = ifc.methods[m];
          auto &ps = imps[m];
          ps.reserve(meth.param_types.size());
          for (size_t p = 0; p < meth.param_types.size(); ++p) {
            bool pmut = (p < meth.param_is_mut.size()) && meth.param_is_mut[p];
            bool pcop = (p < meth.param_is_copy.size()) && meth.param_is_copy[p];
            bool pmov = (p < meth.param_is_move.size()) && meth.param_is_move[p];
            uint8_t pm = pcop ? TA_PASS_COPY
                              : (pmut ? TA_PASS_MUT_BORROW
                                      : (pmov ? TA_PASS_MOVE : TA_PASS_BORROW));
            ps.push_back({map_tid(meth.param_types[p]), pm});
          }
          ta_iface_method_spec_t ms{};
          ms.name = meth.name.c_str();
          ms.receiver_mode = meth.receiver_mut ? TA_PASS_MUT_BORROW : TA_PASS_BORROW;
          ms.ret_type_id = map_tid(meth.ret_type);
          ms.params = ps.empty() ? nullptr : ps.data();
          ms.param_count = static_cast<uint32_t>(ps.size());
          ims.push_back(ms);
        }
        ta_iface_spec_t is{};
        is.name = named_ifaces[i].first.c_str();
        is.fields = ifs.empty() ? nullptr : ifs.data();
        is.field_count = static_cast<uint32_t>(ifs.size());
        is.methods = ims.empty() ? nullptr : ims.data();
        is.method_count = static_cast<uint32_t>(ims.size());
        iface_specs[i] = is;
      }

      std::vector<std::vector<ta_fn_param_spec_t>> param_storage(bg.fns.size());
      std::vector<ta_fn_spec_t> fn_specs(bg.fns.size());
      for (size_t i = 0; i < bg.fns.size(); ++i) {
        const sem_fn *sf = bg.fns[i];
        auto &ps = param_storage[i];
        ps.reserve(sf->params.size());
        for (const auto &p : sf->params) {
          uint8_t pm = p.is_copy ? TA_PASS_COPY
                                 : (p.is_mut ? TA_PASS_MUT_BORROW
                                             : (p.is_move ? TA_PASS_MOVE : TA_PASS_BORROW));
          ps.push_back({map_tid(p.type_id), pm});
        }
        ta_fn_spec_t fs{};
        fs.name = sf->export_name.c_str();
        fs.calling_conv = nullptr;
        fs.flags = (sf->is_pure ? TA_FN_FLAG_PURE : 0) |
                   (sf->is_unsafe ? TA_FN_FLAG_UNSAFE_BOUNDARY : 0);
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
      ein.ifaces = iface_specs.empty() ? nullptr : iface_specs.data();
      ein.iface_count = static_cast<uint32_t>(iface_specs.size());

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

  LLVMValueRef create_entry_alloca_type(LLVMTypeRef ty, const std::string &name) {
    LLVMBasicBlockRef cur_bb = LLVMGetInsertBlock(builder_);
    LLVMBasicBlockRef entry = LLVMGetEntryBasicBlock(cur_llvm_fn_);
    LLVMValueRef first = LLVMGetFirstInstruction(entry);
    if (first) LLVMPositionBuilderBefore(builder_, first);
    else LLVMPositionBuilderAtEnd(builder_, entry);
    LLVMValueRef a = LLVMBuildAlloca(builder_, ty, name.c_str());
    LLVMPositionBuilderAtEnd(builder_, cur_bb);
    return a;
  }

  LLVMValueRef create_entry_alloca(uint32_t tid, const std::string &name) {
    LLVMValueRef a = create_entry_alloca_type(llvm_types_[tid], name);
    uint32_t al = sema_.types[tid].align ? sema_.types[tid].align : 1u;
    LLVMSetAlignment(a, al);
    return a;
  }

  local_slot lookup_local(const std::string &name) {
    for (auto it = scopes_.rbegin(); it != scopes_.rend(); ++it) {
      auto fit = it->vars.find(name);
      if (fit != it->vars.end()) return fit->second;
    }
    return {};
  }

  bool block_terminated() {
    LLVMBasicBlockRef bb = LLVMGetInsertBlock(builder_);
    return LLVMGetBasicBlockTerminator(bb) != nullptr;
  }

  static uint32_t round_up_u32(uint32_t v, uint32_t al) {
    return (v + al - 1u) & ~(al - 1u);
  }

  void record_drop_error(LLVMValueRef err_val, LLVMValueRef err_slot) {
    if (!err_slot || !err_val) return;
    LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx_);
    LLVMValueRef cur = LLVMBuildLoad2(builder_, i32_ty, err_slot, "derr.cur");
    LLVMValueRef is_zero = LLVMBuildICmp(builder_, LLVMIntEQ, cur, LLVMConstInt(i32_ty, 0, 0), "derr.z");
    LLVMValueRef next = LLVMBuildSelect(builder_, is_zero, err_val, cur, "derr.keep");
    LLVMBuildStore(builder_, next, err_slot);
  }

  LLVMValueRef get_or_emit_unique_deleter(uint32_t elem_tid) {
    auto it = unique_deleters_.find(elem_tid);
    if (it != unique_deleters_.end()) return it->second;

    const auto &et = sema_.types[elem_tid];
    bool has_err = et.drop_has_error;
    LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx_);
    LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx_);
    LLVMTypeRef ret_ty = has_err ? i32_ty : LLVMVoidTypeInContext(ctx_);
    LLVMTypeRef p_ty = ptr_type();
    LLVMTypeRef fty = LLVMFunctionType(ret_ty, &p_ty, 1, 0);

    std::string dname = "__ta_del_u_" + std::to_string(elem_tid);
    LLVMValueRef dfn = LLVMAddFunction(mod_, dname.c_str(), fty);
    LLVMSetLinkage(dfn, LLVMPrivateLinkage);
    unsigned nounwind_kind = LLVMGetEnumAttributeKindForName("nounwind", 8);
    if (nounwind_kind != 0) {
      LLVMAddAttributeAtIndex(dfn, LLVMAttributeFunctionIndex,
                              LLVMCreateEnumAttribute(ctx_, nounwind_kind, 0));
    }
    unique_deleters_[elem_tid] = dfn;

    // Save current builder/function state
    LLVMBasicBlockRef saved_bb = LLVMGetInsertBlock(builder_);
    LLVMValueRef saved_fn = cur_llvm_fn_;
    const sem_fn *saved_sem_fn = cur_fn_;

    cur_llvm_fn_ = dfn;
    cur_fn_ = nullptr;
    LLVMBasicBlockRef entry = LLVMAppendBasicBlockInContext(ctx_, dfn, "entry");
    LLVMPositionBuilderAtEnd(builder_, entry);

    LLVMValueRef err_slot = nullptr;
    if (has_err) {
      err_slot = LLVMBuildAlloca(builder_, i32_ty, "del.err");
      LLVMBuildStore(builder_, LLVMConstInt(i32_ty, 0, 0), err_slot);
    }

    LLVMValueRef data_ptr = LLVMGetParam(dfn, 0);
    emit_drop_in_place(data_ptr, elem_tid, err_slot);

    // Call allocator free(raw_ptr, total_size, hdr_align); non-zero free error traps immediately
    // Heap block layout for default unique T: [pad | del_fn (at data_ptr - 8) | T (at data_ptr)]
    uint32_t eal = et.align ? et.align : 1u;
    uint32_t hdr_align = (eal > 8u) ? eal : 8u;
    uint32_t hdr_off = round_up_u32(8u, hdr_align);
    uint32_t total_size = round_up_u32(hdr_off + (et.size ? et.size : 1u), hdr_align);
    LLVMValueRef neg_off = LLVMConstInt(i64_ty, static_cast<unsigned long long>(-static_cast<int64_t>(hdr_off)), 1);
    LLVMValueRef raw_ptr = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), data_ptr, &neg_off, 1, "u.raw");
    LLVMValueRef free_args[3] = {
        raw_ptr,
        LLVMConstInt(i64_ty, total_size, 0),
        LLVMConstInt(i64_ty, hdr_align, 0)
    };
    LLVMValueRef ferr = LLVMBuildCall2(builder_, fn_types_.at(sema_.free_fn_sym),
                                       fn_vals_.at(sema_.free_fn_sym), free_args, 3, "ferr");
    LLVMValueRef f_ok = LLVMBuildICmp(builder_, LLVMIntEQ, ferr, LLVMConstInt(i32_ty, 0, 0), "f.ok");
    LLVMBasicBlockRef trap_bb = LLVMAppendBasicBlockInContext(ctx_, dfn, "free.trap");
    LLVMBasicBlockRef done_bb = LLVMAppendBasicBlockInContext(ctx_, dfn, "free.done");
    LLVMBuildCondBr(builder_, f_ok, done_bb, trap_bb);

    LLVMPositionBuilderAtEnd(builder_, trap_bb);
    LLVMTypeRef trap_ty = LLVMFunctionType(LLVMVoidTypeInContext(ctx_), nullptr, 0, 0);
    LLVMBuildCall2(builder_, trap_ty, get_trap_fn(), nullptr, 0, "");
    LLVMBuildUnreachable(builder_);

    LLVMPositionBuilderAtEnd(builder_, done_bb);
    if (has_err) {
      LLVMValueRef rv = LLVMBuildLoad2(builder_, i32_ty, err_slot, "del.rv");
      LLVMBuildRet(builder_, rv);
    } else {
      LLVMBuildRetVoid(builder_);
    }

    cur_llvm_fn_ = saved_fn;
    cur_fn_ = saved_sem_fn;
    if (saved_bb) LLVMPositionBuilderAtEnd(builder_, saved_bb);
    return dfn;
  }

  LLVMValueRef get_or_emit_shared_deleter(uint32_t elem_tid) {
    auto it = shared_deleters_.find(elem_tid);
    if (it != shared_deleters_.end()) return it->second;

    const auto &et = sema_.types[elem_tid];
    uint32_t eal = et.align ? et.align : 1u;
    uint32_t blk_align = (eal > 8u) ? eal : 8u;
    uint32_t pay_off = round_up_u32(16u, eal);
    uint32_t blk_size = round_up_u32(pay_off + et.size, blk_align);

    LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx_);
    LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx_);
    LLVMTypeRef p_ty = ptr_type();
    LLVMTypeRef fty = LLVMFunctionType(LLVMVoidTypeInContext(ctx_), &p_ty, 1, 0);

    std::string dname = "__ta_del_s_" + std::to_string(elem_tid);
    LLVMValueRef dfn = LLVMAddFunction(mod_, dname.c_str(), fty);
    LLVMSetLinkage(dfn, LLVMPrivateLinkage);
    unsigned nounwind_kind = LLVMGetEnumAttributeKindForName("nounwind", 8);
    if (nounwind_kind != 0) {
      LLVMAddAttributeAtIndex(dfn, LLVMAttributeFunctionIndex,
                              LLVMCreateEnumAttribute(ctx_, nounwind_kind, 0));
    }
    shared_deleters_[elem_tid] = dfn;

    LLVMBasicBlockRef saved_bb = LLVMGetInsertBlock(builder_);
    LLVMValueRef saved_fn = cur_llvm_fn_;
    const sem_fn *saved_sem_fn = cur_fn_;

    cur_llvm_fn_ = dfn;
    cur_fn_ = nullptr;
    LLVMBasicBlockRef entry = LLVMAppendBasicBlockInContext(ctx_, dfn, "entry");
    LLVMPositionBuilderAtEnd(builder_, entry);

    LLVMValueRef blk_ptr = LLVMGetParam(dfn, 0);
    LLVMValueRef off_v = LLVMConstInt(i64_ty, pay_off, 0);
    LLVMValueRef pay_ptr = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), blk_ptr, &off_v, 1, "s.pay");
    emit_drop_in_place(pay_ptr, elem_tid, nullptr);

    LLVMValueRef free_args[3] = {
        blk_ptr,
        LLVMConstInt(i64_ty, blk_size, 0),
        LLVMConstInt(i64_ty, blk_align, 0)
    };
    LLVMValueRef ferr = LLVMBuildCall2(builder_, fn_types_.at(sema_.free_fn_sym),
                                       fn_vals_.at(sema_.free_fn_sym), free_args, 3, "ferr");
    LLVMValueRef f_ok = LLVMBuildICmp(builder_, LLVMIntEQ, ferr, LLVMConstInt(i32_ty, 0, 0), "f.ok");
    LLVMBasicBlockRef trap_bb = LLVMAppendBasicBlockInContext(ctx_, dfn, "free.trap");
    LLVMBasicBlockRef done_bb = LLVMAppendBasicBlockInContext(ctx_, dfn, "free.done");
    LLVMBuildCondBr(builder_, f_ok, done_bb, trap_bb);

    LLVMPositionBuilderAtEnd(builder_, trap_bb);
    LLVMTypeRef trap_ty = LLVMFunctionType(LLVMVoidTypeInContext(ctx_), nullptr, 0, 0);
    LLVMBuildCall2(builder_, trap_ty, get_trap_fn(), nullptr, 0, "");
    LLVMBuildUnreachable(builder_);

    LLVMPositionBuilderAtEnd(builder_, done_bb);
    LLVMBuildRetVoid(builder_);

    cur_llvm_fn_ = saved_fn;
    cur_fn_ = saved_sem_fn;
    if (saved_bb) LLVMPositionBuilderAtEnd(builder_, saved_bb);
    return dfn;
  }

  LLVMValueRef get_or_emit_unique_with_deleter(uint32_t alloc_tid,
                                               const std::string &free_sym,
                                               uint32_t elem_tid) {
    uint64_t key = (static_cast<uint64_t>(alloc_tid) << 32) | static_cast<uint64_t>(elem_tid);
    auto it = unique_with_deleters_.find(key);
    if (it != unique_with_deleters_.end()) return it->second;

    const auto &et = sema_.types[elem_tid];
    bool has_err = et.drop_has_error;
    uint32_t eal = et.align ? et.align : 1u;
    uint32_t hdr_align = (eal > 8u) ? eal : 8u;
    // Heap block layout for with-alloc unique T: [alloc_ctx (at raw+0) | ... | del_fn (at data-8) | T (at raw+hdr_off)]
    uint32_t hdr_off = round_up_u32(16u, hdr_align);
    uint32_t total_size = round_up_u32(hdr_off + (et.size ? et.size : 1u), hdr_align);

    LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx_);
    LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx_);
    LLVMTypeRef ret_ty = has_err ? i32_ty : LLVMVoidTypeInContext(ctx_);
    LLVMTypeRef p_ty = ptr_type();
    LLVMTypeRef fty = LLVMFunctionType(ret_ty, &p_ty, 1, 0);

    std::string dname = "__ta_del_uw_" + std::to_string(alloc_tid) + "_" + std::to_string(elem_tid);
    LLVMValueRef dfn = LLVMAddFunction(mod_, dname.c_str(), fty);
    LLVMSetLinkage(dfn, LLVMPrivateLinkage);
    unsigned nounwind_kind = LLVMGetEnumAttributeKindForName("nounwind", 8);
    if (nounwind_kind != 0) {
      LLVMAddAttributeAtIndex(dfn, LLVMAttributeFunctionIndex,
                              LLVMCreateEnumAttribute(ctx_, nounwind_kind, 0));
    }
    unique_with_deleters_[key] = dfn;

    LLVMBasicBlockRef saved_bb = LLVMGetInsertBlock(builder_);
    LLVMValueRef saved_fn = cur_llvm_fn_;
    const sem_fn *saved_sem_fn = cur_fn_;

    cur_llvm_fn_ = dfn;
    cur_fn_ = nullptr;
    LLVMBasicBlockRef entry = LLVMAppendBasicBlockInContext(ctx_, dfn, "entry");
    LLVMPositionBuilderAtEnd(builder_, entry);

    LLVMValueRef err_slot = nullptr;
    if (has_err) {
      err_slot = LLVMBuildAlloca(builder_, i32_ty, "del.err");
      LLVMBuildStore(builder_, LLVMConstInt(i32_ty, 0, 0), err_slot);
    }

    LLVMValueRef data_ptr = LLVMGetParam(dfn, 0);
    emit_drop_in_place(data_ptr, elem_tid, err_slot);

    LLVMValueRef neg_off = LLVMConstInt(i64_ty, static_cast<unsigned long long>(-static_cast<int64_t>(hdr_off)), 1);
    LLVMValueRef raw_ptr = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), data_ptr, &neg_off, 1, "uw.raw");
    LLVMValueRef arena_this = LLVMBuildLoad2(builder_, p_ty, raw_ptr, "uw.ctx");

    LLVMValueRef free_args[4] = {
        arena_this,
        raw_ptr,
        LLVMConstInt(i64_ty, total_size, 0),
        LLVMConstInt(i64_ty, hdr_align, 0)
    };
    LLVMValueRef ferr = LLVMBuildCall2(builder_, fn_types_.at(free_sym),
                                       fn_vals_.at(free_sym), free_args, 4, "ferr");
    LLVMValueRef f_ok = LLVMBuildICmp(builder_, LLVMIntEQ, ferr, LLVMConstInt(i32_ty, 0, 0), "f.ok");
    LLVMBasicBlockRef trap_bb = LLVMAppendBasicBlockInContext(ctx_, dfn, "free.trap");
    LLVMBasicBlockRef done_bb = LLVMAppendBasicBlockInContext(ctx_, dfn, "free.done");
    LLVMBuildCondBr(builder_, f_ok, done_bb, trap_bb);

    LLVMPositionBuilderAtEnd(builder_, trap_bb);
    LLVMTypeRef trap_ty = LLVMFunctionType(LLVMVoidTypeInContext(ctx_), nullptr, 0, 0);
    LLVMBuildCall2(builder_, trap_ty, get_trap_fn(), nullptr, 0, "");
    LLVMBuildUnreachable(builder_);

    LLVMPositionBuilderAtEnd(builder_, done_bb);
    if (has_err) {
      LLVMValueRef rv = LLVMBuildLoad2(builder_, i32_ty, err_slot, "del.rv");
      LLVMBuildRet(builder_, rv);
    } else {
      LLVMBuildRetVoid(builder_);
    }

    cur_llvm_fn_ = saved_fn;
    cur_fn_ = saved_sem_fn;
    if (saved_bb) LLVMPositionBuilderAtEnd(builder_, saved_bb);
    return dfn;
  }

  LLVMValueRef get_or_emit_shared_with_deleter(uint32_t alloc_tid,
                                               const std::string &free_sym,
                                               uint32_t elem_tid) {
    uint64_t key = (static_cast<uint64_t>(alloc_tid) << 32) | static_cast<uint64_t>(elem_tid);
    auto it = shared_with_deleters_.find(key);
    if (it != shared_with_deleters_.end()) return it->second;

    const auto &et = sema_.types[elem_tid];
    uint32_t eal = et.align ? et.align : 1u;
    uint32_t blk_align = (eal > 8u) ? eal : 8u;
    uint32_t pay_off = round_up_u32(16u, eal);
    uint32_t base_blk_sz = round_up_u32(pay_off + et.size, blk_align);
    uint32_t ctx_off = round_up_u32(base_blk_sz, 8u);
    uint32_t total_size = round_up_u32(ctx_off + 8u, blk_align);

    LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx_);
    LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx_);
    LLVMTypeRef p_ty = ptr_type();
    LLVMTypeRef fty = LLVMFunctionType(LLVMVoidTypeInContext(ctx_), &p_ty, 1, 0);

    std::string dname = "__ta_del_sw_" + std::to_string(alloc_tid) + "_" + std::to_string(elem_tid);
    LLVMValueRef dfn = LLVMAddFunction(mod_, dname.c_str(), fty);
    LLVMSetLinkage(dfn, LLVMPrivateLinkage);
    unsigned nounwind_kind = LLVMGetEnumAttributeKindForName("nounwind", 8);
    if (nounwind_kind != 0) {
      LLVMAddAttributeAtIndex(dfn, LLVMAttributeFunctionIndex,
                              LLVMCreateEnumAttribute(ctx_, nounwind_kind, 0));
    }
    shared_with_deleters_[key] = dfn;

    LLVMBasicBlockRef saved_bb = LLVMGetInsertBlock(builder_);
    LLVMValueRef saved_fn = cur_llvm_fn_;
    const sem_fn *saved_sem_fn = cur_fn_;

    cur_llvm_fn_ = dfn;
    cur_fn_ = nullptr;
    LLVMBasicBlockRef entry = LLVMAppendBasicBlockInContext(ctx_, dfn, "entry");
    LLVMPositionBuilderAtEnd(builder_, entry);

    LLVMValueRef blk_ptr = LLVMGetParam(dfn, 0);
    LLVMValueRef off_v = LLVMConstInt(i64_ty, pay_off, 0);
    LLVMValueRef pay_ptr = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), blk_ptr, &off_v, 1, "sw.pay");
    emit_drop_in_place(pay_ptr, elem_tid, nullptr);

    LLVMValueRef off_ctx = LLVMConstInt(i64_ty, ctx_off, 0);
    LLVMValueRef ctx_slot = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), blk_ptr, &off_ctx, 1, "sw.cslot");
    LLVMValueRef arena_this = LLVMBuildLoad2(builder_, p_ty, ctx_slot, "sw.ctx");

    LLVMValueRef free_args[4] = {
        arena_this,
        blk_ptr,
        LLVMConstInt(i64_ty, total_size, 0),
        LLVMConstInt(i64_ty, blk_align, 0)
    };
    LLVMValueRef ferr = LLVMBuildCall2(builder_, fn_types_.at(free_sym),
                                       fn_vals_.at(free_sym), free_args, 4, "ferr");
    LLVMValueRef f_ok = LLVMBuildICmp(builder_, LLVMIntEQ, ferr, LLVMConstInt(i32_ty, 0, 0), "f.ok");
    LLVMBasicBlockRef trap_bb = LLVMAppendBasicBlockInContext(ctx_, dfn, "free.trap");
    LLVMBasicBlockRef done_bb = LLVMAppendBasicBlockInContext(ctx_, dfn, "free.done");
    LLVMBuildCondBr(builder_, f_ok, done_bb, trap_bb);

    LLVMPositionBuilderAtEnd(builder_, trap_bb);
    LLVMTypeRef trap_ty = LLVMFunctionType(LLVMVoidTypeInContext(ctx_), nullptr, 0, 0);
    LLVMBuildCall2(builder_, trap_ty, get_trap_fn(), nullptr, 0, "");
    LLVMBuildUnreachable(builder_);

    LLVMPositionBuilderAtEnd(builder_, done_bb);
    LLVMBuildRetVoid(builder_);

    cur_llvm_fn_ = saved_fn;
    cur_fn_ = saved_sem_fn;
    if (saved_bb) LLVMPositionBuilderAtEnd(builder_, saved_bb);
    return dfn;
  }

  void emit_drop_in_place(LLVMValueRef ptr, uint32_t tid, LLVMValueRef err_slot) {
    const auto &t = sema_.types[tid];
    if (!t.needs_drop) return;

    switch (t.kind) {
      case sem_type_kind::class_t: {
        if (!t.dtor_symbol.empty()) {
          LLVMValueRef dcallee = fn_vals_.at(t.dtor_symbol);
          LLVMTypeRef dfty = fn_types_.at(t.dtor_symbol);
          if (t.dtor_returns_error) {
            LLVMValueRef derr = LLVMBuildCall2(builder_, dfty, dcallee, &ptr, 1, "dtor.err");
            record_drop_error(derr, err_slot);
          } else {
            LLVMBuildCall2(builder_, dfty, dcallee, &ptr, 1, "");
          }
        }
        for (size_t i = t.fields.size(); i > t.base_field_count; --i) {
          size_t fi = i - 1;
          if (!sema_.types[t.fields[fi].type_id].needs_drop) continue;
          LLVMValueRef fptr = LLVMBuildStructGEP2(builder_, llvm_types_[tid], ptr,
                                                  static_cast<unsigned>(fi), "drop.fld");
          emit_drop_in_place(fptr, t.fields[fi].type_id, err_slot);
        }
        if (t.base_class_tid != UINT32_MAX && sema_.types[t.base_class_tid].needs_drop) {
          emit_drop_in_place(ptr, t.base_class_tid, err_slot);
        }
        break;
      }

      case sem_type_kind::tuple_t: {
        for (size_t i = t.fields.size(); i > 0; --i) {
          size_t fi = i - 1;
          if (!sema_.types[t.fields[fi].type_id].needs_drop) continue;
          LLVMValueRef fptr = LLVMBuildStructGEP2(builder_, llvm_types_[tid], ptr,
                                                  static_cast<unsigned>(fi), "drop.tup");
          emit_drop_in_place(fptr, t.fields[fi].type_id, err_slot);
        }
        break;
      }

      case sem_type_kind::array_t: {
        if (t.array_len == 0 || !sema_.types[t.elem_type_id].needs_drop) break;
        LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx_);
        LLVMValueRef idx_slot = create_entry_alloca_type(i64_ty, "drop.arr.i");
        LLVMBuildStore(builder_, LLVMConstInt(i64_ty, t.array_len, 0), idx_slot);
        LLVMBasicBlockRef cond_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "da.cond");
        LLVMBasicBlockRef body_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "da.body");
        LLVMBasicBlockRef end_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "da.end");
        LLVMBuildBr(builder_, cond_bb);
        LLVMPositionBuilderAtEnd(builder_, cond_bb);
        LLVMValueRef cur = LLVMBuildLoad2(builder_, i64_ty, idx_slot, "da.i");
        LLVMValueRef nz = LLVMBuildICmp(builder_, LLVMIntNE, cur, LLVMConstInt(i64_ty, 0, 0), "da.nz");
        LLVMBuildCondBr(builder_, nz, body_bb, end_bb);
        LLVMPositionBuilderAtEnd(builder_, body_bb);
        LLVMValueRef dec = LLVMBuildSub(builder_, cur, LLVMConstInt(i64_ty, 1, 0), "da.dec");
        LLVMBuildStore(builder_, dec, idx_slot);
        LLVMValueRef eptr = LLVMBuildGEP2(builder_, llvm_types_[t.elem_type_id], ptr, &dec, 1, "da.ep");
        emit_drop_in_place(eptr, t.elem_type_id, err_slot);
        LLVMBuildBr(builder_, cond_bb);
        LLVMPositionBuilderAtEnd(builder_, end_bb);
        break;
      }

      case sem_type_kind::variant_t: {
        LLVMValueRef tag = emit_variant_read_tag(ptr, tid);
        LLVMBasicBlockRef end_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "dv.end");
        std::vector<std::pair<uint32_t, LLVMBasicBlockRef>> arms;
        for (uint32_t a = 0; a < t.variant_alts.size(); ++a) {
          if (sema_.types[t.variant_alts[a]].needs_drop) {
            arms.push_back({a, LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "dv.arm")});
          }
        }
        LLVMValueRef sw = LLVMBuildSwitch(builder_, tag, end_bb, static_cast<unsigned>(arms.size()));
        LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx_);
        for (const auto &[a, abb] : arms) {
          LLVMAddCase(sw, LLVMConstInt(i32_ty, a, 0), abb);
        }
        for (const auto &[a, abb] : arms) {
          LLVMPositionBuilderAtEnd(builder_, abb);
          LLVMValueRef pptr = emit_variant_payload_ptr(ptr, tid);
          emit_drop_in_place(pptr, t.variant_alts[a], err_slot);
          LLVMBuildBr(builder_, end_bb);
        }
        LLVMPositionBuilderAtEnd(builder_, end_bb);
        break;
      }

      case sem_type_kind::unique_t: {
        LLVMValueRef uval = LLVMBuildLoad2(builder_, llvm_types_[tid], ptr, "du.val");
        LLVMValueRef dptr = LLVMBuildExtractValue(builder_, uval, 0, "du.ptr");
        LLVMValueRef del  = LLVMBuildExtractValue(builder_, uval, 1, "du.del");
        LLVMValueRef nn = LLVMBuildICmp(builder_, LLVMIntNE, dptr, LLVMConstNull(ptr_type()), "du.nn");
        LLVMBasicBlockRef run_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "du.run");
        LLVMBasicBlockRef done_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "du.done");
        LLVMBuildCondBr(builder_, nn, run_bb, done_bb);

        LLVMPositionBuilderAtEnd(builder_, run_bb);
        LLVMTypeRef p_ty = ptr_type();
        if (t.drop_has_error) {
          LLVMTypeRef dty = LLVMFunctionType(LLVMInt32TypeInContext(ctx_), &p_ty, 1, 0);
          LLVMValueRef derr = LLVMBuildCall2(builder_, dty, del, &dptr, 1, "du.err");
          record_drop_error(derr, err_slot);
        } else {
          LLVMTypeRef dty = LLVMFunctionType(LLVMVoidTypeInContext(ctx_), &p_ty, 1, 0);
          LLVMBuildCall2(builder_, dty, del, &dptr, 1, "");
        }
        LLVMBuildBr(builder_, done_bb);
        LLVMPositionBuilderAtEnd(builder_, done_bb);
        break;
      }

      case sem_type_kind::shared_t: {
        LLVMValueRef blk = LLVMBuildLoad2(builder_, ptr_type(), ptr, "ds.blk");
        LLVMValueRef nn = LLVMBuildICmp(builder_, LLVMIntNE, blk, LLVMConstNull(ptr_type()), "ds.nn");
        LLVMBasicBlockRef dec_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "ds.dec");
        LLVMBasicBlockRef free_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "ds.free");
        LLVMBasicBlockRef done_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "ds.done");
        LLVMBuildCondBr(builder_, nn, dec_bb, done_bb);

        LLVMPositionBuilderAtEnd(builder_, dec_bb);
        LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx_);
        LLVMValueRef prev = LLVMBuildAtomicRMW(builder_, LLVMAtomicRMWBinOpSub, blk,
                                               LLVMConstInt(i64_ty, 1, 0),
                                               LLVMAtomicOrderingAcquireRelease, 0);
        LLVMSetAlignment(prev, 8);
        LLVMValueRef is_last = LLVMBuildICmp(builder_, LLVMIntEQ, prev, LLVMConstInt(i64_ty, 1, 0), "ds.last");
        LLVMBuildCondBr(builder_, is_last, free_bb, done_bb);

        LLVMPositionBuilderAtEnd(builder_, free_bb);
        LLVMValueRef off8 = LLVMConstInt(i64_ty, 8, 0);
        LLVMValueRef del_slot = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), blk, &off8, 1, "ds.dslot");
        LLVMValueRef del = LLVMBuildLoad2(builder_, ptr_type(), del_slot, "ds.del");
        LLVMTypeRef p_ty = ptr_type();
        LLVMTypeRef dty = LLVMFunctionType(LLVMVoidTypeInContext(ctx_), &p_ty, 1, 0);
        LLVMBuildCall2(builder_, dty, del, &blk, 1, "");
        LLVMBuildBr(builder_, done_bb);

        LLVMPositionBuilderAtEnd(builder_, done_bb);
        break;
      }

      case sem_type_kind::runtime_iface_t: {
        if (t.runtime_own == TA_OWN_UNIQUE) {
          // 16-byte layout { data_ptr, wit_ptr }; deleter lives at *(ptr*)(data_ptr - 8)
          LLVMValueRef uval = LLVMBuildLoad2(builder_, llvm_types_[tid], ptr, "dru.val");
          LLVMValueRef dptr = LLVMBuildExtractValue(builder_, uval, 0, "dru.ptr");
          LLVMValueRef wit  = LLVMBuildExtractValue(builder_, uval, 1, "dru.wit");
          LLVMValueRef nn = LLVMBuildICmp(builder_, LLVMIntNE, dptr, LLVMConstNull(ptr_type()), "dru.nn");
          LLVMBasicBlockRef run_bb   = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "dru.run");
          LLVMBasicBlockRef fall_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "dru.fall");
          LLVMBasicBlockRef inf_bb   = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "dru.inf");
          LLVMBasicBlockRef done_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "dru.done");
          LLVMBuildCondBr(builder_, nn, run_bb, done_bb);

          LLVMPositionBuilderAtEnd(builder_, run_bb);
          LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx_);
          LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx_);
          LLVMTypeRef p_ty = ptr_type();
          LLVMValueRef neg8 = LLVMConstInt(i64_ty, static_cast<unsigned long long>(-8LL), 1);
          LLVMValueRef del_slot = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), dptr, &neg8, 1, "dru.dslot");
          LLVMValueRef del = LLVMBuildLoad2(builder_, p_ty, del_slot, "dru.del");
          LLVMValueRef off12 = LLVMConstInt(i64_ty, 12, 0);
          LLVMValueRef fslot = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), wit, &off12, 1, "dru.fslot");
          LLVMValueRef wflags = LLVMBuildLoad2(builder_, i32_ty, fslot, "dru.flags");
          LLVMValueRef has_err = LLVMBuildICmp(builder_, LLVMIntNE,
                                               LLVMBuildAnd(builder_, wflags, LLVMConstInt(i32_ty, 1, 0), "dru.ebit"),
                                               LLVMConstInt(i32_ty, 0, 0), "dru.haserr");
          LLVMBuildCondBr(builder_, has_err, fall_bb, inf_bb);

          LLVMPositionBuilderAtEnd(builder_, fall_bb);
          LLVMTypeRef f_dty = LLVMFunctionType(i32_ty, &p_ty, 1, 0);
          LLVMValueRef rc = LLVMBuildCall2(builder_, f_dty, del, &dptr, 1, "dru.rc");
          if (err_slot) {
            LLVMValueRef cur_e = LLVMBuildLoad2(builder_, i32_ty, err_slot, "dru.ce");
            LLVMValueRef keep_cur = LLVMBuildICmp(builder_, LLVMIntNE, cur_e, LLVMConstInt(i32_ty, 0, 0), "dru.k");
            LLVMValueRef next_e = LLVMBuildSelect(builder_, keep_cur, cur_e, rc, "dru.ne");
            LLVMBuildStore(builder_, next_e, err_slot);
          }
          LLVMBuildBr(builder_, done_bb);

          LLVMPositionBuilderAtEnd(builder_, inf_bb);
          LLVMTypeRef v_dty = LLVMFunctionType(LLVMVoidTypeInContext(ctx_), &p_ty, 1, 0);
          LLVMBuildCall2(builder_, v_dty, del, &dptr, 1, "");
          LLVMBuildBr(builder_, done_bb);

          LLVMPositionBuilderAtEnd(builder_, done_bb);
        } else if (t.runtime_own == TA_OWN_SHARED) {
          LLVMValueRef sval = LLVMBuildLoad2(builder_, llvm_types_[tid], ptr, "drs.val");
          LLVMValueRef blk = LLVMBuildExtractValue(builder_, sval, 0, "drs.blk");
          LLVMValueRef nn = LLVMBuildICmp(builder_, LLVMIntNE, blk, LLVMConstNull(ptr_type()), "drs.nn");
          LLVMBasicBlockRef dec_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "drs.dec");
          LLVMBasicBlockRef free_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "drs.free");
          LLVMBasicBlockRef done_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "drs.done");
          LLVMBuildCondBr(builder_, nn, dec_bb, done_bb);
          LLVMPositionBuilderAtEnd(builder_, dec_bb);
          LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx_);
          LLVMValueRef prev = LLVMBuildAtomicRMW(builder_, LLVMAtomicRMWBinOpSub, blk,
                                                 LLVMConstInt(i64_ty, 1, 0),
                                                 LLVMAtomicOrderingAcquireRelease, 0);
          LLVMSetAlignment(prev, 8);
          LLVMValueRef is_last = LLVMBuildICmp(builder_, LLVMIntEQ, prev, LLVMConstInt(i64_ty, 1, 0), "drs.last");
          LLVMBuildCondBr(builder_, is_last, free_bb, done_bb);
          LLVMPositionBuilderAtEnd(builder_, free_bb);
          LLVMValueRef off8 = LLVMConstInt(i64_ty, 8, 0);
          LLVMValueRef del_slot = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), blk, &off8, 1, "drs.dslot");
          LLVMValueRef del = LLVMBuildLoad2(builder_, ptr_type(), del_slot, "drs.del");
          LLVMTypeRef p_ty = ptr_type();
          LLVMTypeRef dty = LLVMFunctionType(LLVMVoidTypeInContext(ctx_), &p_ty, 1, 0);
          LLVMBuildCall2(builder_, dty, del, &blk, 1, "");
          LLVMBuildBr(builder_, done_bb);
          LLVMPositionBuilderAtEnd(builder_, done_bb);
        }
        break;
      }

      default:
        break;
    }
  }

  void emit_drop_checked(const drop_item &item) {
    if (!sema_.types[item.tid].needs_drop) return;
    if (!item.alive_flag) {
      emit_drop_in_place(item.ptr, item.tid, fn_drop_err_slot_);
      return;
    }
    LLVMValueRef alive = LLVMBuildLoad2(builder_, LLVMInt1TypeInContext(ctx_), item.alive_flag, "is.alive");
    LLVMBasicBlockRef run_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "drop.run");
    LLVMBasicBlockRef skip_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "drop.skip");
    LLVMBuildCondBr(builder_, alive, run_bb, skip_bb);
    LLVMPositionBuilderAtEnd(builder_, run_bb);
    LLVMBuildStore(builder_, LLVMConstInt(LLVMInt1TypeInContext(ctx_), 0, 0), item.alive_flag);
    emit_drop_in_place(item.ptr, item.tid, fn_drop_err_slot_);
    LLVMBuildBr(builder_, skip_bb);
    LLVMPositionBuilderAtEnd(builder_, skip_bb);
  }

  LLVMValueRef compute_return_err_cond(LLVMValueRef ret_val, uint32_t ret_tid) {
    LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx_);
    LLVMValueRef cond = nullptr;
    if (ret_val) {
      const auto &rt = sema_.types[ret_tid];
      if (rt.kind == sem_type_kind::error_t) {
        cond = LLVMBuildICmp(builder_, LLVMIntNE, ret_val, LLVMConstInt(i32_ty, 0, 0), "ret.iserr");
      } else if (rt.kind == sem_type_kind::variant_t) {
        for (size_t i = 0; i < rt.variant_alts.size(); ++i) {
          if (sema_.types[rt.variant_alts[i]].kind == sem_type_kind::error_t) {
            LLVMValueRef tmp = create_entry_alloca(ret_tid, "edef.ret");
            LLVMBuildStore(builder_, ret_val, tmp);
            LLVMValueRef tag = emit_variant_read_tag(tmp, ret_tid);
            cond = LLVMBuildICmp(builder_, LLVMIntEQ, tag,
                                 LLVMConstInt(i32_ty, static_cast<unsigned long long>(i), 0), "ret.iserr");
            break;
          }
        }
      }
    }
    if (fn_drop_err_slot_) {
      LLVMValueRef derr = LLVMBuildLoad2(builder_, i32_ty, fn_drop_err_slot_, "edef.derr");
      LLVMValueRef dnz = LLVMBuildICmp(builder_, LLVMIntNE, derr, LLVMConstInt(i32_ty, 0, 0), "edef.dnz");
      cond = cond ? LLVMBuildOr(builder_, cond, dnz, "edef.anyerr") : dnz;
    }
    return cond;
  }

  void emit_scope_drops(size_t down_to_depth, LLVMValueRef base_err_cond = nullptr, bool is_fn_exit = false) {
    // Shrink scopes_ while unwinding each frame so outer defer/errdefer NEVER sees
    // shadowed variables from inner scopes; restore scopes_ afterwards for sibling CFG branches.
    std::vector<scope_frame> saved(
        scopes_.begin() + static_cast<std::ptrdiff_t>(down_to_depth), scopes_.end());
    for (size_t idx = saved.size(); idx > 0; --idx) {
      scopes_.resize(down_to_depth + idx);
      const auto &cl = saved[idx - 1].cleanups;
      for (size_t i = cl.size(); i > 0; --i) {
        const auto &item = cl[i - 1];
        if (item.kind == cleanup_item::kind_t::drop) {
          emit_drop_checked(item.drop);
        } else if (item.kind == cleanup_item::kind_t::defer) {
          emit_block(item.defer_stmt->body);
        } else {
          // Dynamically combine base_err_cond with live fn_drop_err_slot_ != 0
          // so errors raised by inner dtor() : error during unwinding trigger outer errdefer!
          LLVMValueRef cond = base_err_cond;
          if (is_fn_exit && fn_drop_err_slot_) {
            LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx_);
            LLVMValueRef derr = LLVMBuildLoad2(builder_, i32_ty, fn_drop_err_slot_, "edef.derr");
            LLVMValueRef dnz = LLVMBuildICmp(builder_, LLVMIntNE, derr, LLVMConstInt(i32_ty, 0, 0), "edef.dnz");
            cond = cond ? LLVMBuildOr(builder_, cond, dnz, "edef.dyn") : dnz;
          }
          if (cond != nullptr) {
            LLVMBasicBlockRef run_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "errdef.run");
            LLVMBasicBlockRef skip_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "errdef.skip");
            LLVMBuildCondBr(builder_, cond, run_bb, skip_bb);
            LLVMPositionBuilderAtEnd(builder_, run_bb);
            emit_block(item.defer_stmt->body);
            if (!block_terminated()) LLVMBuildBr(builder_, skip_bb);
            LLVMPositionBuilderAtEnd(builder_, skip_bb);
          }
        }
      }
    }
    scopes_.resize(down_to_depth);
    for (auto &sf : saved) scopes_.push_back(std::move(sf));
  }

  void register_owned_local(const std::string &name, LLVMValueRef slot, uint32_t tid) {
    LLVMValueRef alive = nullptr;
    if (sema_.types[tid].needs_drop) {
      alive = create_entry_alloca_type(LLVMInt1TypeInContext(ctx_), name + ".alive");
      LLVMBuildStore(builder_, LLVMConstInt(LLVMInt1TypeInContext(ctx_), 1, 0), alive);
      cleanup_item ci;
      ci.kind = cleanup_item::kind_t::drop;
      ci.drop = {slot, tid, alive};
      scopes_.back().cleanups.push_back(ci);
    }
    scopes_.back().vars[name] = {slot, tid, alive};
  }

  void emit_abi_ret(LLVMValueRef val, uint32_t ret_tid) {
    const auto &rabi = fn_abis_.at(cur_fn_->elf_symbol).ret;
    if (rabi.mode == abi_slot_desc::mode_t::direct) {
      if (sema_.types[ret_tid].kind == sem_type_kind::unit || sema_.types[ret_tid].size == 0) {
        LLVMBuildRetVoid(builder_);
      } else {
        LLVMBuildRet(builder_, val);
      }
      return;
    }
    if (rabi.mode == abi_slot_desc::mode_t::indirect_sret) {
      LLVMValueRef sret_p = LLVMGetParam(cur_llvm_fn_, 0);
      LLVMBuildStore(builder_, val, sret_p);
      LLVMBuildRetVoid(builder_);
      return;
    }
    uint32_t sz = sema_.types[ret_tid].size;
    uint32_t al = sema_.types[ret_tid].align ? sema_.types[ret_tid].align : 1u;
    if (al < 8u) al = 8u;
    LLVMValueRef tmp = create_entry_alloca_type(
        LLVMArrayType2(LLVMInt8TypeInContext(ctx_), sz < 16u ? 16u : sz), "abi.ret");
    LLVMSetAlignment(tmp, al);
    LLVMBuildStore(builder_, val, tmp);
    if (rabi.mode == abi_slot_desc::mode_t::coerced_single) {
      LLVMValueRef cv = LLVMBuildLoad2(builder_, rabi.ty0, tmp, "abi.ret.v");
      LLVMBuildRet(builder_, cv);
      return;
    }
    // coerced_pair
    LLVMValueRef v0 = LLVMBuildLoad2(builder_, rabi.ty0, tmp, "abi.ret.0");
    LLVMValueRef off8 = LLVMConstInt(LLVMInt64TypeInContext(ctx_), 8, 0);
    LLVMValueRef p1 = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), tmp, &off8, 1, "abi.ret.p1");
    LLVMValueRef v1 = LLVMBuildLoad2(builder_, rabi.ty1, p1, "abi.ret.1");
    LLVMTypeRef pair_t[2] = {rabi.ty0, rabi.ty1};
    LLVMTypeRef psty = LLVMStructTypeInContext(ctx_, pair_t, 2, 0);
    LLVMValueRef agg = LLVMGetUndef(psty);
    agg = LLVMBuildInsertValue(builder_, agg, v0, 0, "abi.ret.i0");
    agg = LLVMBuildInsertValue(builder_, agg, v1, 1, "abi.ret.i1");
    LLVMBuildRet(builder_, agg);
  }

  void emit_ret_merging_drop_err(LLVMValueRef ret_val, uint32_t ret_tid) {
    LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx_);
    if (cur_fn_->is_test) {
      LLVMValueRef derr = LLVMBuildLoad2(builder_, i32_ty, fn_drop_err_slot_, "test.derr");
      LLVMBuildRet(builder_, derr);
      return;
    }
    const auto &rt = sema_.types[ret_tid];
    if (rt.kind == sem_type_kind::unit) {
      LLVMBuildRetVoid(builder_);
      return;
    }
    if (rt.kind == sem_type_kind::error_t) {
      LLVMValueRef derr = LLVMBuildLoad2(builder_, i32_ty, fn_drop_err_slot_, "ret.derr");
      LLVMValueRef ok_ret = LLVMBuildICmp(builder_, LLVMIntEQ, ret_val, LLVMConstInt(i32_ty, 0, 0), "ret.ok");
      LLVMValueRef final_err = LLVMBuildSelect(builder_, ok_ret, derr, ret_val, "ret.final");
      emit_abi_ret(final_err, ret_tid);
      return;
    }
    if (rt.kind == sem_type_kind::variant_t) {
      int err_alt = -1;
      for (size_t i = 0; i < rt.variant_alts.size(); ++i) {
        if (sema_.types[rt.variant_alts[i]].kind == sem_type_kind::error_t) {
          err_alt = static_cast<int>(i);
          break;
        }
      }
      if (err_alt >= 0) {
        LLVMValueRef derr = LLVMBuildLoad2(builder_, i32_ty, fn_drop_err_slot_, "ret.derr");
        LLVMValueRef has_derr = LLVMBuildICmp(builder_, LLVMIntNE, derr, LLVMConstInt(i32_ty, 0, 0), "has.derr");
        LLVMValueRef rslot = create_entry_alloca(ret_tid, "ret.var");
        LLVMBuildStore(builder_, ret_val, rslot);
        LLVMValueRef rtag = emit_variant_read_tag(rslot, ret_tid);
        LLVMValueRef not_err = LLVMBuildICmp(builder_, LLVMIntNE, rtag,
                                             LLVMConstInt(i32_ty, static_cast<unsigned long long>(err_alt), 0),
                                             "ret.noterr");
        LLVMValueRef override_c = LLVMBuildAnd(builder_, has_derr, not_err, "ret.ovr");

        LLVMBasicBlockRef ovr_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "ret.derr.ovr");
        LLVMBasicBlockRef keep_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "ret.derr.keep");
        LLVMBuildCondBr(builder_, override_c, ovr_bb, keep_bb);

        LLVMPositionBuilderAtEnd(builder_, ovr_bb);
        if (rt.needs_drop) {
          emit_drop_in_place(rslot, ret_tid, nullptr);
        }
        LLVMValueRef wrapped = maybe_wrap_variant(derr, rt.variant_alts[static_cast<size_t>(err_alt)], ret_tid);
        emit_abi_ret(wrapped, ret_tid);

        LLVMPositionBuilderAtEnd(builder_, keep_bb);
        emit_abi_ret(ret_val, ret_tid);
        return;
      }
    }
    emit_abi_ret(ret_val, ret_tid);
  }

  LLVMValueRef emit_smart_payload_ptr(const expr *smart_e) {
    uint32_t stid = cur_einfo_->at(smart_e).type_id;
    const auto &st = sema_.types[stid];
    LLVMValueRef sval = emit_expr(smart_e);
    if (!sval) return nullptr;
    if (st.kind == sem_type_kind::unique_t) {
      return LLVMBuildExtractValue(builder_, sval, 0, "u.ptr");
    }
    if (st.kind == sem_type_kind::shared_t) {
      LLVMValueRef off_v = LLVMConstInt(LLVMInt64TypeInContext(ctx_), st.shared_payload_off, 0);
      return LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), sval, &off_v, 1, "s.pay");
    }
    return nullptr;
  }

  LLVMValueRef lookup_witness(uint32_t class_tid, uint32_t iface_idx) {
    uint64_t key = (static_cast<uint64_t>(class_tid) << 32) | static_cast<uint64_t>(iface_idx);
    return witness_globals_.at(key);
  }

  bool emit_runtime_data_and_wit(const expr *rt_e, LLVMValueRef &out_data, LLVMValueRef &out_wit) {
    uint32_t rtid = cur_einfo_->at(rt_e).type_id;
    const auto &rt = sema_.types[rtid];
    LLVMValueRef rv = emit_expr(rt_e);
    if (!rv) return false;
    if (rt.runtime_own == TA_OWN_UNIQUE) {
      out_data = LLVMBuildExtractValue(builder_, rv, 0, "rt.data");
      out_wit  = LLVMBuildExtractValue(builder_, rv, 1, "rt.wit");
      return true;
    }
    if (rt.runtime_own == TA_OWN_SHARED) {
      LLVMValueRef blk = LLVMBuildExtractValue(builder_, rv, 0, "rt.blk");
      out_wit          = LLVMBuildExtractValue(builder_, rv, 1, "rt.wit");
      LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx_);
      LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx_);
      LLVMValueRef off8 = LLVMConstInt(i64_ty, 8, 0);
      LLVMValueRef pslot = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), out_wit, &off8, 1, "rt.poff.p");
      LLVMValueRef poff32 = LLVMBuildLoad2(builder_, i32_ty, pslot, "rt.poff32");
      LLVMValueRef poff64 = LLVMBuildZExt(builder_, poff32, i64_ty, "rt.poff64");
      out_data = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), blk, &poff64, 1, "rt.data");
      return true;
    }
    // TA_OWN_BORROW / TA_OWN_MUT_BORROW
    out_data = LLVMBuildExtractValue(builder_, rv, 0, "rt.data");
    out_wit  = LLVMBuildExtractValue(builder_, rv, 1, "rt.wit");
    return true;
  }

  LLVMValueRef emit_coerce_to_runtime(const expr *src_e, uint32_t actual_tid, uint32_t target_tid) {
    if (actual_tid == target_tid) return emit_expr(src_e);
    const auto &at = sema_.types[actual_tid];
    const auto &et = sema_.types[target_tid];
    uint32_t ti = et.runtime_iface_idx;
    uint8_t town = et.runtime_own;

    auto pack2 = [&](LLVMValueRef a, LLVMValueRef b) -> LLVMValueRef {
      LLVMValueRef v = LLVMGetUndef(unique_struct_type());
      v = LLVMBuildInsertValue(builder_, v, a, 0, "rt.f0");
      v = LLVMBuildInsertValue(builder_, v, b, 1, "rt.f1");
      return v;
    };

    if (town == TA_OWN_BORROW || town == TA_OWN_MUT_BORROW) {
      if (at.kind == sem_type_kind::class_t) {
        uint32_t ltid = 0;
        LLVMValueRef dptr = emit_lvalue_ptr(src_e, ltid);
        if (!dptr) {
          LLVMValueRef oval = emit_expr(src_e);
          if (!oval) return nullptr;
          dptr = create_entry_alloca(actual_tid, "rt.tmp");
          LLVMBuildStore(builder_, oval, dptr);
        }
        return pack2(dptr, lookup_witness(actual_tid, ti));
      }
      if (at.kind == sem_type_kind::ref_t) {
        LLVMValueRef rptr = emit_expr(src_e);
        if (!rptr) return nullptr;
        return pack2(rptr, lookup_witness(at.elem_type_id, ti));
      }
      if (at.kind == sem_type_kind::unique_t) {
        LLVMValueRef uval = emit_expr(src_e);
        if (!uval) return nullptr;
        return pack2(LLVMBuildExtractValue(builder_, uval, 0, "u.p"),
                     lookup_witness(at.elem_type_id, ti));
      }
      if (at.kind == sem_type_kind::shared_t) {
        LLVMValueRef blk = emit_expr(src_e);
        if (!blk) return nullptr;
        LLVMValueRef off_v = LLVMConstInt(LLVMInt64TypeInContext(ctx_), at.shared_payload_off, 0);
        LLVMValueRef dptr = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), blk, &off_v, 1, "s.p");
        return pack2(dptr, lookup_witness(at.elem_type_id, ti));
      }
      if (at.kind == sem_type_kind::runtime_iface_t) {
        LLVMValueRef dptr = nullptr, wptr = nullptr;
        if (!emit_runtime_data_and_wit(src_e, dptr, wptr)) return nullptr;
        return pack2(dptr, wptr);
      }
    }

    if (town == TA_OWN_UNIQUE) {
      if (at.kind == sem_type_kind::unique_t) {
        LLVMValueRef uval = emit_expr(src_e);
        if (!uval) return nullptr;
        return pack2(LLVMBuildExtractValue(builder_, uval, 0, "u.p"),
                     lookup_witness(at.elem_type_id, ti));
      }
      if (at.kind == sem_type_kind::runtime_iface_t && at.runtime_own == TA_OWN_UNIQUE) {
        return emit_expr(src_e); // prefix witness reuse
      }
    }

    if (town == TA_OWN_SHARED) {
      if (at.kind == sem_type_kind::shared_t) {
        LLVMValueRef blk = emit_expr(src_e);
        if (!blk) return nullptr;
        return pack2(blk, lookup_witness(at.elem_type_id, ti));
      }
      if (at.kind == sem_type_kind::runtime_iface_t && at.runtime_own == TA_OWN_SHARED) {
        return emit_expr(src_e); // prefix witness reuse
      }
    }

    return emit_expr(src_e);
  }

  LLVMValueRef maybe_deref_ref(LLVMValueRef v, uint32_t &tid) {
    while (tid < sema_.types.size() && sema_.types[tid].kind == sem_type_kind::ref_t) {
      uint32_t inner = sema_.types[tid].elem_type_id;
      v = emit_load_or_copy(v, inner);
      tid = inner;
    }
    return v;
  }

  LLVMValueRef emit_expr_coerced(const expr *src_e, uint32_t expected_tid) {
    uint32_t actual_tid = cur_einfo_->at(src_e).type_id;
    if (actual_tid == expected_tid) return emit_expr(src_e);
    const auto &at = sema_.types[actual_tid];
    const auto &et = sema_.types[expected_tid];
    if (et.kind == sem_type_kind::ref_t) {
      if (at.kind == sem_type_kind::ref_t) {
        return emit_expr(src_e); // ref mut T -> ref T
      }
      uint32_t ltid = 0;
      LLVMValueRef p = emit_lvalue_ptr(src_e, ltid);
      if (!p) { err_ = "failed to emit lvalue address for ref"; return nullptr; }
      return p;
    }
    if (et.kind == sem_type_kind::runtime_iface_t) {
      return emit_coerce_to_runtime(src_e, actual_tid, expected_tid);
    }
    if (at.kind == sem_type_kind::tuple_t && et.kind == sem_type_kind::tuple_t &&
        at.fields.size() == et.fields.size()) {
      LLVMValueRef src = emit_expr(src_e);
      if (!src) return nullptr;
      LLVMValueRef dst = LLVMGetUndef(llvm_types_[expected_tid]);
      for (size_t i = 0; i < at.fields.size(); ++i) {
        LLVMValueRef fv = LLVMBuildExtractValue(builder_, src, static_cast<unsigned>(i), "tc.e");
        dst = LLVMBuildInsertValue(builder_, dst, fv, static_cast<unsigned>(i), "tc.i");
      }
      return dst;
    }
    if (et.kind == sem_type_kind::variant_t) {
      // Exact match first
      for (uint32_t atid : et.variant_alts) {
        if (atid == actual_tid) {
          LLVMValueRef v = emit_expr(src_e);
          if (!v) return nullptr;
          return maybe_wrap_variant(v, actual_tid, expected_tid);
        }
      }
      // Coercible ref_t alternative (from ref mut T -> ref T, Derived -> ref Base, or lvalue T -> ref [mut] T)
      auto is_same_or_derived = [&](uint32_t sub_tid, uint32_t base_tid) -> bool {
        uint32_t cur = sub_tid;
        while (cur != UINT32_MAX) {
          if (cur == base_tid) return true;
          if (sema_.types[cur].kind != sem_type_kind::class_t) break;
          cur = sema_.types[cur].base_class_tid;
        }
        return false;
      };
      for (uint32_t atid : et.variant_alts) {
        const auto &alt = sema_.types[atid];
        if (alt.kind == sem_type_kind::ref_t) {
          if (at.kind == sem_type_kind::ref_t && is_same_or_derived(at.elem_type_id, alt.elem_type_id)) {
            LLVMValueRef v = emit_expr(src_e);
            if (!v) return nullptr;
            return maybe_wrap_variant(v, atid, expected_tid);
          }
          if (is_same_or_derived(actual_tid, alt.elem_type_id)) {
            uint32_t ltid = 0;
            LLVMValueRef p = emit_lvalue_ptr(src_e, ltid);
            if (!p) { err_ = "failed to emit lvalue address for variant ref"; return nullptr; }
            return maybe_wrap_variant(p, atid, expected_tid);
          }
        }
      }
      // Coercible flags(E) alternative from single enum flag E
      for (uint32_t atid : et.variant_alts) {
        if (sema_.types[atid].kind == sem_type_kind::flags_t &&
            sema_.types[atid].elem_type_id == actual_tid) {
          LLVMValueRef v = emit_expr(src_e);
          if (!v) return nullptr;
          return maybe_wrap_variant(v, atid, expected_tid);
        }
      }
      // Auto-deref ref T matching non-ref T alternative inside variant
      if (at.kind == sem_type_kind::ref_t) {
        for (uint32_t atid : et.variant_alts) {
          if (atid == at.elem_type_id) {
            LLVMValueRef v = emit_expr(src_e);
            if (!v) return nullptr;
            uint32_t dtid = actual_tid;
            v = maybe_deref_ref(v, dtid);
            return maybe_wrap_variant(v, dtid, expected_tid);
          }
        }
      }
      // Coercible runtime_iface_t alternative
      for (uint32_t atid : et.variant_alts) {
        if (sema_.types[atid].kind == sem_type_kind::runtime_iface_t) {
          LLVMValueRef cv = emit_coerce_to_runtime(src_e, actual_tid, atid);
          if (!cv) return nullptr;
          return maybe_wrap_variant(cv, atid, expected_tid);
        }
      }
    }
    LLVMValueRef v = emit_expr(src_e);
    if (!v) return nullptr;
    if (at.kind == sem_type_kind::ref_t) {
      uint32_t dtid = actual_tid;
      v = maybe_deref_ref(v, dtid);
      return maybe_wrap_variant(v, dtid, expected_tid);
    }
    return maybe_wrap_variant(v, actual_tid, expected_tid);
  }

  bool type_has_custom_copy(uint32_t tid, int depth = 0) const {
    if (depth > 32) return false;
    const auto &t = sema_.types[tid];
    if (t.kind == sem_type_kind::class_t) {
      if (!t.copy_symbol.empty()) return true;
      for (const auto &f : t.fields) {
        if (type_has_custom_copy(f.type_id, depth + 1)) return true;
      }
    } else if (t.kind == sem_type_kind::tuple_t) {
      for (const auto &f : t.fields) {
        if (type_has_custom_copy(f.type_id, depth + 1)) return true;
      }
    }
    return false;
  }

  bool type_has_custom_move(uint32_t tid, int depth = 0) const {
    if (depth > 32) return false;
    const auto &t = sema_.types[tid];
    if (t.kind == sem_type_kind::class_t) {
      if (!t.move_symbol.empty()) return true;
      for (const auto &f : t.fields) {
        if (type_has_custom_move(f.type_id, depth + 1)) return true;
      }
    } else if (t.kind == sem_type_kind::tuple_t) {
      for (const auto &f : t.fields) {
        if (type_has_custom_move(f.type_id, depth + 1)) return true;
      }
    }
    return false;
  }

  bool type_has_custom_swap(uint32_t tid, int depth = 0) const {
    if (depth > 32) return false;
    const auto &t = sema_.types[tid];
    if (t.kind == sem_type_kind::class_t) {
      if (!t.swap_symbol.empty()) return true;
      for (const auto &f : t.fields) {
        if (type_has_custom_swap(f.type_id, depth + 1)) return true;
      }
    } else if (t.kind == sem_type_kind::tuple_t) {
      for (const auto &f : t.fields) {
        if (type_has_custom_swap(f.type_id, depth + 1)) return true;
      }
    } else if (t.kind == sem_type_kind::array_t) {
      return t.array_len > 0 && type_has_custom_swap(t.elem_type_id, depth + 1);
    }
    return false;
  }

  LLVMValueRef emit_load_or_copy(LLVMValueRef ptr, uint32_t tid) {
    const auto &t = sema_.types[tid];
    if (t.kind == sem_type_kind::class_t && !t.copy_symbol.empty()) {
      LLVMValueRef tmp = create_entry_alloca(tid, "copy.tmp");
      LLVMValueRef args[2] = {tmp, ptr};
      LLVMBuildCall2(builder_, fn_types_.at(t.copy_symbol), fn_vals_.at(t.copy_symbol), args, 2, "");
      return LLVMBuildLoad2(builder_, llvm_types_[tid], tmp, "copy.ld");
    }
    if ((t.kind == sem_type_kind::class_t || t.kind == sem_type_kind::tuple_t) &&
        type_has_custom_copy(tid)) {
      LLVMValueRef agg = LLVMGetUndef(llvm_types_[tid]);
      for (size_t fi = 0; fi < t.fields.size(); ++fi) {
        LLVMValueRef fptr = LLVMBuildStructGEP2(builder_, llvm_types_[tid], ptr,
                                                static_cast<unsigned>(fi), "cp.f");
        LLVMValueRef fv = emit_load_or_copy(fptr, t.fields[fi].type_id);
        agg = LLVMBuildInsertValue(builder_, agg, fv, static_cast<unsigned>(fi), "cp.ins");
      }
      return agg;
    }
    return LLVMBuildLoad2(builder_, llvm_types_[tid], ptr, "ld");
  }

  LLVMValueRef emit_move_from_ptr(LLVMValueRef ptr, uint32_t tid) {
    const auto &t = sema_.types[tid];
    if (t.kind == sem_type_kind::class_t && !t.move_symbol.empty()) {
      LLVMValueRef tmp = create_entry_alloca(tid, "move.tmp");
      LLVMValueRef margs[2] = {tmp, ptr};
      LLVMBuildCall2(builder_, fn_types_.at(t.move_symbol), fn_vals_.at(t.move_symbol), margs, 2, "");
      return LLVMBuildLoad2(builder_, llvm_types_[tid], tmp, "mv.ld");
    }
    if ((t.kind == sem_type_kind::class_t || t.kind == sem_type_kind::tuple_t) &&
        type_has_custom_move(tid)) {
      LLVMValueRef agg = LLVMGetUndef(llvm_types_[tid]);
      for (size_t fi = 0; fi < t.fields.size(); ++fi) {
        LLVMValueRef fptr = LLVMBuildStructGEP2(builder_, llvm_types_[tid], ptr,
                                                static_cast<unsigned>(fi), "mv.f");
        LLVMValueRef fv = emit_move_from_ptr(fptr, t.fields[fi].type_id);
        agg = LLVMBuildInsertValue(builder_, agg, fv, static_cast<unsigned>(fi), "mv.ins");
      }
      return agg;
    }
    return LLVMBuildLoad2(builder_, llvm_types_[tid], ptr, "mv.ld");
  }

  void emit_swap_in_place(LLVMValueRef ptr_a, LLVMValueRef ptr_b, uint32_t tid) {
    const auto &t = sema_.types[tid];
    if (t.kind == sem_type_kind::class_t && !t.swap_symbol.empty()) {
      LLVMValueRef sargs[2] = {ptr_a, ptr_b};
      LLVMBuildCall2(builder_, fn_types_.at(t.swap_symbol), fn_vals_.at(t.swap_symbol), sargs, 2, "");
      return;
    }
    if ((t.kind == sem_type_kind::class_t && !t.fields.empty()) ||
        (t.kind == sem_type_kind::tuple_t && type_has_custom_swap(tid))) {
      for (size_t fi = 0; fi < t.fields.size(); ++fi) {
        LLVMValueRef fa = LLVMBuildStructGEP2(builder_, llvm_types_[tid], ptr_a,
                                              static_cast<unsigned>(fi), "sw.fa");
        LLVMValueRef fb = LLVMBuildStructGEP2(builder_, llvm_types_[tid], ptr_b,
                                              static_cast<unsigned>(fi), "sw.fb");
        emit_swap_in_place(fa, fb, t.fields[fi].type_id);
      }
      return;
    }
    if (t.kind == sem_type_kind::array_t && type_has_custom_swap(tid)) {
      for (uint64_t i = 0; i < t.array_len; ++i) {
        LLVMValueRef idx = LLVMConstInt(LLVMInt64TypeInContext(ctx_), i, 0);
        LLVMValueRef ea = LLVMBuildGEP2(builder_, llvm_types_[t.elem_type_id], ptr_a, &idx, 1, "sw.ea");
        LLVMValueRef eb = LLVMBuildGEP2(builder_, llvm_types_[t.elem_type_id], ptr_b, &idx, 1, "sw.eb");
        emit_swap_in_place(ea, eb, t.elem_type_id);
      }
      return;
    }
    LLVMValueRef va = LLVMBuildLoad2(builder_, llvm_types_[tid], ptr_a, "sw.a");
    LLVMValueRef vb = LLVMBuildLoad2(builder_, llvm_types_[tid], ptr_b, "sw.b");
    LLVMBuildStore(builder_, vb, ptr_a);
    LLVMBuildStore(builder_, va, ptr_b);
  }

  LLVMValueRef emit_field_default(uint32_t class_tid, size_t fi) {
    const auto &ct = sema_.types[class_tid];
    const auto &f = ct.fields[fi];
    if (f.default_expr) {
      const auto *saved_e = cur_einfo_;
      auto it = sema_.fn_expr_info.find("__field_defaults__" + ct.name);
      cur_einfo_ = (it != sema_.fn_expr_info.end()) ? &it->second : nullptr;
      LLVMValueRef v = emit_expr_coerced(f.default_expr, f.type_id);
      cur_einfo_ = saved_e;
      return v;
    }
    return emit_default_value(f.type_id);
  }

  LLVMValueRef emit_default_value(uint32_t tid) {
    const auto &t = sema_.types[tid];
    if (t.kind == sem_type_kind::unit) return LLVMConstInt(LLVMInt8TypeInContext(ctx_), 0, 0);
    if (t.kind == sem_type_kind::class_t) {
      if (t.has_custom_default_ctor && !t.default_ctor_returns_error) {
        LLVMValueRef slot = create_entry_alloca(tid, "def.cls");
        LLVMBuildCall2(builder_, fn_types_.at(t.default_ctor_symbol),
                       fn_vals_.at(t.default_ctor_symbol), &slot, 1, "");
        return LLVMBuildLoad2(builder_, llvm_types_[tid], slot, "def.ld");
      }
      if (t.fields.empty()) return LLVMConstNull(llvm_types_[tid]);
      LLVMValueRef agg = LLVMGetUndef(llvm_types_[tid]);
      for (size_t fi = 0; fi < t.fields.size(); ++fi) {
        LLVMValueRef fv = emit_field_default(tid, fi);
        if (!fv) return nullptr;
        agg = LLVMBuildInsertValue(builder_, agg, fv, static_cast<unsigned>(fi), "def.ins");
      }
      return agg;
    }
    if (t.kind == sem_type_kind::tuple_t) {
      if (t.fields.empty()) return LLVMConstNull(llvm_types_[tid]);
      LLVMValueRef agg = LLVMGetUndef(llvm_types_[tid]);
      for (size_t fi = 0; fi < t.fields.size(); ++fi) {
        LLVMValueRef fv = emit_default_value(t.fields[fi].type_id);
        if (!fv) return nullptr;
        agg = LLVMBuildInsertValue(builder_, agg, fv, static_cast<unsigned>(fi), "tdef.ins");
      }
      return agg;
    }
    return LLVMConstNull(llvm_types_[tid]);
  }

  void emit_fallible_ctor_rollback(LLVMValueRef err_val) {
    if (!cur_fn_ || !cur_fn_->is_ctor || cur_ctor_field_flags_.empty()) return;
    LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx_);
    LLVMValueRef is_err = LLVMBuildICmp(builder_, LLVMIntNE, err_val, LLVMConstInt(i32_ty, 0, 0), "ctor.iserr");
    LLVMBasicBlockRef rb_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "ctor.rb");
    LLVMBasicBlockRef ok_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "ctor.ok");
    LLVMBuildCondBr(builder_, is_err, rb_bb, ok_bb);

    LLVMPositionBuilderAtEnd(builder_, rb_bb);
    auto tls = lookup_local("this");
    const auto &ct = sema_.types[cur_fn_->ctor_class_tid];
    for (size_t i = ct.fields.size(); i > 0; --i) {
      size_t fi = i - 1;
      if (!sema_.types[ct.fields[fi].type_id].needs_drop) continue;
      LLVMValueRef fptr = LLVMBuildStructGEP2(builder_, llvm_types_[cur_fn_->ctor_class_tid],
                                              tls.ptr, static_cast<unsigned>(fi), "rb.fld");
      emit_drop_checked({fptr, ct.fields[fi].type_id, cur_ctor_field_flags_[fi]});
    }
    LLVMBuildBr(builder_, ok_bb);
    LLVMPositionBuilderAtEnd(builder_, ok_bb);
  }

  LLVMValueRef emit_class_ctor_expr(const expr *e, const expr_info &ei) {
    if (ei.is_ctor_call) {
      LLVMValueRef cls_slot = create_entry_alloca(ei.ctor_class_tid, "ctor.cls");
      std::vector<LLVMValueRef> args;
      std::vector<std::pair<LLVMValueRef, uint32_t>> temp_drops;
      args.push_back(cls_slot);
      const sem_fn *callee_sem = fn_by_sym_.count(ei.resolved_symbol) ? fn_by_sym_.at(ei.resolved_symbol) : nullptr;
      for (size_t k = 0; k < ei.runtime_arg_indices.size(); ++k) {
        uint32_t aidx = ei.runtime_arg_indices[k];
        bool pass_mut = (k < ei.runtime_arg_is_mut.size()) && ei.runtime_arg_is_mut[k];
        if (pass_mut) {
          uint32_t ltid = 0;
          LLVMValueRef aptr = emit_lvalue_ptr(e->elems[aidx].get(), ltid);
          if (!aptr) {
            LLVMValueRef av = emit_expr(e->elems[aidx].get());
            if (!av) return nullptr;
            ltid = cur_einfo_->at(e->elems[aidx].get()).type_id;
            aptr = create_entry_alloca(ltid, "tmp_ctor_arg");
            LLVMBuildStore(builder_, av, aptr);
            if (sema_.types[ltid].needs_drop) temp_drops.push_back({aptr, ltid});
          }
          args.push_back(aptr);
        } else {
          uint32_t exp_pt = (callee_sem && (k + 1) < callee_sem->params.size())
                                ? callee_sem->params[k + 1].type_id
                                : cur_einfo_->at(e->elems[aidx].get()).type_id;
          LLVMValueRef av = emit_expr_coerced(e->elems[aidx].get(), exp_pt);
          if (!av) return nullptr;
          args.push_back(av);
        }
      }
      LLVMValueRef callee = fn_vals_.at(ei.resolved_symbol);
      LLVMTypeRef fty = fn_types_.at(ei.resolved_symbol);
      if (ei.ctor_returns_error) {
        LLVMValueRef cerr = LLVMBuildCall2(builder_, fty, callee, args.data(),
                                           static_cast<unsigned>(args.size()), "ctor.err");
        for (size_t i = temp_drops.size(); i > 0; --i) {
          emit_drop_in_place(temp_drops[i - 1].first, temp_drops[i - 1].second, fn_drop_err_slot_);
        }
        LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx_);
        LLVMValueRef is_ok = LLVMBuildICmp(builder_, LLVMIntEQ, cerr, LLVMConstInt(i32_ty, 0, 0), "ctor.ok");
        LLVMValueRef vslot = create_entry_alloca(ei.type_id, "ctor.vres");
        LLVMBasicBlockRef ok_bb   = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "ct.ok");
        LLVMBasicBlockRef err_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "ct.err");
        LLVMBasicBlockRef done_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "ct.done");
        LLVMBuildCondBr(builder_, is_ok, ok_bb, err_bb);

        LLVMPositionBuilderAtEnd(builder_, ok_bb);
        LLVMValueRef obj = LLVMBuildLoad2(builder_, llvm_types_[ei.ctor_class_tid], cls_slot, "ct.obj");
        LLVMBuildStore(builder_, maybe_wrap_variant(obj, ei.ctor_class_tid, ei.type_id), vslot);
        LLVMBuildBr(builder_, done_bb);

        LLVMPositionBuilderAtEnd(builder_, err_bb);
        const auto &vt = sema_.types[ei.type_id];
        uint32_t err_tid = vt.variant_alts[1];
        LLVMBuildStore(builder_, maybe_wrap_variant(cerr, err_tid, ei.type_id), vslot);
        LLVMBuildBr(builder_, done_bb);

        LLVMPositionBuilderAtEnd(builder_, done_bb);
        return LLVMBuildLoad2(builder_, llvm_types_[ei.type_id], vslot, "ct.vout");
      }
      LLVMBuildCall2(builder_, fty, callee, args.data(), static_cast<unsigned>(args.size()), "");
      for (size_t i = temp_drops.size(); i > 0; --i) {
        emit_drop_in_place(temp_drops[i - 1].first, temp_drops[i - 1].second, fn_drop_err_slot_);
      }
      return LLVMBuildLoad2(builder_, llvm_types_[ei.ctor_class_tid], cls_slot, "ctor.obj");
    }

    if (ei.is_all_fields_ctor) {
      const auto &ct = sema_.types[ei.ctor_class_tid];
      if (ct.fields.empty()) return LLVMConstNull(llvm_types_[ei.ctor_class_tid]);
      LLVMValueRef agg = LLVMGetUndef(llvm_types_[ei.ctor_class_tid]);
      for (size_t fi = 0; fi < ct.fields.size(); ++fi) {
        LLVMValueRef fv = nullptr;
        if (fi < ei.field_arg_indices.size() && ei.field_arg_indices[fi] != UINT32_MAX) {
          fv = emit_expr_coerced(e->elems[ei.field_arg_indices[fi]].get(), ct.fields[fi].type_id);
        } else {
          fv = emit_field_default(ei.ctor_class_tid, fi);
        }
        if (!fv) return nullptr;
        agg = LLVMBuildInsertValue(builder_, agg, fv, static_cast<unsigned>(fi), "af.ins");
      }
      return agg;
    }
    return nullptr;
  }

  bool emit_function_body(const sem_fn &sf) {
    cur_fn_ = &sf;
    cur_llvm_fn_ = fn_vals_.at(sf.elf_symbol);

    // Forwarding operator() thunk for zero-sized named function functors (used in WitnessTable)
    if (sf.is_fn_thunk) {
      LLVMBasicBlockRef entry = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "entry");
      LLVMPositionBuilderAtEnd(builder_, entry);
      std::vector<LLVMValueRef> fargs;
      for (size_t i = 1; i < sf.params.size(); ++i) {
        fargs.push_back(LLVMGetParam(cur_llvm_fn_, static_cast<unsigned>(i)));
      }
      LLVMValueRef target = fn_vals_.at(sf.thunk_target_sym);
      LLVMTypeRef tfty = fn_types_.at(sf.thunk_target_sym);
      bool is_void = (sema_.types[sf.ret_type_id].kind == sem_type_kind::unit);
      LLVMValueRef rv = LLVMBuildCall2(builder_, tfty, target,
                                       fargs.empty() ? nullptr : fargs.data(),
                                       static_cast<unsigned>(fargs.size()),
                                       is_void ? "" : "thunk.ret");
      if (is_void) LLVMBuildRetVoid(builder_);
      else LLVMBuildRet(builder_, rv);
      return true;
    }

    auto eit = sema_.fn_expr_info.find(sf.elf_symbol);
    auto sit = sema_.fn_stmt_info.find(sf.elf_symbol);
    cur_einfo_ = (eit != sema_.fn_expr_info.end()) ? &eit->second : nullptr;
    cur_sinfo_ = (sit != sema_.fn_stmt_info.end()) ? &sit->second : nullptr;

    LLVMBasicBlockRef entry = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "entry");
    LLVMPositionBuilderAtEnd(builder_, entry);

    LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx_);
    fn_drop_err_slot_ = LLVMBuildAlloca(builder_, i32_ty, "__ta_drop_err");
    LLVMBuildStore(builder_, LLVMConstInt(i32_ty, 0, 0), fn_drop_err_slot_);

    scopes_.clear();
    scopes_.emplace_back();
    loop_stack_.clear();
    with_alloc_ptrs_.clear();
    cur_ctor_field_flags_.clear();

    const auto &fabi = fn_abis_.at(sf.elf_symbol);
    for (size_t i = 0; i < sf.params.size(); ++i) {
      const auto &p = sf.params[i];
      const auto &pd = fabi.params[i];
      if (pd.mode == abi_slot_desc::mode_t::ignore) {
        LLVMValueRef slot = create_entry_alloca(p.type_id, p.name);
        LLVMBuildStore(builder_, LLVMConstNull(llvm_types_[p.type_id]), slot);
        register_owned_local(p.name, slot, p.type_id);
        continue;
      }
      LLVMValueRef arg = LLVMGetParam(cur_llvm_fn_, pd.llvm_arg_idx);
      if (p.is_this) {
        scopes_.back().vars["this"] = {arg, p.type_id, nullptr};
      } else if (pd.mode == abi_slot_desc::mode_t::by_ptr) {
        scopes_.back().vars[p.name] = {arg, p.type_id, nullptr};
      } else if (pd.mode == abi_slot_desc::mode_t::indirect_byval) {
        LLVMValueRef slot = create_entry_alloca(p.type_id, p.name);
        LLVMValueRef loaded = LLVMBuildLoad2(builder_, llvm_types_[p.type_id], arg, "byval.ld");
        LLVMBuildStore(builder_, loaded, slot);
        register_owned_local(p.name, slot, p.type_id);
      } else if (pd.mode == abi_slot_desc::mode_t::coerced_single ||
                 pd.mode == abi_slot_desc::mode_t::coerced_pair) {
        uint32_t sz = sema_.types[p.type_id].size;
        uint32_t al = sema_.types[p.type_id].align ? sema_.types[p.type_id].align : 1u;
        if (al < 8u) al = 8u;
        LLVMValueRef raw = create_entry_alloca_type(
            LLVMArrayType2(LLVMInt8TypeInContext(ctx_), sz < 16u ? 16u : sz), p.name + ".raw");
        LLVMSetAlignment(raw, al);
        LLVMBuildStore(builder_, arg, raw);
        if (pd.mode == abi_slot_desc::mode_t::coerced_pair) {
          LLVMValueRef arg1 = LLVMGetParam(cur_llvm_fn_, pd.llvm_arg_idx + 1u);
          LLVMValueRef off8 = LLVMConstInt(LLVMInt64TypeInContext(ctx_), 8, 0);
          LLVMValueRef p1 = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), raw, &off8, 1, "arg.p1");
          LLVMBuildStore(builder_, arg1, p1);
        }
        LLVMValueRef slot = create_entry_alloca(p.type_id, p.name);
        LLVMValueRef val = LLVMBuildLoad2(builder_, llvm_types_[p.type_id], raw, "arg.unp");
        LLVMBuildStore(builder_, val, slot);
        register_owned_local(p.name, slot, p.type_id);
      } else {
        LLVMValueRef slot = create_entry_alloca(p.type_id, p.name);
        LLVMBuildStore(builder_, arg, slot);
        register_owned_local(p.name, slot, p.type_id);
      }
    }

    // For `ctor`: pre-initialize fields that have `default_expr` top-to-bottom before body
    if (sf.is_ctor) {
      const auto &ct = sema_.types[sf.ctor_class_tid];
      if (sema_.types[sf.ret_type_id].kind == sem_type_kind::error_t) {
        LLVMTypeRef i1_ty = LLVMInt1TypeInContext(ctx_);
        for (size_t fi = 0; fi < ct.fields.size(); ++fi) {
          LLVMValueRef fl = create_entry_alloca_type(i1_ty, "finit." + std::to_string(fi));
          LLVMBuildStore(builder_, LLVMConstInt(i1_ty, 0, 0), fl);
          cur_ctor_field_flags_.push_back(fl);
        }
      }
      auto tls = lookup_local("this");
      for (size_t fi = 0; fi < sf.ctor_field_auto_default.size(); ++fi) {
        if (!sf.ctor_field_auto_default[fi]) continue;
        LLVMValueRef fv = emit_field_default(sf.ctor_class_tid, fi);
        if (!fv) return false;
        LLVMValueRef fptr = LLVMBuildStructGEP2(builder_, llvm_types_[sf.ctor_class_tid],
                                                tls.ptr, static_cast<unsigned>(fi), "def.fld");
        LLVMBuildStore(builder_, fv, fptr);
        if (!cur_ctor_field_flags_.empty()) {
          LLVMBuildStore(builder_, LLVMConstInt(LLVMInt1TypeInContext(ctx_), 1, 0), cur_ctor_field_flags_[fi]);
        }
      }
    }

    if (sf.body) {
      for (const auto &s : *sf.body) {
        if (block_terminated()) break;
        if (!emit_stmt(s.get())) return false;
      }
    }

    if (!block_terminated()) {
      emit_scope_drops(0, nullptr, /*is_fn_exit=*/true);
      if (sf.is_test) {
        emit_ret_merging_drop_err(nullptr, sf.ret_type_id);
      } else if (sema_.types[sf.ret_type_id].kind == sem_type_kind::unit) {
        LLVMBuildRetVoid(builder_);
      } else {
        emit_ret_merging_drop_err(LLVMConstNull(llvm_types_[sf.ret_type_id]), sf.ret_type_id);
      }
    }
    return true;
  }

  bool emit_block(const std::vector<stmt_ptr> &stmts) {
    scopes_.emplace_back();
    for (const auto &s : stmts) {
      if (block_terminated()) break;
      if (!emit_stmt(s.get())) { scopes_.pop_back(); return false; }
    }
    if (!block_terminated()) {
      emit_scope_drops(scopes_.size() - 1);
    }
    scopes_.pop_back();
    return true;
  }

  LLVMValueRef emit_outer_var_ptr(const std::string &vname, uint32_t &out_tid) {
    auto ls = lookup_local(vname);
    if (ls.ptr) {
      out_tid = ls.tid;
      return ls.ptr;
    }
    if (cur_fn_ && !cur_fn_->owner_class.empty()) {
      auto tls = lookup_local("this");
      const auto &oct = sema_.types[tls.tid];
      for (uint32_t fi = 0; fi < oct.fields.size(); ++fi) {
        if (oct.fields[fi].name == vname) {
          out_tid = oct.fields[fi].type_id;
          LLVMValueRef fptr = LLVMBuildStructGEP2(builder_, llvm_types_[tls.tid], tls.ptr, fi, "ocap.f");
          if (oct.fields[fi].is_ref_capture) {
            return LLVMBuildLoad2(builder_, ptr_type(), fptr, "ocap.rp");
          }
          return fptr;
        }
      }
    }
    return nullptr;
  }

  LLVMValueRef emit_lambda_value(uint32_t ctid, const std::vector<lambda_cap_init> &caps) {
    if (caps.empty()) return LLVMConstNull(llvm_types_[ctid]);
    LLVMValueRef agg = LLVMGetUndef(llvm_types_[ctid]);
    for (const auto &cap : caps) {
      LLVMValueRef fv = nullptr;
      if (cap.is_ref) {
        uint32_t otid = 0;
        fv = emit_outer_var_ptr(cap.outer_var, otid);
        if (!fv) { err_ = "failed to resolve ref-captured variable '" + cap.outer_var + "'"; return nullptr; }
      } else if (cap.is_move) {
        auto ls = lookup_local(cap.outer_var);
        if (!ls.ptr) { err_ = "failed to resolve moved capture '" + cap.outer_var + "'"; return nullptr; }
        if (ls.alive_flag) {
          LLVMBuildStore(builder_, LLVMConstInt(LLVMInt1TypeInContext(ctx_), 0, 0), ls.alive_flag);
        }
        fv = emit_move_from_ptr(ls.ptr, cap.tid);
      } else if (cap.use_default) {
        fv = emit_default_value(cap.tid);
      } else if (cap.init_expr) {
        fv = emit_expr_coerced(cap.init_expr, cap.tid);
      } else {
        uint32_t otid = 0;
        LLVMValueRef optr = emit_outer_var_ptr(cap.outer_var, otid);
        if (!optr) { err_ = "failed to resolve captured variable '" + cap.outer_var + "'"; return nullptr; }
        fv = emit_load_or_copy(optr, cap.tid);
      }
      if (!fv) return nullptr;
      agg = LLVMBuildInsertValue(builder_, agg, fv, cap.field_idx, "lam.ins");
    }
    return agg;
  }

  LLVMValueRef emit_lvalue_ptr(const expr *e, uint32_t &out_tid) {
    if (e->kind == expr_kind::this_expr) {
      auto ls = lookup_local("this");
      out_tid = ls.tid;
      return ls.ptr;
    }
    if (e->kind == expr_kind::ident) {
      auto ei = cur_einfo_->at(e);
      if (ei.is_module_const) {
        out_tid = ei.type_id;
        return module_const_vals_.at(ei.resolved_symbol);
      }
      if (ei.is_static_var) {
        out_tid = ei.type_id;
        return static_var_vals_.at(ei.resolved_symbol);
      }
      if (ei.is_global_functor) {
        out_tid = ei.type_id;
        return global_functor_vals_.at(ei.resolved_symbol);
      }
      if (ei.resolved_symbol == "__implicit_this_field") {
        auto tls = lookup_local("this");
        LLVMValueRef fptr = LLVMBuildStructGEP2(builder_, llvm_types_[tls.tid], tls.ptr, ei.field_index, "this_fld");
        if (ei.is_ref_capture_field) {
          out_tid = ei.type_id;
          return LLVMBuildLoad2(builder_, ptr_type(), fptr, "rcap.ptr");
        }
        if (sema_.types[ei.type_id].kind == sem_type_kind::ref_t) {
          out_tid = sema_.types[ei.type_id].elem_type_id;
          return LLVMBuildLoad2(builder_, ptr_type(), fptr, "this_ref.p");
        }
        out_tid = ei.type_id;
        return fptr;
      }
      auto ls = lookup_local(e->text);
      if (ls.ptr && sema_.types[ls.tid].kind == sem_type_kind::ref_t) {
        out_tid = sema_.types[ls.tid].elem_type_id;
        return LLVMBuildLoad2(builder_, ptr_type(), ls.ptr, "ref.deref");
      }
      out_tid = ls.tid;
      return ls.ptr;
    }
    if (e->kind == expr_kind::field) {
      auto ei = cur_einfo_->at(e);
      if (ei.is_union_field) {
        uint32_t btid = 0;
        LLVMValueRef uptr = emit_lvalue_ptr(e->lhs.get(), btid);
        if (!uptr) return nullptr;
        out_tid = ei.type_id;
        return uptr;
      }
      if (ei.is_runtime_field) {
        LLVMValueRef dptr = nullptr, wptr = nullptr;
        if (!emit_runtime_data_and_wit(e->lhs.get(), dptr, wptr)) return nullptr;
        LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx_);
        LLVMValueRef off_pos = LLVMConstInt(i64_ty, 32u + 8u * ei.field_index, 0);
        LLVMValueRef off_slot = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), wptr, &off_pos, 1, "rf.off.p");
        LLVMValueRef byte_off = LLVMBuildLoad2(builder_, i64_ty, off_slot, "rf.off");
        out_tid = ei.type_id;
        LLVMValueRef rptr = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), dptr, &byte_off, 1, "rf.ptr");
        if (sema_.types[out_tid].kind == sem_type_kind::ref_t) {
          out_tid = sema_.types[out_tid].elem_type_id;
          return LLVMBuildLoad2(builder_, ptr_type(), rptr, "rf.ref");
        }
        return rptr;
      }
      if (ei.is_smart_deref) {
        LLVMValueRef pptr = emit_smart_payload_ptr(e->lhs.get());
        if (!pptr) return nullptr;
        out_tid = ei.type_id;
        LLVMValueRef fptr = LLVMBuildStructGEP2(builder_, llvm_types_[ei.target_elem_tid], pptr, ei.field_index, "sp.fld");
        if (sema_.types[out_tid].kind == sem_type_kind::ref_t) {
          out_tid = sema_.types[out_tid].elem_type_id;
          return LLVMBuildLoad2(builder_, ptr_type(), fptr, "sp.ref");
        }
        return fptr;
      }
      uint32_t base_tid = 0;
      LLVMValueRef base_ptr = emit_lvalue_ptr(e->lhs.get(), base_tid);
      if (!base_ptr) return nullptr;
      out_tid = ei.type_id;
      LLVMValueRef fptr = LLVMBuildStructGEP2(builder_, llvm_types_[base_tid], base_ptr, ei.field_index, "fld");
      if (sema_.types[out_tid].kind == sem_type_kind::ref_t) {
        out_tid = sema_.types[out_tid].elem_type_id;
        return LLVMBuildLoad2(builder_, ptr_type(), fptr, "fld.ref");
      }
      return fptr;
    }
    if (e->kind == expr_kind::index) {
      const auto &ei = cur_einfo_->at(e);
      if (ei.is_op_overload) {
        if (sema_.types[ei.type_id].kind == sem_type_kind::ref_t) {
          LLVMValueRef p = emit_expr(e);
          if (!p) return nullptr;
          out_tid = sema_.types[ei.type_id].elem_type_id;
          return p;
        }
        return nullptr;
      }
      if (ei.is_tuple_const_index) {
        uint32_t btid = 0;
        LLVMValueRef base_ptr = emit_lvalue_ptr(e->lhs.get(), btid);
        if (!base_ptr) return nullptr;
        out_tid = ei.type_id;
        LLVMValueRef tptr = LLVMBuildStructGEP2(builder_, llvm_types_[btid], base_ptr, ei.field_index, "tup.idx");
        if (sema_.types[out_tid].kind == sem_type_kind::ref_t) {
          out_tid = sema_.types[out_tid].elem_type_id;
          return LLVMBuildLoad2(builder_, ptr_type(), tptr, "tup.ref");
        }
        return tptr;
      }
      uint32_t src_tid = cur_einfo_->at(e->lhs.get()).type_id;
      while (sema_.types[src_tid].kind == sem_type_kind::ref_t) {
        src_tid = sema_.types[src_tid].elem_type_id;
      }
      const auto &st = sema_.types[src_tid];
      LLVMValueRef idx_val = emit_expr(e->rhs.get());
      if (!idx_val) return nullptr;
      uint32_t rtid = cur_einfo_->at(e->rhs.get()).type_id;
      idx_val = maybe_deref_ref(idx_val, rtid);

      LLVMValueRef data_ptr = nullptr;
      LLVMValueRef len_val = nullptr;
      if (st.kind == sem_type_kind::view_t) {
        LLVMValueRef vval = emit_expr(e->lhs.get());
        if (!vval) return nullptr;
        uint32_t l_tid = cur_einfo_->at(e->lhs.get()).type_id;
        vval = maybe_deref_ref(vval, l_tid);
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
      LLVMValueRef eptr = LLVMBuildGEP2(builder_, llvm_types_[ei.type_id], data_ptr, &idx_val, 1, "el_ptr");
      if (sema_.types[out_tid].kind == sem_type_kind::ref_t) {
        out_tid = sema_.types[out_tid].elem_type_id;
        return LLVMBuildLoad2(builder_, ptr_type(), eptr, "el.ref");
      }
      return eptr;
    }
    if (e->kind == expr_kind::call) {
      auto eit = cur_einfo_->find(e);
      if (eit != cur_einfo_->end() && sema_.types[eit->second.type_id].kind == sem_type_kind::ref_t) {
        LLVMValueRef p = emit_expr(e);
        if (!p) return nullptr;
        out_tid = sema_.types[eit->second.type_id].elem_type_id;
        return p;
      }
    }
    return nullptr;
  }

  bool emit_stmt(const stmt *s) {
    switch (s->kind) {
      case stmt_kind::var_decl: {
        const auto &si = cur_sinfo_->at(s);
        if (si.is_ct_only) return true;
        uint32_t tid = si.var_type_id;
        if (si.var_tuple_to_class) {
          uint32_t src_tid = cur_einfo_->at(s->expr1.get()).type_id;
          const auto &ct = sema_.types[tid];
          uint32_t btid = 0;
          LLVMValueRef src_ptr = emit_lvalue_ptr(s->expr1.get(), btid);
          LLVMValueRef src_val = nullptr;
          if (!src_ptr) {
            src_val = emit_expr(s->expr1.get());
            if (!src_val) return false;
          }
          LLVMValueRef agg = LLVMGetUndef(llvm_types_[tid]);
          for (size_t fi = 0; fi < ct.fields.size(); ++fi) {
            LLVMValueRef fv = nullptr;
            uint32_t ti = si.var_tuple_field_map[fi];
            if (ti == UINT32_MAX) {
              fv = emit_field_default(tid, fi);
            } else if (src_ptr) {
              LLVMValueRef fptr = LLVMBuildStructGEP2(builder_, llvm_types_[src_tid], src_ptr, ti, "t2c.p");
              fv = emit_load_or_copy(fptr, ct.fields[fi].type_id);
            } else {
              fv = LLVMBuildExtractValue(builder_, src_val, ti, "t2c.e");
            }
            if (!fv) return false;
            agg = LLVMBuildInsertValue(builder_, agg, fv, static_cast<unsigned>(fi), "t2c.ins");
          }
          LLVMValueRef slot = create_entry_alloca(tid, s->name);
          LLVMBuildStore(builder_, agg, slot);
          register_owned_local(s->name, slot, tid);
          return true;
        }
        LLVMValueRef val = emit_expr_coerced(s->expr1.get(), tid);
        if (!val) return false;
        LLVMValueRef slot = create_entry_alloca(tid, s->name);
        LLVMBuildStore(builder_, val, slot);
        register_owned_local(s->name, slot, tid);
        return true;
      }

      case stmt_kind::tuple_destr: {
        LLVMValueRef tval = emit_expr(s->expr1.get());
        if (!tval) return false;
        const auto &tids = cur_sinfo_->at(s).destr_type_ids;
        for (size_t i = 0; i < s->names.size(); ++i) {
          LLVMValueRef elem = LLVMBuildExtractValue(builder_, tval, static_cast<unsigned>(i), "tup_el");
          if (s->names[i] == "_") {
            if (sema_.types[tids[i]].needs_drop) {
              LLVMValueRef dtmp = create_entry_alloca(tids[i], "destr.disc");
              LLVMBuildStore(builder_, elem, dtmp);
              emit_drop_in_place(dtmp, tids[i], fn_drop_err_slot_);
            }
            continue;
          }
          LLVMValueRef slot = create_entry_alloca(tids[i], s->names[i]);
          LLVMBuildStore(builder_, elem, slot);
          register_owned_local(s->names[i], slot, tids[i]);
        }
        return true;
      }

      case stmt_kind::destructure_assign: {
        // Evaluate RHS completely before writing any LHS slots (so `{a, b} = {b, a}` swaps cleanly!)
        LLVMValueRef tval = emit_expr(s->expr1.get());
        if (!tval) return false;
        const auto &tids = cur_sinfo_->at(s).destr_type_ids;
        for (size_t i = 0; i < s->names.size(); ++i) {
          LLVMValueRef elem = LLVMBuildExtractValue(builder_, tval, static_cast<unsigned>(i), "da_el");
          if (s->names[i] == "_") {
            if (sema_.types[tids[i]].needs_drop) {
              LLVMValueRef dtmp = create_entry_alloca(tids[i], "da.disc");
              LLVMBuildStore(builder_, elem, dtmp);
              emit_drop_in_place(dtmp, tids[i], fn_drop_err_slot_);
            }
            continue;
          }
          auto ls = lookup_local(s->names[i]);
          if (!ls.ptr) { err_ = "unknown local in destructuring assignment: " + s->names[i]; return false; }
          if (sema_.types[ls.tid].kind == sem_type_kind::ref_t) {
            uint32_t etid = sema_.types[ls.tid].elem_type_id;
            LLVMValueRef target_p = LLVMBuildLoad2(builder_, ptr_type(), ls.ptr, "da.refp");
            if (sema_.types[etid].needs_drop) {
              emit_drop_in_place(target_p, etid, fn_drop_err_slot_);
            }
            LLVMBuildStore(builder_, maybe_wrap_variant(elem, tids[i], etid), target_p);
          } else if (ls.alive_flag) {
            emit_drop_checked({ls.ptr, ls.tid, ls.alive_flag});
            LLVMBuildStore(builder_, maybe_wrap_variant(elem, tids[i], ls.tid), ls.ptr);
            LLVMBuildStore(builder_, LLVMConstInt(LLVMInt1TypeInContext(ctx_), 1, 0), ls.alive_flag);
          } else {
            if (sema_.types[ls.tid].needs_drop) {
              emit_drop_in_place(ls.ptr, ls.tid, fn_drop_err_slot_);
            }
            LLVMBuildStore(builder_, maybe_wrap_variant(elem, tids[i], ls.tid), ls.ptr);
          }
        }
        return true;
      }

      case stmt_kind::assign: {
        const stmt_info *asi = nullptr;
        if (cur_sinfo_) {
          auto it = cur_sinfo_->find(s);
          if (it != cur_sinfo_->end()) asi = &it->second;
        }
        if (asi && asi->is_op_assign) {
          uint32_t ltid = 0;
          LLVMValueRef lptr = emit_lvalue_ptr(s->expr1.get(), ltid);
          if (!lptr) { err_ = "failed to emit operator assignment lvalue"; return false; }
          const sem_fn *callee_sem = fn_by_sym_.at(asi->op_assign_sym);
          uint32_t pt = callee_sem->params[1].type_id;
          LLVMValueRef rarg = nullptr;
          std::vector<std::pair<LLVMValueRef, uint32_t>> temp_drops;
          if (asi->op_assign_rhs_by_ptr) {
            uint32_t rltid = 0;
            rarg = emit_lvalue_ptr(s->expr2.get(), rltid);
            if (!rarg || rltid != pt) {
              LLVMValueRef rv = emit_expr_coerced(s->expr2.get(), pt);
              if (!rv) return false;
              rarg = create_entry_alloca(pt, "opas.tmp");
              LLVMBuildStore(builder_, rv, rarg);
              if (sema_.types[pt].needs_drop) temp_drops.push_back({rarg, pt});
            }
          } else {
            rarg = emit_expr_coerced(s->expr2.get(), pt);
            if (!rarg) return false;
          }
          LLVMValueRef cargs[2] = {lptr, rarg};
          LLVMBuildCall2(builder_, fn_types_.at(asi->op_assign_sym), fn_vals_.at(asi->op_assign_sym),
                         cargs, 2, "");
          for (size_t i = temp_drops.size(); i > 0; --i) {
            emit_drop_in_place(temp_drops[i - 1].first, temp_drops[i - 1].second, fn_drop_err_slot_);
          }
          return true;
        }
        if (s->assign_op == token_kind::eq && s->expr1->kind == expr_kind::ident) {
          auto ls = lookup_local(s->expr1->text);
          if (ls.ptr && ls.alive_flag && sema_.types[ls.tid].kind != sem_type_kind::ref_t) {
            LLVMValueRef rval = emit_expr_coerced(s->expr2.get(), ls.tid);
            if (!rval) return false;
            emit_drop_checked({ls.ptr, ls.tid, ls.alive_flag});
            LLVMBuildStore(builder_, rval, ls.ptr);
            LLVMBuildStore(builder_, LLVMConstInt(LLVMInt1TypeInContext(ctx_), 1, 0), ls.alive_flag);
            return true;
          }
        }
        uint32_t ltid = 0;
        LLVMValueRef lptr = emit_lvalue_ptr(s->expr1.get(), ltid);
        if (!lptr) { err_ = "failed to emit lvalue address"; return false; }
        LLVMValueRef rval = emit_expr_coerced(s->expr2.get(), ltid);
        if (!rval) return false;
        bool is_first_init = (asi != nullptr && asi->is_ctor_first_init);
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
          } else if (s->assign_op == token_kind::slash_eq) {
            rval = is_float_type(k) ? LLVMBuildFDiv(builder_, cur_v, rval, "fdiv")
                                    : emit_checked_int_div_rem(cur_v, rval, k, false);
          } else if (s->assign_op == token_kind::percent_eq) {
            rval = emit_checked_int_div_rem(cur_v, rval, k, true);
          } else if (s->assign_op == token_kind::shl_eq) {
            rval = emit_checked_int_shift(cur_v, rval, k, false);
          } else if (s->assign_op == token_kind::shr_eq) {
            rval = emit_checked_int_shift(cur_v, rval, k, true);
          } else if (s->assign_op == token_kind::pipe_eq) {
            rval = LLVMBuildOr(builder_, cur_v, rval, "bor");
          } else if (s->assign_op == token_kind::amp_eq) {
            rval = LLVMBuildAnd(builder_, cur_v, rval, "band");
          } else if (s->assign_op == token_kind::caret_eq) {
            rval = LLVMBuildXor(builder_, cur_v, rval, "bxor");
          }
        } else if (!is_first_init && sema_.types[ltid].needs_drop) {
          emit_drop_in_place(lptr, ltid, fn_drop_err_slot_);
        }
        if (sema_.types[ltid].kind == sem_type_kind::class_t && !sema_.types[ltid].fields.empty()) {
          // Store class fields individually so writing through `ref mut Base` never clobbers
          // Derived fields packed into Base's tail padding!
          auto store_class_fields = [&](auto &self, LLVMValueRef val, LLVMValueRef dst_ptr, uint32_t tid) -> void {
            const auto &ct = sema_.types[tid];
            if (ct.kind == sem_type_kind::class_t && !ct.fields.empty()) {
              for (size_t fi = 0; fi < ct.fields.size(); ++fi) {
                LLVMValueRef fv = LLVMBuildExtractValue(builder_, val, static_cast<unsigned>(fi), "sf.v");
                LLVMValueRef fp = LLVMBuildStructGEP2(builder_, llvm_types_[tid], dst_ptr,
                                                      static_cast<unsigned>(fi), "sf.p");
                self(self, fv, fp, ct.fields[fi].type_id);
              }
            } else {
              LLVMBuildStore(builder_, val, dst_ptr);
            }
          };
          store_class_fields(store_class_fields, rval, lptr, ltid);
        } else {
          LLVMBuildStore(builder_, rval, lptr);
        }
        if (is_first_init && !cur_ctor_field_flags_.empty() &&
            asi->ctor_init_field_idx < cur_ctor_field_flags_.size()) {
          LLVMBuildStore(builder_, LLVMConstInt(LLVMInt1TypeInContext(ctx_), 1, 0),
                         cur_ctor_field_flags_[asi->ctor_init_field_idx]);
        }
        return true;
      }

      case stmt_kind::expr_stmt: {
        bool is_bare_lval = (s->expr1->kind == expr_kind::ident ||
                             s->expr1->kind == expr_kind::field ||
                             s->expr1->kind == expr_kind::index ||
                             s->expr1->kind == expr_kind::this_expr);
        uint32_t etid = cur_einfo_->at(s->expr1.get()).type_id;
        if (is_bare_lval && sema_.types[etid].needs_drop) {
          // Bare droppable lvalue statement (e.g. `u;`): do NOT copy-load and double-free it!
          return true;
        }
        LLVMValueRef v = emit_expr(s->expr1.get());
        if (!err_.empty()) return false;
        if (v && !is_bare_lval && sema_.types[etid].needs_drop) {
          LLVMValueRef tmp = create_entry_alloca(etid, "disc.tmp");
          LLVMBuildStore(builder_, v, tmp);
          emit_drop_in_place(tmp, etid, fn_drop_err_slot_);
        }
        return true;
      }

      case stmt_kind::return_stmt: {
        if (!s->expr1) {
          emit_scope_drops(0, nullptr, /*is_fn_exit=*/true);
          emit_ret_merging_drop_err(nullptr, cur_fn_->ret_type_id);
        } else {
          LLVMValueRef v = emit_expr_coerced(s->expr1.get(), cur_fn_->ret_type_id);
          if (!v) return false;
          LLVMValueRef err_cond = compute_return_err_cond(v, cur_fn_->ret_type_id);
          emit_scope_drops(0, err_cond, /*is_fn_exit=*/true);
          emit_fallible_ctor_rollback(v);
          emit_ret_merging_drop_err(v, cur_fn_->ret_type_id);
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
        {
          uint32_t ctid = cur_einfo_->at(s->expr1.get()).type_id;
          cond = maybe_deref_ref(cond, ctid);
        }
        LLVMBasicBlockRef then_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "if.then");
        LLVMBasicBlockRef else_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "if.else");
        LLVMBasicBlockRef end_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "if.end");
        LLVMBuildCondBr(builder_, cond, then_bb, s->else_body.empty() ? end_bb : else_bb);

        // Save original variant variable slot (including alive_flag!) before entering narrowed scopes
        local_slot orig_ls{};
        if (si_ptr && !si_ptr->narrow_var.empty()) {
          orig_ls = lookup_local(si_ptr->narrow_var);
        }

        LLVMPositionBuilderAtEnd(builder_, then_bb);
        if (si_ptr && !si_ptr->narrow_var.empty() && orig_ls.ptr) {
          scopes_.emplace_back();
          if (sema_.types[si_ptr->narrow_then_tid].kind != sem_type_kind::unit) {
            LLVMValueRef pptr = emit_variant_payload_ptr(orig_ls.ptr, si_ptr->narrow_src_tid);
            scopes_.back().vars[si_ptr->narrow_var] = {pptr, si_ptr->narrow_then_tid, orig_ls.alive_flag};
          }
          for (const auto &bs : s->body) {
            if (block_terminated()) break;
            if (!emit_stmt(bs.get())) { scopes_.pop_back(); return false; }
          }
          if (!block_terminated()) emit_scope_drops(scopes_.size() - 1);
          scopes_.pop_back();
        } else {
          if (!emit_block(s->body)) return false;
        }
        if (!block_terminated()) LLVMBuildBr(builder_, end_bb);

        if (!s->else_body.empty()) {
          LLVMPositionBuilderAtEnd(builder_, else_bb);
          if (si_ptr && si_ptr->has_else_narrow && !si_ptr->narrow_var.empty() && orig_ls.ptr) {
            scopes_.emplace_back();
            if (sema_.types[si_ptr->narrow_else_tid].kind != sem_type_kind::unit) {
              LLVMValueRef pptr = emit_variant_payload_ptr(orig_ls.ptr, si_ptr->narrow_src_tid);
              scopes_.back().vars[si_ptr->narrow_var] = {pptr, si_ptr->narrow_else_tid, orig_ls.alive_flag};
            }
            for (const auto &bs : s->else_body) {
              if (block_terminated()) break;
              if (!emit_stmt(bs.get())) { scopes_.pop_back(); return false; }
            }
            if (!block_terminated()) emit_scope_drops(scopes_.size() - 1);
            scopes_.pop_back();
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
        if (si.is_error_match) {
          LLVMValueRef ev = emit_expr(s->expr1.get());
          if (!ev) return false;
          LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx_);
          LLVMBasicBlockRef end_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "errm.end");
          int else_idx = -1;
          for (size_t i = 0; i < s->match_arms.size(); ++i) {
            if (si.match_arms[i].is_else) else_idx = static_cast<int>(i);
          }
          for (size_t i = 0; i < s->match_arms.size(); ++i) {
            if (si.match_arms[i].is_else) continue;
            LLVMValueRef g = err_globals_.at(si.match_arms[i].error_sym);
            LLVMValueRef target_id = LLVMBuildLoad2(builder_, i32_ty, g, "errm.id");
            LLVMValueRef cmp = LLVMBuildICmp(builder_, LLVMIntEQ, ev, target_id, "errm.eq");
            LLVMBasicBlockRef hit_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "errm.hit");
            LLVMBasicBlockRef next_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "errm.next");
            LLVMBuildCondBr(builder_, cmp, hit_bb, next_bb);
            LLVMPositionBuilderAtEnd(builder_, hit_bb);
            if (!emit_block(s->match_arms[i].body)) return false;
            if (!block_terminated()) LLVMBuildBr(builder_, end_bb);
            LLVMPositionBuilderAtEnd(builder_, next_bb);
          }
          if (else_idx >= 0) {
            if (!emit_block(s->match_arms[static_cast<size_t>(else_idx)].body)) return false;
          }
          if (!block_terminated()) LLVMBuildBr(builder_, end_bb);
          LLVMPositionBuilderAtEnd(builder_, end_bb);
          return true;
        }
        if (si.is_enum_match || si.is_int_match) {
          uint32_t etid = si.match_src_tid;
          LLVMValueRef ev = emit_expr(s->expr1.get());
          if (!ev) return false;
          LLVMTypeRef ety = llvm_types_[etid];
          bool is_sgn = si.is_enum_match
                            ? is_signed_int(sema_.types[sema_.types[etid].underlying_tid].kind)
                            : is_signed_int(sema_.types[etid].kind);
          LLVMBasicBlockRef end_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "em.end");
          std::vector<LLVMBasicBlockRef> arm_bbs;
          LLVMBasicBlockRef default_bb = nullptr;
          for (size_t i = 0; i < s->match_arms.size(); ++i) {
            LLVMBasicBlockRef bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "em.arm");
            arm_bbs.push_back(bb);
            if (si.match_arms[i].is_else) default_bb = bb;
          }
          LLVMBasicBlockRef unreach_bb = nullptr;
          if (!default_bb) {
            if (si.is_enum_match) {
              unreach_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "em.unreach");
              default_bb = unreach_bb;
            } else {
              default_bb = end_bb;
            }
          }
          LLVMValueRef sw = LLVMBuildSwitch(builder_, ev, default_bb,
                                            static_cast<unsigned>(s->match_arms.size()));
          for (size_t i = 0; i < s->match_arms.size(); ++i) {
            if (!si.match_arms[i].is_else) {
              LLVMAddCase(sw, LLVMConstInt(ety, static_cast<unsigned long long>(si.match_arms[i].enum_val),
                                           is_sgn ? 1 : 0),
                          arm_bbs[i]);
            }
          }
          for (size_t i = 0; i < s->match_arms.size(); ++i) {
            LLVMPositionBuilderAtEnd(builder_, arm_bbs[i]);
            if (!emit_block(s->match_arms[i].body)) return false;
            if (!block_terminated()) LLVMBuildBr(builder_, end_bb);
          }
          if (unreach_bb) {
            LLVMPositionBuilderAtEnd(builder_, unreach_bb);
            LLVMBuildUnreachable(builder_);
          }
          LLVMPositionBuilderAtEnd(builder_, end_bb);
          return true;
        }
        uint32_t vtid = si.match_src_tid;
        local_slot orig_ls{};
        bool owns_temp = false;
        if (!si.match_var.empty()) {
          orig_ls = lookup_local(si.match_var);
        }
        if (!orig_ls.ptr) {
          LLVMValueRef vval = emit_expr(s->expr1.get());
          if (!vval) return false;
          orig_ls.ptr = create_entry_alloca(vtid, "match.tmp");
          orig_ls.tid = vtid;
          LLVMBuildStore(builder_, vval, orig_ls.ptr);
          if (sema_.types[vtid].needs_drop) {
            owns_temp = true;
            scopes_.emplace_back();
            LLVMValueRef alive = create_entry_alloca_type(LLVMInt1TypeInContext(ctx_), "match.alive");
            LLVMBuildStore(builder_, LLVMConstInt(LLVMInt1TypeInContext(ctx_), 1, 0), alive);
            orig_ls.alive_flag = alive;
            cleanup_item ci;
            ci.kind = cleanup_item::kind_t::drop;
            ci.drop = {orig_ls.ptr, vtid, alive};
            scopes_.back().cleanups.push_back(ci);
          }
        }
        LLVMValueRef vptr = orig_ls.ptr;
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
            scopes_.emplace_back();
            if (sema_.types[ai.arm_tid].kind != sem_type_kind::unit) {
              LLVMValueRef pptr = emit_variant_payload_ptr(vptr, vtid);
              scopes_.back().vars[si.match_var] = {pptr, ai.arm_tid, orig_ls.alive_flag};
            }
            for (const auto &bs : s->match_arms[i].body) {
              if (block_terminated()) break;
              if (!emit_stmt(bs.get())) {
                scopes_.pop_back();
                if (owns_temp) scopes_.pop_back();
                return false;
              }
            }
            if (!block_terminated()) emit_scope_drops(scopes_.size() - 1);
            scopes_.pop_back();
          } else {
            if (!emit_block(s->match_arms[i].body)) {
              if (owns_temp) scopes_.pop_back();
              return false;
            }
          }
          if (!block_terminated()) LLVMBuildBr(builder_, end_bb);
        }

        if (unreach_bb) {
          LLVMPositionBuilderAtEnd(builder_, unreach_bb);
          LLVMBuildUnreachable(builder_);
        }
        LLVMPositionBuilderAtEnd(builder_, end_bb);
        if (owns_temp) {
          emit_scope_drops(scopes_.size() - 1);
          scopes_.pop_back();
        }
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
        {
          uint32_t ctid = cur_einfo_->at(s->expr1.get()).type_id;
          cond = maybe_deref_ref(cond, ctid);
        }
        LLVMBuildCondBr(builder_, cond, body_bb, end_bb);

        LLVMPositionBuilderAtEnd(builder_, body_bb);
        loop_stack_.push_back({cond_bb, end_bb, scopes_.size()});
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

        LLVMValueRef iv_slot = create_entry_alloca(it_tid, s->name + ".idx");
        LLVMValueRef user_slot = s->is_mut ? create_entry_alloca(it_tid, s->name) : iv_slot;
        LLVMBuildStore(builder_, start_v, iv_slot);

        bool is_signed = is_signed_int(sema_.types[it_tid].kind);
        LLVMBasicBlockRef body_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "for.body");
        LLVMBasicBlockRef step_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "for.step");
        LLVMBasicBlockRef end_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "for.end");

        if (s->range_inclusive) {
          LLVMValueRef init_ok = LLVMBuildICmp(builder_, is_signed ? LLVMIntSLE : LLVMIntULE,
                                               start_v, end_v, "for.init.cmp");
          LLVMBuildCondBr(builder_, init_ok, body_bb, end_bb);

          LLVMPositionBuilderAtEnd(builder_, body_bb);
          LLVMValueRef cur_i = LLVMBuildLoad2(builder_, ity, iv_slot, "for.i");
          if (s->is_mut) {
            LLVMBuildStore(builder_, cur_i, user_slot);
          }
          size_t outer_depth = scopes_.size();
          scopes_.emplace_back();
          scopes_.back().vars[s->name] = {user_slot, it_tid, nullptr};
          loop_stack_.push_back({step_bb, end_bb, outer_depth});
          bool ok_b = true;
          for (const auto &bs : s->body) {
            if (block_terminated()) break;
            if (!emit_stmt(bs.get())) { ok_b = false; break; }
          }
          loop_stack_.pop_back();
          if (ok_b && !block_terminated()) emit_scope_drops(outer_depth);
          scopes_.pop_back();
          if (!ok_b) return false;
          if (!block_terminated()) LLVMBuildBr(builder_, step_bb);

          LLVMBasicBlockRef inc_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "for.inc");
          LLVMPositionBuilderAtEnd(builder_, step_bb);
          LLVMValueRef cur_s = LLVMBuildLoad2(builder_, ity, iv_slot, "for.i2");
          LLVMValueRef at_end = LLVMBuildICmp(builder_, LLVMIntEQ, cur_s, end_v, "for.atend");
          LLVMBuildCondBr(builder_, at_end, end_bb, inc_bb);

          LLVMPositionBuilderAtEnd(builder_, inc_bb);
          LLVMValueRef next_i = LLVMBuildAdd(builder_, cur_s, LLVMConstInt(ity, 1, 0), "for.next");
          LLVMBuildStore(builder_, next_i, iv_slot);
          LLVMBuildBr(builder_, body_bb);
        } else {
          LLVMBasicBlockRef cond_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "for.cond");
          LLVMBuildBr(builder_, cond_bb);
          LLVMPositionBuilderAtEnd(builder_, cond_bb);
          LLVMValueRef cur_i = LLVMBuildLoad2(builder_, ity, iv_slot, "for.i");
          LLVMValueRef cond = LLVMBuildICmp(builder_, is_signed ? LLVMIntSLT : LLVMIntULT,
                                            cur_i, end_v, "for.cmp");
          LLVMBuildCondBr(builder_, cond, body_bb, end_bb);

          LLVMPositionBuilderAtEnd(builder_, body_bb);
          if (s->is_mut) {
            LLVMBuildStore(builder_, cur_i, user_slot);
          }
          size_t outer_depth = scopes_.size();
          scopes_.emplace_back();
          scopes_.back().vars[s->name] = {user_slot, it_tid, nullptr};
          loop_stack_.push_back({step_bb, end_bb, outer_depth});
          bool ok_b = true;
          for (const auto &bs : s->body) {
            if (block_terminated()) break;
            if (!emit_stmt(bs.get())) { ok_b = false; break; }
          }
          loop_stack_.pop_back();
          if (ok_b && !block_terminated()) emit_scope_drops(outer_depth);
          scopes_.pop_back();
          if (!ok_b) return false;
          if (!block_terminated()) LLVMBuildBr(builder_, step_bb);

          LLVMPositionBuilderAtEnd(builder_, step_bb);
          LLVMValueRef cur_s = LLVMBuildLoad2(builder_, ity, iv_slot, "for.i2");
          LLVMValueRef next_i = LLVMBuildAdd(builder_, cur_s, LLVMConstInt(ity, 1, 0), "for.next");
          LLVMBuildStore(builder_, next_i, iv_slot);
          LLVMBuildBr(builder_, cond_bb);
        }

        LLVMPositionBuilderAtEnd(builder_, end_bb);
        return true;
      }

      case stmt_kind::for_each: {
        const auto &si = cur_sinfo_->at(s);
        if (s->is_const_for) {
          LLVMValueRef tup_val = nullptr;
          LLVMValueRef tup_ptr = nullptr;
          if (!si.is_const_for_type_tuple) {
            if (s->is_mut) {
              uint32_t ltid = 0;
              tup_ptr = emit_lvalue_ptr(s->expr1.get(), ltid);
              if (!tup_ptr) return false;
            } else {
              tup_val = emit_expr(s->expr1.get());
              if (!tup_val) return false;
            }
          }
          const auto *saved_e = cur_einfo_;
          const auto *saved_s = cur_sinfo_;
          for (const auto &it : si.const_for_iters) {
            auto eit = sema_.fn_expr_info.find(it.sub_key);
            auto sit = sema_.fn_stmt_info.find(it.sub_key);
            cur_einfo_ = (eit != sema_.fn_expr_info.end()) ? &eit->second : nullptr;
            cur_sinfo_ = (sit != sema_.fn_stmt_info.end()) ? &sit->second : nullptr;

            scopes_.emplace_back();
            if (!it.is_type_iter) {
              if (s->is_mut) {
                LLVMValueRef eptr = LLVMBuildStructGEP2(builder_, llvm_types_[si.iter_src_tid],
                                                        tup_ptr, it.field_idx, "fc.mp");
                scopes_.back().vars[s->name] = {eptr, it.elem_tid, nullptr};
              } else {
                LLVMValueRef ev = LLVMBuildExtractValue(builder_, tup_val, it.field_idx, "fc.el");
                LLVMValueRef slot = create_entry_alloca(it.elem_tid, s->name);
                LLVMBuildStore(builder_, ev, slot);
                scopes_.back().vars[s->name] = {slot, it.elem_tid, nullptr};
              }
            }
            bool ok_b = true;
            for (const auto &bs : s->body) {
              if (block_terminated()) break;
              if (!emit_stmt(bs.get())) { ok_b = false; break; }
            }
            if (ok_b && !block_terminated()) emit_scope_drops(scopes_.size() - 1);
            scopes_.pop_back();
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
        // Zero-cost stack iterator protocol loop (`iter()` / `iter_mut()` + `next()`)
        if (si.is_iter_for) {
          scopes_.emplace_back();
          size_t iter_scope_depth = scopes_.size() - 1;
          uint32_t btid = 0;
          LLVMValueRef recv_ptr = emit_lvalue_ptr(s->expr1.get(), btid);
          if (!recv_ptr) {
            LLVMValueRef oval = emit_expr(s->expr1.get());
            if (!oval) { scopes_.pop_back(); return false; }
            uint32_t stid = cur_einfo_->at(s->expr1.get()).type_id;
            recv_ptr = create_entry_alloca(stid, "for.src");
            LLVMBuildStore(builder_, oval, recv_ptr);
            register_owned_local("__for_src_tmp", recv_ptr, stid);
          }
          LLVMValueRef it_val = LLVMBuildCall2(builder_, fn_types_.at(si.iter_init_sym),
                                               fn_vals_.at(si.iter_init_sym), &recv_ptr, 1, "for.it.v");
          LLVMValueRef it_slot = create_entry_alloca(si.iter_state_tid, "for.it");
          LLVMBuildStore(builder_, it_val, it_slot);
          register_owned_local("__for_it_state", it_slot, si.iter_state_tid);

          LLVMValueRef res_slot = create_entry_alloca(si.iter_res_tid, "for.res");
          LLVMBasicBlockRef hdr_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "fi.hdr");
          LLVMBasicBlockRef body_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "fi.body");
          LLVMBasicBlockRef end_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "fi.end");

          LLVMBuildBr(builder_, hdr_bb);
          LLVMPositionBuilderAtEnd(builder_, hdr_bb);
          LLVMValueRef nxt_raw = LLVMBuildCall2(builder_, fn_types_.at(si.iter_next_sym),
                                                fn_vals_.at(si.iter_next_sym), &it_slot, 1, "fi.nxt");
          LLVMValueRef nxt = uncoerce_abi_ret(nxt_raw, si.iter_res_tid, fn_abis_.at(si.iter_next_sym).ret);
          LLVMBuildStore(builder_, nxt, res_slot);
          LLVMValueRef tag = emit_variant_read_tag(res_slot, si.iter_res_tid);
          LLVMValueRef has_elem = LLVMBuildICmp(builder_, LLVMIntEQ, tag,
                                                LLVMConstInt(LLVMInt32TypeInContext(ctx_), si.iter_elem_alt, 0),
                                                "fi.has");
          LLVMBuildCondBr(builder_, has_elem, body_bb, end_bb);

          LLVMPositionBuilderAtEnd(builder_, body_bb);
          LLVMValueRef eval = emit_variant_extract_payload(res_slot, si.iter_res_tid, si.iter_elem_tid);
          LLVMValueRef el_slot = create_entry_alloca(si.iter_elem_tid, s->name);
          LLVMBuildStore(builder_, eval, el_slot);

          size_t body_depth = scopes_.size();
          scopes_.emplace_back();
          register_owned_local(s->name, el_slot, si.iter_elem_tid);
          loop_stack_.push_back({hdr_bb, end_bb, body_depth});
          bool ok_b = true;
          for (const auto &bs : s->body) {
            if (block_terminated()) break;
            if (!emit_stmt(bs.get())) { ok_b = false; break; }
          }
          loop_stack_.pop_back();
          if (ok_b && !block_terminated()) {
            emit_scope_drops(body_depth);
            LLVMBuildBr(builder_, hdr_bb);
          }
          scopes_.pop_back();
          if (!ok_b) { scopes_.pop_back(); return false; }

          LLVMPositionBuilderAtEnd(builder_, end_bb);
          emit_scope_drops(iter_scope_depth);
          scopes_.pop_back();
          return true;
        }
        uint32_t eff_src_tid = si.iter_src_tid;
        while (sema_.types[eff_src_tid].kind == sem_type_kind::ref_t) {
          eff_src_tid = sema_.types[eff_src_tid].elem_type_id;
        }
        const auto &st = sema_.types[eff_src_tid];
        LLVMValueRef data_ptr = nullptr;
        LLVMValueRef len_val = nullptr;
        if (st.kind == sem_type_kind::view_t) {
          LLVMValueRef vval = emit_expr(s->expr1.get());
          if (!vval) return false;
          uint32_t vtid = si.iter_src_tid;
          vval = maybe_deref_ref(vval, vtid);
          data_ptr = LLVMBuildExtractValue(builder_, vval, 0, "fe.ptr");
          len_val  = LLVMBuildExtractValue(builder_, vval, 1, "fe.len");
        } else {
          uint32_t btid = 0;
          data_ptr = emit_lvalue_ptr(s->expr1.get(), btid);
          if (!data_ptr) {
            LLVMValueRef oval = emit_expr(s->expr1.get());
            if (!oval) return false;
            data_ptr = create_entry_alloca(eff_src_tid, "fe.seq");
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
        size_t outer_depth = scopes_.size();
        scopes_.emplace_back();
        if (s->is_mut) {
          scopes_.back().vars[s->name] = {eptr, si.iter_elem_tid, nullptr};
        } else {
          LLVMValueRef eval = LLVMBuildLoad2(builder_, llvm_types_[si.iter_elem_tid], eptr, "fe.ev");
          LLVMBuildStore(builder_, eval, el_slot);
          scopes_.back().vars[s->name] = {el_slot, si.iter_elem_tid, nullptr};
        }
        loop_stack_.push_back({step_bb, end_bb, outer_depth});
        bool ok_b = true;
        for (const auto &bs : s->body) {
          if (block_terminated()) break;
          if (!emit_stmt(bs.get())) { ok_b = false; break; }
        }
        loop_stack_.pop_back();
        if (ok_b && !block_terminated()) emit_scope_drops(outer_depth);
        scopes_.pop_back();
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

      case stmt_kind::local_fn: {
        const auto &si = cur_sinfo_->at(s);
        LLVMValueRef v = emit_lambda_value(si.var_type_id, si.local_fn_caps);
        if (!v) return false;
        LLVMValueRef slot = create_entry_alloca(si.var_type_id, s->name);
        LLVMBuildStore(builder_, v, slot);
        register_owned_local(s->name, slot, si.var_type_id);
        return true;
      }

      case stmt_kind::for_c: {
        size_t init_depth = scopes_.size();
        scopes_.emplace_back();
        if (s->init_stmt && !emit_stmt(s->init_stmt.get())) {
          scopes_.pop_back();
          return false;
        }
        LLVMBasicBlockRef cond_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "forc.cond");
        LLVMBasicBlockRef body_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "forc.body");
        LLVMBasicBlockRef step_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "forc.step");
        LLVMBasicBlockRef end_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "forc.end");

        LLVMBuildBr(builder_, cond_bb);
        LLVMPositionBuilderAtEnd(builder_, cond_bb);
        if (s->expr1) {
          LLVMValueRef cond = emit_expr(s->expr1.get());
          if (!cond) { scopes_.pop_back(); return false; }
          uint32_t ctid = cur_einfo_->at(s->expr1.get()).type_id;
          cond = maybe_deref_ref(cond, ctid);
          LLVMBuildCondBr(builder_, cond, body_bb, end_bb);
        } else {
          LLVMBuildBr(builder_, body_bb);
        }

        LLVMPositionBuilderAtEnd(builder_, body_bb);
        size_t body_outer_depth = scopes_.size();
        loop_stack_.push_back({step_bb, end_bb, body_outer_depth});
        bool ok_b = emit_block(s->body);
        loop_stack_.pop_back();
        if (!ok_b) { scopes_.pop_back(); return false; }
        if (!block_terminated()) LLVMBuildBr(builder_, step_bb);

        LLVMPositionBuilderAtEnd(builder_, step_bb);
        if (s->step_stmt && !emit_stmt(s->step_stmt.get())) {
          scopes_.pop_back();
          return false;
        }
        if (!block_terminated()) LLVMBuildBr(builder_, cond_bb);

        LLVMPositionBuilderAtEnd(builder_, end_bb);
        emit_scope_drops(init_depth);
        scopes_.pop_back();
        return true;
      }

      case stmt_kind::defer_stmt: {
        cleanup_item ci;
        ci.kind = s->is_errdefer ? cleanup_item::kind_t::errdefer : cleanup_item::kind_t::defer;
        ci.defer_stmt = s;
        scopes_.back().cleanups.push_back(ci);
        return true;
      }

      case stmt_kind::unsafe_block:
        return emit_block(s->body);

      case stmt_kind::static_decl:
        return true;

      case stmt_kind::do_block:
        return emit_block(s->body);

      case stmt_kind::with_stmt: {
        uint32_t atid = 0;
        LLVMValueRef aptr = emit_lvalue_ptr(s->expr1.get(), atid);
        if (!aptr) { err_ = "failed to get address of allocator in 'with'"; return false; }
        with_alloc_ptrs_.push_back(aptr);
        bool ok_b = emit_block(s->body);
        with_alloc_ptrs_.pop_back();
        return ok_b;
      }

      case stmt_kind::break_stmt:
        emit_scope_drops(loop_stack_.back().scope_depth);
        LLVMBuildBr(builder_, loop_stack_.back().break_bb);
        return true;

      case stmt_kind::continue_stmt:
        emit_scope_drops(loop_stack_.back().scope_depth);
        LLVMBuildBr(builder_, loop_stack_.back().cont_bb);
        return true;
    }
    return true;
  }

  LLVMValueRef emit_view_elem_eq(LLVMValueRef l, LLVMValueRef r, LLVMTypeRef elem_ty) {
    LLVMTypeRef i1_ty = LLVMInt1TypeInContext(ctx_);
    LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx_);
    LLVMValueRef lp = LLVMBuildExtractValue(builder_, l, 0, "se.lp");
    LLVMValueRef ll = LLVMBuildExtractValue(builder_, l, 1, "se.ll");
    LLVMValueRef rp = LLVMBuildExtractValue(builder_, r, 0, "se.rp");
    LLVMValueRef rl = LLVMBuildExtractValue(builder_, r, 1, "se.rl");
    LLVMValueRef res_slot = create_entry_alloca_type(i1_ty, "se.res");
    LLVMValueRef idx_slot = create_entry_alloca_type(i64_ty, "se.idx");
    LLVMBuildStore(builder_, LLVMConstInt(i1_ty, 0, 0), res_slot);
    LLVMBuildStore(builder_, LLVMConstInt(i64_ty, 0, 0), idx_slot);
    LLVMValueRef len_eq = LLVMBuildICmp(builder_, LLVMIntEQ, ll, rl, "se.leq");
    LLVMBasicBlockRef loop_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "se.loop");
    LLVMBasicBlockRef body_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "se.body");
    LLVMBasicBlockRef step_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "se.step");
    LLVMBasicBlockRef eq_bb   = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "se.eq");
    LLVMBasicBlockRef done_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "se.done");
    LLVMBuildCondBr(builder_, len_eq, loop_bb, done_bb);

    LLVMPositionBuilderAtEnd(builder_, loop_bb);
    LLVMValueRef ci = LLVMBuildLoad2(builder_, i64_ty, idx_slot, "se.i");
    LLVMValueRef more = LLVMBuildICmp(builder_, LLVMIntULT, ci, ll, "se.more");
    LLVMBuildCondBr(builder_, more, body_bb, eq_bb);

    LLVMPositionBuilderAtEnd(builder_, body_bb);
    LLVMValueRef lb = LLVMBuildLoad2(builder_, elem_ty, LLVMBuildGEP2(builder_, elem_ty, lp, &ci, 1, "se.lbp"), "se.lb");
    LLVMValueRef rb = LLVMBuildLoad2(builder_, elem_ty, LLVMBuildGEP2(builder_, elem_ty, rp, &ci, 1, "se.rbp"), "se.rb");
    LLVMValueRef beq = LLVMBuildICmp(builder_, LLVMIntEQ, lb, rb, "se.beq");
    LLVMBuildCondBr(builder_, beq, step_bb, done_bb);

    LLVMPositionBuilderAtEnd(builder_, step_bb);
    LLVMBuildStore(builder_, LLVMBuildAdd(builder_, ci, LLVMConstInt(i64_ty, 1, 0), "se.ni"), idx_slot);
    LLVMBuildBr(builder_, loop_bb);

    LLVMPositionBuilderAtEnd(builder_, eq_bb);
    LLVMBuildStore(builder_, LLVMConstInt(i1_ty, 1, 0), res_slot);
    LLVMBuildBr(builder_, done_bb);

    LLVMPositionBuilderAtEnd(builder_, done_bb);
    return LLVMBuildLoad2(builder_, i1_ty, res_slot, "se.out");
  }

  LLVMValueRef emit_view_u8_eq(LLVMValueRef l, LLVMValueRef r) {
    return emit_view_elem_eq(l, r, LLVMInt8TypeInContext(ctx_));
  }

  LLVMValueRef emit_expr(const expr *e) {
    const auto &ei = cur_einfo_->at(e);
    LLVMTypeRef lty = llvm_types_[ei.type_id];

    // Compile-time constant folding straight to LLVM constants!
    sem_type_kind rk = sema_.types[ei.type_id].kind;
    if (ei.is_const_int && (is_int_type(rk) || is_char_type(rk) ||
                            rk == sem_type_kind::enum_t || rk == sem_type_kind::flags_t)) {
      sem_type_kind uk = (rk == sem_type_kind::enum_t || rk == sem_type_kind::flags_t)
                             ? sema_.types[sema_.types[ei.type_id].underlying_tid].kind
                             : rk;
      return LLVMConstInt(lty, static_cast<unsigned long long>(ei.const_int),
                          is_signed_int(uk) ? 1 : 0);
    }
    if (ei.is_const_float && is_float_type(sema_.types[ei.type_id].kind)) {
      return LLVMConstReal(lty, ei.const_float);
    }
    if (ei.is_const_bool && sema_.types[ei.type_id].kind == sem_type_kind::bool_t) {
      return LLVMConstInt(LLVMInt1TypeInContext(ctx_), ei.const_bool ? 1 : 0, 0);
    }
    if (ei.is_const_str && sema_.types[ei.type_id].kind == sem_type_kind::view_t) {
      return make_const_str_view_for_elem(ei.const_str, sema_.types[ei.type_id].elem_type_id);
    }
    if (ei.tavl_val != nullptr) {
      return emit_tavl_const(*ei.tavl_val, ei.type_id);
    }

    switch (e->kind) {
      case expr_kind::null_lit:
        return LLVMConstPointerNull(ptr_type());

      case expr_kind::string_lit:
      case expr_kind::char_lit: {
        if (ei.is_literal_op_call) {
          LLVMValueRef sv = emit_str_lit_view(ei.const_str);
          LLVMValueRef callee = fn_vals_.at(ei.resolved_symbol);
          LLVMTypeRef fty = fn_types_.at(ei.resolved_symbol);
          const char *rname = (sema_.types[ei.type_id].kind == sem_type_kind::unit) ? "" : "litop";
          return LLVMBuildCall2(builder_, fty, callee, &sv, 1, rname);
        }
        return emit_str_lit_view(e->text);
      }

      case expr_kind::this_expr:
      case expr_kind::ident: {
        if (ei.is_fn_addr_of) {
          return fn_vals_.at(ei.resolved_symbol);
        }
        if (ei.is_static_var) {
          LLVMValueRef g = static_var_vals_.at(ei.resolved_symbol);
          return LLVMBuildLoad2(builder_, llvm_types_[ei.type_id], g, "stat.ld");
        }
        if (ei.is_error_slot) {
          LLVMValueRef g = err_globals_.at(ei.resolved_symbol);
          return LLVMBuildLoad2(builder_, LLVMInt32TypeInContext(ctx_), g, "err_id");
        }
        if (sema_.types[ei.type_id].is_fn_functor) {
          return LLVMConstNull(lty);
        }
        if (ei.is_fn_args_tuple) {
          LLVMValueRef agg = LLVMGetUndef(lty);
          unsigned idx = 0;
          for (const auto &p : cur_fn_->params) {
            if (p.is_this) continue;
            auto pls = lookup_local(p.name);
            LLVMValueRef pv = LLVMBuildLoad2(builder_, llvm_types_[pls.tid], pls.ptr, "arg.ld");
            agg = LLVMBuildInsertValue(builder_, agg, pv, idx++, "args.ins");
          }
          return agg;
        }
        if (e->kind == expr_kind::ident && sema_.types[ei.type_id].kind == sem_type_kind::ref_t) {
          if (ei.resolved_symbol == "__implicit_this_field") {
            auto tls = lookup_local("this");
            LLVMValueRef fptr = LLVMBuildStructGEP2(builder_, llvm_types_[tls.tid], tls.ptr,
                                                    ei.field_index, "this_ref.p");
            return LLVMBuildLoad2(builder_, ptr_type(), fptr, "this_ref.ld");
          }
          auto ls = lookup_local(e->text);
          return LLVMBuildLoad2(builder_, ptr_type(), ls.ptr, "ref.ld");
        }
        uint32_t ltid = 0;
        LLVMValueRef ptr = emit_lvalue_ptr(e, ltid);
        return emit_load_or_copy(ptr, ltid);
      }

      case expr_kind::lambda:
        return emit_lambda_value(ei.type_id, ei.lambda_caps);

      case expr_kind::move_expr: {
        auto ls = lookup_local(ei.resolved_symbol);
        if (!ls.ptr) { err_ = "unknown variable in move codegen"; return nullptr; }
        if (ls.alive_flag) {
          LLVMBuildStore(builder_, LLVMConstInt(LLVMInt1TypeInContext(ctx_), 0, 0), ls.alive_flag);
        }
        return emit_move_from_ptr(ls.ptr, ls.tid);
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
        if (ei.is_op_overload) {
          std::vector<std::pair<LLVMValueRef, uint32_t>> temp_drops;
          uint32_t otid = 0;
          LLVMValueRef optr = emit_lvalue_ptr(e->lhs.get(), otid);
          if (!optr) {
            LLVMValueRef oval = emit_expr(e->lhs.get());
            if (!oval) return nullptr;
            otid = cur_einfo_->at(e->lhs.get()).type_id;
            optr = create_entry_alloca(otid, "opidx.this");
            LLVMBuildStore(builder_, oval, optr);
            if (sema_.types[otid].needs_drop) temp_drops.push_back({optr, otid});
          }
          const sem_fn *callee_sem = fn_by_sym_.at(ei.resolved_symbol);
          uint32_t kt = callee_sem->params[1].type_id;
          bool by_ptr = !ei.runtime_arg_is_mut.empty() && ei.runtime_arg_is_mut[0];
          LLVMValueRef karg = nullptr;
          if (by_ptr) {
            uint32_t kltid = 0;
            karg = emit_lvalue_ptr(e->rhs.get(), kltid);
            if (!karg || kltid != kt) {
              LLVMValueRef kv = emit_expr_coerced(e->rhs.get(), kt);
              if (!kv) return nullptr;
              karg = create_entry_alloca(kt, "opidx.k");
              LLVMBuildStore(builder_, kv, karg);
              if (sema_.types[kt].needs_drop) temp_drops.push_back({karg, kt});
            }
          } else {
            karg = emit_expr_coerced(e->rhs.get(), kt);
            if (!karg) return nullptr;
          }
          LLVMValueRef cargs[2] = {optr, karg};
          const char *rname = (sema_.types[ei.type_id].kind == sem_type_kind::unit) ? "" : "opidx";
          LLVMValueRef rv = LLVMBuildCall2(builder_, fn_types_.at(ei.resolved_symbol),
                                           fn_vals_.at(ei.resolved_symbol), cargs, 2, rname);
          for (size_t i = temp_drops.size(); i > 0; --i) {
            emit_drop_in_place(temp_drops[i - 1].first, temp_drops[i - 1].second, fn_drop_err_slot_);
          }
          return rv;
        }
        uint32_t etid = 0;
        LLVMValueRef ptr = emit_lvalue_ptr(e, etid);
        if (ptr) {
          return emit_load_or_copy(ptr, etid);
        }
        if (ei.is_tuple_const_index) {
          LLVMValueRef base = emit_expr(e->lhs.get());
          if (!base) return nullptr;
          return LLVMBuildExtractValue(builder_, base, ei.field_index, "tup.ext");
        }
        return nullptr;
      }

      case expr_kind::type_ctor:
        if (sema_.types[ei.type_id].kind == sem_type_kind::union_t) {
          if (e->elems.empty()) return LLVMConstNull(lty);
          LLVMValueRef uslot = create_entry_alloca(ei.type_id, "union.init");
          LLVMBuildStore(builder_, LLVMConstNull(lty), uslot);
          LLVMValueRef fv = emit_expr_coerced(e->elems[0].get(), ei.target_elem_tid);
          if (!fv) return nullptr;
          LLVMBuildStore(builder_, fv, uslot);
          return LLVMBuildLoad2(builder_, lty, uslot, "union.val");
        }
        return emit_class_ctor_expr(e, ei);

      case expr_kind::tuple_lit: {
        if (sema_.types[ei.type_id].kind == sem_type_kind::union_t) {
          if (e->elems.empty()) return LLVMConstNull(lty);
          LLVMValueRef uslot = create_entry_alloca(ei.type_id, "union.init");
          LLVMBuildStore(builder_, LLVMConstNull(lty), uslot);
          LLVMValueRef fv = emit_expr_coerced(e->elems[0].get(), ei.target_elem_tid);
          if (!fv) return nullptr;
          LLVMBuildStore(builder_, fv, uslot);
          return LLVMBuildLoad2(builder_, lty, uslot, "union.val");
        }
        if (ei.is_ctor_call || ei.is_all_fields_ctor) {
          return emit_class_ctor_expr(e, ei);
        }
        if (e->elems.empty()) {
          return emit_default_value(ei.type_id);
        }
        const auto &dt = sema_.types[ei.type_id];
        LLVMValueRef agg = LLVMGetUndef(lty);
        unsigned out_idx = 0;
        for (size_t i = 0; i < e->elems.size(); ++i) {
          if (e->elems[i]->kind == expr_kind::spread) {
            const expr *tup_e = e->elems[i]->lhs.get();
            uint32_t tup_tid = cur_einfo_->at(tup_e).type_id;
            const auto &st = sema_.types[tup_tid];
            uint32_t ltid = 0;
            LLVMValueRef lptr = emit_lvalue_ptr(tup_e, ltid);
            LLVMValueRef rval = nullptr;
            if (!lptr) {
              rval = emit_expr(tup_e);
              if (!rval) return nullptr;
            }
            for (size_t j = 0; j < st.fields.size(); ++j) {
              uint32_t ftid = st.fields[j].type_id;
              uint32_t exp_etid = (dt.kind == sem_type_kind::array_t)
                                      ? dt.elem_type_id
                                      : (out_idx < dt.fields.size() ? dt.fields[out_idx].type_id : ftid);
              LLVMValueRef fv = nullptr;
              if (lptr) {
                LLVMValueRef fp = LLVMBuildStructGEP2(builder_, llvm_types_[tup_tid], lptr,
                                                      static_cast<unsigned>(j), "sp.p");
                fv = emit_load_or_copy(fp, ftid);
              } else {
                fv = LLVMBuildExtractValue(builder_, rval, static_cast<unsigned>(j), "sp.e");
              }
              if (!fv) return nullptr;
              fv = maybe_deref_ref(fv, ftid);
              if (sema_.types[ftid].kind == sem_type_kind::ref_t) ftid = sema_.types[ftid].elem_type_id;
              fv = maybe_wrap_variant(fv, ftid, exp_etid);
              agg = LLVMBuildInsertValue(builder_, agg, fv, out_idx++, "ins");
            }
          } else {
            uint32_t exp_etid = (dt.kind == sem_type_kind::array_t)
                                    ? dt.elem_type_id
                                    : (out_idx < dt.fields.size() ? dt.fields[out_idx].type_id
                                                                  : cur_einfo_->at(e->elems[i].get()).type_id);
            LLVMValueRef ev = emit_expr_coerced(e->elems[i].get(), exp_etid);
            if (!ev) return nullptr;
            agg = LLVMBuildInsertValue(builder_, agg, ev, out_idx++, "ins");
          }
        }
        return agg;
      }

      case expr_kind::field: {
        if (ei.is_union_field) {
          uint32_t btid = 0;
          LLVMValueRef uptr = emit_lvalue_ptr(e->lhs.get(), btid);
          if (!uptr) {
            LLVMValueRef uval = emit_expr(e->lhs.get());
            if (!uval) return nullptr;
            uint32_t utid = cur_einfo_->at(e->lhs.get()).type_id;
            uptr = create_entry_alloca(utid, "union.tmp");
            LLVMBuildStore(builder_, uval, uptr);
          }
          return LLVMBuildLoad2(builder_, llvm_types_[ei.type_id], uptr, "union.fld");
        }
        if (ei.is_smart_deref || ei.is_runtime_field) {
          uint32_t ftid = 0;
          LLVMValueRef fptr = emit_lvalue_ptr(e, ftid);
          if (!fptr) return nullptr;
          return emit_load_or_copy(fptr, ftid);
        }
        // Prefer direct GEP+load when base is an lvalue so reading `a.x` never invokes `copy(a)`!
        uint32_t btid = 0;
        LLVMValueRef bptr = emit_lvalue_ptr(e->lhs.get(), btid);
        if (bptr) {
          LLVMValueRef fptr = LLVMBuildStructGEP2(builder_, llvm_types_[btid], bptr, ei.field_index, "fld.p");
          return emit_load_or_copy(fptr, ei.type_id);
        }
        LLVMValueRef base = emit_expr(e->lhs.get());
        if (!base) return nullptr;
        return LLVMBuildExtractValue(builder_, base, ei.field_index, "ext");
      }

      case expr_kind::unary: {
        if (ei.is_op_overload) {
          std::vector<std::pair<LLVMValueRef, uint32_t>> temp_drops;
          uint32_t otid = 0;
          LLVMValueRef optr = emit_lvalue_ptr(e->lhs.get(), otid);
          if (!optr) {
            LLVMValueRef oval = emit_expr(e->lhs.get());
            if (!oval) return nullptr;
            otid = cur_einfo_->at(e->lhs.get()).type_id;
            optr = create_entry_alloca(otid, "opun.this");
            LLVMBuildStore(builder_, oval, optr);
            if (sema_.types[otid].needs_drop) temp_drops.push_back({optr, otid});
          }
          const char *rname = (sema_.types[ei.type_id].kind == sem_type_kind::unit) ? "" : "opun";
          LLVMValueRef rv = LLVMBuildCall2(builder_, fn_types_.at(ei.resolved_symbol),
                                           fn_vals_.at(ei.resolved_symbol), &optr, 1, rname);
          for (size_t i = temp_drops.size(); i > 0; --i) {
            emit_drop_in_place(temp_drops[i - 1].first, temp_drops[i - 1].second, fn_drop_err_slot_);
          }
          return rv;
        }
        LLVMValueRef v = emit_expr(e->lhs.get());
        if (!v) return nullptr;
        uint32_t vtid = cur_einfo_->at(e->lhs.get()).type_id;
        v = maybe_deref_ref(v, vtid);
        if (e->op == token_kind::minus) {
          return is_float_type(sema_.types[ei.type_id].kind)
                     ? LLVMBuildFNeg(builder_, v, "fneg")
                     : LLVMBuildNeg(builder_, v, "neg");
        }
        if (e->op == token_kind::bang) {
          return LLVMBuildXor(builder_, v, LLVMConstInt(LLVMInt1TypeInContext(ctx_), 1, 0), "not");
        }
        if (e->op == token_kind::tilde) {
          LLVMValueRef inv = LLVMBuildNot(builder_, v, "bnot");
          const auto &et = sema_.types[ei.type_id];
          if (et.kind == sem_type_kind::flags_t) {
            inv = LLVMBuildAnd(builder_, inv, LLVMConstInt(lty, et.all_flags_mask, 0), "fnot");
          }
          return inv;
        }
        return nullptr;
      }

      case expr_kind::in_op: {
        LLVMValueRef lv = emit_expr(e->lhs.get());
        LLVMValueRef rv = emit_expr(e->rhs.get());
        if (!lv || !rv) return nullptr;
        LLVMValueRef masked = LLVMBuildAnd(builder_, rv, lv, "in.and");
        return LLVMBuildICmp(builder_, LLVMIntEQ, masked, lv, "in.eq");
      }

      case expr_kind::ternary: {
        if (ei.ternary_const_taken == 1) {
          return emit_expr_coerced(e->rhs.get(), ei.type_id);
        }
        if (ei.ternary_const_taken == 2) {
          return emit_expr_coerced(e->else_expr.get(), ei.type_id);
        }
        LLVMValueRef cond = emit_expr(e->lhs.get());
        if (!cond) return nullptr;
        bool is_unit = (sema_.types[ei.type_id].kind == sem_type_kind::unit);
        LLVMValueRef res_slot = is_unit ? nullptr : create_entry_alloca(ei.type_id, "tern.res");
        LLVMBasicBlockRef then_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "tern.then");
        LLVMBasicBlockRef else_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "tern.else");
        LLVMBasicBlockRef done_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "tern.done");
        LLVMBuildCondBr(builder_, cond, then_bb, else_bb);

        LLVMPositionBuilderAtEnd(builder_, then_bb);
        LLVMValueRef tv = emit_expr_coerced(e->rhs.get(), ei.type_id);
        if (!is_unit && tv) LLVMBuildStore(builder_, tv, res_slot);
        if (!block_terminated()) LLVMBuildBr(builder_, done_bb);

        LLVMPositionBuilderAtEnd(builder_, else_bb);
        LLVMValueRef ev = emit_expr_coerced(e->else_expr.get(), ei.type_id);
        if (!is_unit && ev) LLVMBuildStore(builder_, ev, res_slot);
        if (!block_terminated()) LLVMBuildBr(builder_, done_bb);

        LLVMPositionBuilderAtEnd(builder_, done_bb);
        return is_unit ? nullptr : LLVMBuildLoad2(builder_, lty, res_slot, "tern.out");
      }

      case expr_kind::or_else: {
        LLVMValueRef lv = emit_expr(e->lhs.get());
        if (!lv) return nullptr;
        LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx_);
        bool is_unit = (sema_.types[ei.type_id].kind == sem_type_kind::unit);
        LLVMValueRef res_slot = is_unit ? nullptr : create_entry_alloca(ei.type_id, "or.res");
        LLVMValueRef vslot = nullptr;
        LLVMValueRef is_err = nullptr;
        if (ei.or_src_is_bare_err) {
          is_err = LLVMBuildICmp(builder_, LLVMIntNE, lv, LLVMConstInt(i32_ty, 0, 0), "or.iserr");
        } else {
          vslot = create_entry_alloca(ei.or_src_tid, "or.var");
          LLVMBuildStore(builder_, lv, vslot);
          LLVMValueRef tag = emit_variant_read_tag(vslot, ei.or_src_tid);
          is_err = LLVMBuildICmp(builder_, LLVMIntEQ, tag,
                                 LLVMConstInt(i32_ty, ei.or_err_alt, 0), "or.iserr");
        }

        LLVMBasicBlockRef ok_bb   = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "or.ok");
        LLVMBasicBlockRef err_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "or.err");
        LLVMBasicBlockRef done_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "or.done");
        LLVMBuildCondBr(builder_, is_err, err_bb, ok_bb);

        // Success branch: extract payload T (if not unit / bare error)
        LLVMPositionBuilderAtEnd(builder_, ok_bb);
        if (!ei.or_src_is_bare_err && !is_unit) {
          uint32_t ok_alt_tid = sema_.types[ei.or_src_tid].variant_alts[ei.or_ok_alt];
          LLVMValueRef pay = emit_variant_extract_payload(vslot, ei.or_src_tid, ok_alt_tid);
          if (ok_alt_tid != ei.type_id) {
            uint32_t ptid = ok_alt_tid;
            pay = maybe_deref_ref(pay, ptid);
          }
          LLVMBuildStore(builder_, pay, res_slot);
        }
        LLVMBuildBr(builder_, done_bb);

        // Error/absent branch: bind `err : error` (unless void-opt) and execute return / block / fallback
        LLVMPositionBuilderAtEnd(builder_, err_bb);
        uint32_t err_tid = ei.or_src_is_bare_err
                               ? ei.or_src_tid
                               : sema_.types[ei.or_src_tid].variant_alts[ei.or_err_alt];
        LLVMValueRef err_val = nullptr;
        scopes_.emplace_back();
        if (!ei.or_src_is_void_opt) {
          err_val = ei.or_src_is_bare_err
                        ? lv
                        : emit_variant_extract_payload(vslot, ei.or_src_tid, err_tid);
          LLVMValueRef err_slot = create_entry_alloca_type(i32_ty, "or.errval");
          LLVMBuildStore(builder_, err_val, err_slot);
          scopes_.back().vars["err"] = {err_slot, err_tid, nullptr};
        }

        if (e->or_is_return) {
          LLVMValueRef ret_v = nullptr;
          if (!e->rhs) {
            if (!ei.or_src_is_void_opt) {
              ret_v = maybe_wrap_variant(err_val, err_tid, cur_fn_->ret_type_id);
            }
          } else {
            ret_v = emit_expr_coerced(e->rhs.get(), cur_fn_->ret_type_id);
          }
          scopes_.pop_back();
          LLVMValueRef err_cond = compute_return_err_cond(ret_v, cur_fn_->ret_type_id);
          emit_scope_drops(0, err_cond, /*is_fn_exit=*/true);
          emit_fallible_ctor_rollback(ret_v);
          emit_ret_merging_drop_err(ret_v, cur_fn_->ret_type_id);
        } else if (e->or_is_block) {
          size_t n = e->or_body.size();
          size_t limit = ei.or_block_yield_expr ? (n - 1) : n;
          for (size_t k = 0; k < limit; ++k) {
            if (block_terminated()) break;
            if (!emit_stmt(e->or_body[k].get())) { scopes_.pop_back(); return nullptr; }
          }
          if (!block_terminated()) {
            if (ei.or_block_yield_expr && !is_unit) {
              LLVMValueRef yv = emit_expr_coerced(ei.or_block_yield_expr, ei.type_id);
              if (yv) LLVMBuildStore(builder_, yv, res_slot);
            }
            emit_scope_drops(scopes_.size() - 1);
            LLVMBuildBr(builder_, done_bb);
          }
          scopes_.pop_back();
        } else {
          LLVMValueRef fv = emit_expr_coerced(e->rhs.get(), ei.type_id);
          if (!is_unit && fv) LLVMBuildStore(builder_, fv, res_slot);
          emit_scope_drops(scopes_.size() - 1);
          scopes_.pop_back();
          if (!block_terminated()) LLVMBuildBr(builder_, done_bb);
        }

        LLVMPositionBuilderAtEnd(builder_, done_bb);
        return is_unit ? nullptr : LLVMBuildLoad2(builder_, lty, res_slot, "or.out");
      }

      case expr_kind::binary: {
        if (ei.is_op_overload) {
          std::vector<std::pair<LLVMValueRef, uint32_t>> temp_drops;
          uint32_t otid = 0;
          LLVMValueRef optr = emit_lvalue_ptr(e->lhs.get(), otid);
          if (!optr) {
            LLVMValueRef oval = emit_expr(e->lhs.get());
            if (!oval) return nullptr;
            otid = cur_einfo_->at(e->lhs.get()).type_id;
            optr = create_entry_alloca(otid, "opbin.this");
            LLVMBuildStore(builder_, oval, optr);
            if (sema_.types[otid].needs_drop) temp_drops.push_back({optr, otid});
          }
          const sem_fn *callee_sem = fn_by_sym_.at(ei.resolved_symbol);
          uint32_t rt = callee_sem->params[1].type_id;
          bool by_ptr = !ei.runtime_arg_is_mut.empty() && ei.runtime_arg_is_mut[0];
          LLVMValueRef rarg = nullptr;
          if (by_ptr) {
            uint32_t rltid = 0;
            rarg = emit_lvalue_ptr(e->rhs.get(), rltid);
            if (!rarg || rltid != rt) {
              LLVMValueRef rv = emit_expr_coerced(e->rhs.get(), rt);
              if (!rv) return nullptr;
              rarg = create_entry_alloca(rt, "opbin.rhs");
              LLVMBuildStore(builder_, rv, rarg);
              if (sema_.types[rt].needs_drop) temp_drops.push_back({rarg, rt});
            }
          } else {
            rarg = emit_expr_coerced(e->rhs.get(), rt);
            if (!rarg) return nullptr;
          }
          LLVMValueRef cargs[2] = {optr, rarg};
          const char *rname = (sema_.types[ei.type_id].kind == sem_type_kind::unit) ? "" : "opbin";
          LLVMValueRef rv = LLVMBuildCall2(builder_, fn_types_.at(ei.resolved_symbol),
                                           fn_vals_.at(ei.resolved_symbol), cargs, 2, rname);
          for (size_t i = temp_drops.size(); i > 0; --i) {
            emit_drop_in_place(temp_drops[i - 1].first, temp_drops[i - 1].second, fn_drop_err_slot_);
          }
          return rv;
        }
        LLVMValueRef l = emit_expr(e->lhs.get());
        LLVMValueRef r = emit_expr(e->rhs.get());
        if (!l || !r) return nullptr;
        uint32_t ltid = cur_einfo_->at(e->lhs.get()).type_id;
        uint32_t rtid = cur_einfo_->at(e->rhs.get()).type_id;
        l = maybe_deref_ref(l, ltid);
        r = maybe_deref_ref(r, rtid);
        if (ei.builtin == expr_builtin_op::str_eq || ei.builtin == expr_builtin_op::str_ne) {
          LLVMTypeRef ety = (ei.target_elem_tid < llvm_types_.size())
                                ? llvm_types_[ei.target_elem_tid]
                                : LLVMInt8TypeInContext(ctx_);
          LLVMValueRef is_eq = emit_view_elem_eq(l, r, ety);
          if (ei.builtin == expr_builtin_op::str_ne) {
            return LLVMBuildXor(builder_, is_eq, LLVMConstInt(LLVMInt1TypeInContext(ctx_), 1, 0), "se.ne");
          }
          return is_eq;
        }
        sem_type_kind lk = sema_.types[ltid].kind;
        if (lk == sem_type_kind::enum_t || lk == sem_type_kind::flags_t) {
          lk = sema_.types[sema_.types[ltid].underlying_tid].kind;
        }
        bool is_flt = is_float_type(lk);
        bool is_sgn = is_signed_int(lk);

        switch (e->op) {
          case token_kind::plus:    return is_flt ? LLVMBuildFAdd(builder_, l, r, "fadd") : LLVMBuildAdd(builder_, l, r, "add");
          case token_kind::minus:   return is_flt ? LLVMBuildFSub(builder_, l, r, "fsub") : LLVMBuildSub(builder_, l, r, "sub");
          case token_kind::star:    return is_flt ? LLVMBuildFMul(builder_, l, r, "fmul") : LLVMBuildMul(builder_, l, r, "mul");
          case token_kind::slash:
            if (is_flt) return LLVMBuildFDiv(builder_, l, r, "fdiv");
            return emit_checked_int_div_rem(l, r, lk, false);
          case token_kind::percent:
            return emit_checked_int_div_rem(l, r, lk, true);
          case token_kind::amp:
          case token_kind::amp_amp:   return LLVMBuildAnd(builder_, l, r, "and");
          case token_kind::pipe:
          case token_kind::pipe_pipe: return LLVMBuildOr(builder_, l, r, "or");
          case token_kind::caret:     return LLVMBuildXor(builder_, l, r, "xor");
          case token_kind::shl:       return emit_checked_int_shift(l, r, lk, false);
          case token_kind::shr:       return emit_checked_int_shift(l, r, lk, true);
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
        if (ei.builtin == expr_builtin_op::seq_get) {
          uint32_t stid = cur_einfo_->at(e->lhs->lhs.get()).type_id;
          while (sema_.types[stid].kind == sem_type_kind::ref_t) {
            stid = sema_.types[stid].elem_type_id;
          }
          const auto &st = sema_.types[stid];
          LLVMValueRef idx_v = emit_expr(e->elems[0].get());
          if (!idx_v) return nullptr;
          uint32_t itid = cur_einfo_->at(e->elems[0].get()).type_id;
          idx_v = maybe_deref_ref(idx_v, itid);

          LLVMValueRef ptr_v = nullptr;
          LLVMValueRef len_v = nullptr;
          if (st.kind == sem_type_kind::view_t) {
            LLVMValueRef vval = emit_expr(e->lhs->lhs.get());
            if (!vval) return nullptr;
            uint32_t l_tid = cur_einfo_->at(e->lhs->lhs.get()).type_id;
            vval = maybe_deref_ref(vval, l_tid);
            ptr_v = LLVMBuildExtractValue(builder_, vval, 0, "sg.ptr");
            len_v = LLVMBuildExtractValue(builder_, vval, 1, "sg.len");
          } else {
            uint32_t btid = 0;
            ptr_v = emit_lvalue_ptr(e->lhs->lhs.get(), btid);
            if (!ptr_v) {
              LLVMValueRef oval = emit_expr(e->lhs->lhs.get());
              if (!oval) return nullptr;
              ptr_v = create_entry_alloca(stid, "sg.arr");
              LLVMBuildStore(builder_, oval, ptr_v);
            }
            len_v = LLVMConstInt(LLVMInt64TypeInContext(ctx_), st.array_len, 0);
          }

          LLVMValueRef res_slot = create_entry_alloca(ei.type_id, "sg.res");
          LLVMValueRef in_b = LLVMBuildICmp(builder_, LLVMIntULT, idx_v, len_v, "sg.ok");
          LLVMBasicBlockRef hit_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "sg.hit");
          LLVMBasicBlockRef miss_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "sg.miss");
          LLVMBasicBlockRef end_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "sg.end");
          LLVMBuildCondBr(builder_, in_b, hit_bb, miss_bb);

          const auto &vt = sema_.types[ei.type_id];
          uint32_t ref_tid = vt.variant_alts[0];
          uint32_t void_tid = vt.variant_alts[1];

          LLVMPositionBuilderAtEnd(builder_, hit_bb);
          LLVMValueRef ep = LLVMBuildGEP2(builder_, llvm_types_[ei.target_elem_tid], ptr_v, &idx_v, 1, "sg.ep");
          LLVMBuildStore(builder_, maybe_wrap_variant(ep, ref_tid, ei.type_id), res_slot);
          LLVMBuildBr(builder_, end_bb);

          LLVMPositionBuilderAtEnd(builder_, miss_bb);
          LLVMBuildStore(builder_, maybe_wrap_variant(LLVMConstInt(LLVMInt8TypeInContext(ctx_), 0, 0), void_tid, ei.type_id), res_slot);
          LLVMBuildBr(builder_, end_bb);

          LLVMPositionBuilderAtEnd(builder_, end_bb);
          return LLVMBuildLoad2(builder_, llvm_types_[ei.type_id], res_slot, "sg.out");
        }
        if (ei.builtin == expr_builtin_op::link_id_slot) {
          LLVMValueRef g = lid_globals_.at(ei.resolved_symbol);
          LLVMValueRef ld = LLVMBuildLoad2(builder_, LLVMInt64TypeInContext(ctx_), g, "lid");
          LLVMSetVolatile(ld, 1);
          LLVMSetAlignment(ld, 8);
          return ld;
        }
        if (ei.builtin == expr_builtin_op::meta_field_get) {
          uint32_t btid = 0;
          LLVMValueRef optr = emit_lvalue_ptr(e->elems[0].get(), btid);
          if (optr) {
            LLVMValueRef fptr = LLVMBuildStructGEP2(builder_, llvm_types_[btid], optr, ei.field_index, "mf.p");
            return emit_load_or_copy(fptr, ei.type_id);
          }
          LLVMValueRef oval = emit_expr(e->elems[0].get());
          if (!oval) return nullptr;
          return LLVMBuildExtractValue(builder_, oval, ei.field_index, "mf.ext");
        }
        if (ei.builtin == expr_builtin_op::meta_field_set) {
          uint32_t btid = 0;
          LLVMValueRef optr = emit_lvalue_ptr(e->elems[0].get(), btid);
          if (!optr) { err_ = "meta field set requires mutable lvalue"; return nullptr; }
          LLVMValueRef fptr = LLVMBuildStructGEP2(builder_, llvm_types_[btid], optr, ei.field_index, "mfs.p");
          LLVMValueRef val = emit_expr_coerced(e->elems[1].get(), ei.target_elem_tid);
          if (!val) return nullptr;
          if (sema_.types[ei.target_elem_tid].needs_drop) {
            emit_drop_in_place(fptr, ei.target_elem_tid, fn_drop_err_slot_);
          }
          LLVMBuildStore(builder_, val, fptr);
          return nullptr;
        }
        if (ei.builtin == expr_builtin_op::swap_op) {
          uint32_t t0 = 0, t1 = 0;
          LLVMValueRef p0 = emit_lvalue_ptr(e->elems[0].get(), t0);
          LLVMValueRef p1 = emit_lvalue_ptr(e->elems[1].get(), t1);
          if (!p0 || !p1) return nullptr;
          emit_swap_in_place(p0, p1, ei.target_elem_tid);
          return nullptr;
        }
        if (ei.builtin == expr_builtin_op::class_to_tuple) {
          uint32_t src_tid = ei.target_elem_tid;
          uint32_t dst_tid = ei.type_id;
          if (src_tid == dst_tid) {
            return emit_expr(e->elems[0].get());
          }
          const auto &ct = sema_.types[src_tid];
          uint32_t ltid = 0;
          LLVMValueRef src_ptr = emit_lvalue_ptr(e->elems[0].get(), ltid);
          LLVMValueRef src_val = nullptr;
          if (!src_ptr) {
            src_val = emit_expr(e->elems[0].get());
            if (!src_val) return nullptr;
          }
          LLVMValueRef agg = LLVMGetUndef(llvm_types_[dst_tid]);
          for (size_t fi = 0; fi < ct.fields.size(); ++fi) {
            LLVMValueRef fv = nullptr;
            if (src_ptr) {
              LLVMValueRef fptr = LLVMBuildStructGEP2(builder_, llvm_types_[src_tid], src_ptr,
                                                      static_cast<unsigned>(fi), "c2t.p");
              fv = emit_load_or_copy(fptr, ct.fields[fi].type_id);
            } else {
              fv = LLVMBuildExtractValue(builder_, src_val, static_cast<unsigned>(fi), "c2t.e");
            }
            if (!fv) return nullptr;
            agg = LLVMBuildInsertValue(builder_, agg, fv, static_cast<unsigned>(fi), "c2t.ins");
          }
          return agg;
        }
        if (ei.builtin == expr_builtin_op::error_str_op || ei.builtin == expr_builtin_op::error_owner_op) {
          LLVMValueRef ev = emit_expr(e->elems[0].get());
          if (!ev) return nullptr;
          LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx_);
          LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx_);
          LLVMTypeRef arr_ty = LLVMArrayType2(i64_ty, 3);
          LLVMValueRef idx0[2] = {LLVMConstInt(i64_ty, 0, 0), LLVMConstInt(i64_ty, 0, 0)};
          LLVMValueRef idx_fn[2] = {
              LLVMConstInt(i64_ty, 0, 0),
              LLVMConstInt(i64_ty, ei.builtin == expr_builtin_op::error_str_op ? 1 : 2, 0)
          };
          LLVMValueRef reg_i = LLVMBuildLoad2(builder_, i64_ty,
                                              LLVMBuildGEP2(builder_, arr_ty, rt_hooks_global_, idx0, 2, "rh.regp"),
                                              "rh.regi");
          LLVMSetVolatile(reg_i, 1);
          LLVMValueRef fn_i  = LLVMBuildLoad2(builder_, i64_ty,
                                              LLVMBuildGEP2(builder_, arr_ty, rt_hooks_global_, idx_fn, 2, "rh.fnp"),
                                              "rh.fni");
          LLVMSetVolatile(fn_i, 1);
          LLVMValueRef has_fn = LLVMBuildICmp(builder_, LLVMIntNE, fn_i, LLVMConstInt(i64_ty, 0, 0), "rh.ok");
          LLVMValueRef res_slot = create_entry_alloca(ei.type_id, "rh.res");
          LLVMBuildStore(builder_, LLVMConstNull(view_struct_type()), res_slot);

          LLVMBasicBlockRef call_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "rh.call");
          LLVMBasicBlockRef done_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "rh.done");
          LLVMBuildCondBr(builder_, has_fn, call_bb, done_bb);

          LLVMPositionBuilderAtEnd(builder_, call_bb);
          LLVMValueRef reg_p = LLVMBuildIntToPtr(builder_, reg_i, ptr_type(), "rh.reg");
          LLVMValueRef fn_p  = LLVMBuildIntToPtr(builder_, fn_i, ptr_type(), "rh.fn");
          LLVMTypeRef ptypes[2] = {ptr_type(), i32_ty};
          LLVMTypeRef fty = LLVMFunctionType(view_struct_type(), ptypes, 2, 0);
          LLVMValueRef cargs[2] = {reg_p, ev};
          LLVMValueRef rv = LLVMBuildCall2(builder_, fty, fn_p, cargs, 2, "rh.v");
          LLVMBuildStore(builder_, rv, res_slot);
          LLVMBuildBr(builder_, done_bb);

          LLVMPositionBuilderAtEnd(builder_, done_bb);
          return LLVMBuildLoad2(builder_, view_struct_type(), res_slot, "rh.out");
        }
        if (ei.builtin == expr_builtin_op::enum_name_op) {
          LLVMValueRef ev = emit_expr(e->elems[0].get());
          if (!ev) return nullptr;
          const auto &et = sema_.types[ei.enum_tid];
          LLVMTypeRef ety = llvm_types_[ei.enum_tid];
          sem_type_kind uk = sema_.types[et.underlying_tid].kind;
          LLVMValueRef res_slot = create_entry_alloca(ei.type_id, "ename.res");
          LLVMBasicBlockRef def_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "ename.def");
          LLVMBasicBlockRef done_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "ename.done");
          std::set<int64_t> seen_vals;
          unsigned ncases = 0;
          for (const auto &v : et.enum_variants) {
            if (!v.is_composite_mask) ++ncases;
          }
          LLVMValueRef sw = LLVMBuildSwitch(builder_, ev, def_bb, ncases);
          for (const auto &v : et.enum_variants) {
            if (v.is_composite_mask) continue;
            if (!seen_vals.insert(v.value).second) continue;
            LLVMBasicBlockRef cbb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "ename.c");
            LLVMAddCase(sw, LLVMConstInt(ety, static_cast<unsigned long long>(v.value),
                                         is_signed_int(uk) ? 1 : 0), cbb);
            LLVMPositionBuilderAtEnd(builder_, cbb);
            LLVMBuildStore(builder_, emit_str_lit_view(v.name), res_slot);
            LLVMBuildBr(builder_, done_bb);
          }
          LLVMPositionBuilderAtEnd(builder_, def_bb);
          LLVMBuildStore(builder_, emit_str_lit_view(""), res_slot);
          LLVMBuildBr(builder_, done_bb);
          LLVMPositionBuilderAtEnd(builder_, done_bb);
          return LLVMBuildLoad2(builder_, llvm_types_[ei.type_id], res_slot, "ename.out");
        }
        if (ei.builtin == expr_builtin_op::enum_from_name_op) {
          LLVMValueRef sv = emit_expr(e->elems[1].get());
          if (!sv) return nullptr;
          const auto &et = sema_.types[ei.enum_tid];
          LLVMTypeRef ety = llvm_types_[ei.enum_tid];
          sem_type_kind uk = sema_.types[et.underlying_tid].kind;
          const auto &vt = sema_.types[ei.type_id];
          uint32_t err_tid = vt.variant_alts[1];
          LLVMValueRef res_slot = create_entry_alloca(ei.type_id, "efrom.res");
          LLVMBasicBlockRef done_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "efrom.done");
          for (const auto &v : et.enum_variants) {
            if (v.is_composite_mask) continue;
            LLVMValueRef lit = emit_str_lit_view(v.name);
            LLVMValueRef eq = emit_view_u8_eq(sv, lit);
            LLVMBasicBlockRef hit_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "efrom.hit");
            LLVMBasicBlockRef next_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "efrom.next");
            LLVMBuildCondBr(builder_, eq, hit_bb, next_bb);
            LLVMPositionBuilderAtEnd(builder_, hit_bb);
            LLVMValueRef ev = LLVMConstInt(ety, static_cast<unsigned long long>(v.value),
                                           is_signed_int(uk) ? 1 : 0);
            LLVMBuildStore(builder_, maybe_wrap_variant(ev, ei.enum_tid, ei.type_id), res_slot);
            LLVMBuildBr(builder_, done_bb);
            LLVMPositionBuilderAtEnd(builder_, next_bb);
          }
          LLVMValueRef err_code = LLVMBuildLoad2(builder_, LLVMInt32TypeInContext(ctx_),
                                                 err_globals_.at(ei.resolved_symbol), "efrom.err");
          LLVMBuildStore(builder_, maybe_wrap_variant(err_code, err_tid, ei.type_id), res_slot);
          LLVMBuildBr(builder_, done_bb);
          LLVMPositionBuilderAtEnd(builder_, done_bb);
          return LLVMBuildLoad2(builder_, llvm_types_[ei.type_id], res_slot, "efrom.out");
        }
        if (ei.builtin == expr_builtin_op::construct_op) {
          uint32_t ttid = ei.target_elem_tid;
          const auto &tt = sema_.types[ttid];
          LLVMValueRef buf = emit_expr(e->elems[1].get());
          if (!buf) return nullptr;
          LLVMValueRef ptr_v = LLVMBuildExtractValue(builder_, buf, 0, "cst.ptr");
          LLVMValueRef len_v = LLVMBuildExtractValue(builder_, buf, 1, "cst.len");
          LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx_);
          LLVMValueRef addr_i = LLVMBuildPtrToInt(builder_, ptr_v, i64_ty, "cst.addr");
          uint64_t align_mask = (tt.align > 1) ? static_cast<uint64_t>(tt.align - 1u) : 0u;
          LLVMValueRef c_sz = LLVMBuildICmp(builder_, LLVMIntUGE, len_v, LLVMConstInt(i64_ty, tt.size, 0), "cst.csz");
          LLVMValueRef c_al = LLVMBuildICmp(builder_, LLVMIntEQ,
                                            LLVMBuildAnd(builder_, addr_i, LLVMConstInt(i64_ty, align_mask, 0), "cst.rem"),
                                            LLVMConstInt(i64_ty, 0, 0), "cst.cal");
          LLVMValueRef ok_c = LLVMBuildAnd(builder_, c_sz, c_al, "cst.c12");
          if (tt.size > 0) {
            LLVMValueRef c_nn = LLVMBuildICmp(builder_, LLVMIntNE, addr_i, LLVMConstInt(i64_ty, 0, 0), "cst.nn");
            ok_c = LLVMBuildAnd(builder_, ok_c, c_nn, "cst.ok");
          }
          LLVMBasicBlockRef fail_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "cst.trap");
          LLVMBasicBlockRef ok_bb   = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "cst.cont");
          LLVMBuildCondBr(builder_, ok_c, ok_bb, fail_bb);
          LLVMPositionBuilderAtEnd(builder_, fail_bb);
          emit_runtime_trap("construct");
          LLVMPositionBuilderAtEnd(builder_, ok_bb);

          if (ei.ctor_returns_error) {
            uint32_t vtid = cur_einfo_->at(e->elems[2].get()).type_id;
            LLVMValueRef vval = emit_expr(e->elems[2].get());
            if (!vval) return nullptr;
            LLVMValueRef vslot = create_entry_alloca(vtid, "cst.vres");
            LLVMBuildStore(builder_, vval, vslot);
            LLVMValueRef vtag = emit_variant_read_tag(vslot, vtid);
            LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx_);
            LLVMValueRef is_ok = LLVMBuildICmp(builder_, LLVMIntEQ, vtag, LLVMConstInt(i32_ty, 0, 0), "cst.isok");
            LLVMValueRef err_out = create_entry_alloca_type(i32_ty, "cst.errout");
            LLVMBasicBlockRef w_ok  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "cst.wok");
            LLVMBasicBlockRef w_err = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "cst.werr");
            LLVMBasicBlockRef w_end = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "cst.wend");
            LLVMBuildCondBr(builder_, is_ok, w_ok, w_err);
            LLVMPositionBuilderAtEnd(builder_, w_ok);
            if (tt.kind != sem_type_kind::unit && tt.size > 0) {
              LLVMValueRef pay = emit_variant_extract_payload(vslot, vtid, ttid);
              LLVMBuildStore(builder_, pay, ptr_v);
            }
            LLVMBuildStore(builder_, LLVMConstInt(i32_ty, 0, 0), err_out);
            LLVMBuildBr(builder_, w_end);
            LLVMPositionBuilderAtEnd(builder_, w_err);
            uint32_t err_tid = sema_.types[vtid].variant_alts[1];
            LLVMValueRef ecode = emit_variant_extract_payload(vslot, vtid, err_tid);
            LLVMBuildStore(builder_, ecode, err_out);
            LLVMBuildBr(builder_, w_end);
            LLVMPositionBuilderAtEnd(builder_, w_end);
            return LLVMBuildLoad2(builder_, i32_ty, err_out, "cst.err");
          }
          if (tt.kind != sem_type_kind::unit && tt.size > 0) {
            LLVMValueRef init_v = emit_expr_coerced(e->elems[2].get(), ttid);
            if (!init_v) return nullptr;
            LLVMBuildStore(builder_, init_v, ptr_v);
          }
          return nullptr;
        }
        if (ei.builtin == expr_builtin_op::destroy_op) {
          uint32_t ttid = ei.target_elem_tid;
          const auto &tt = sema_.types[ttid];
          LLVMValueRef buf = emit_expr(e->elems[1].get());
          if (!buf) return nullptr;
          LLVMValueRef ptr_v = LLVMBuildExtractValue(builder_, buf, 0, "dst.ptr");
          LLVMValueRef len_v = LLVMBuildExtractValue(builder_, buf, 1, "dst.len");
          LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx_);
          LLVMValueRef addr_i = LLVMBuildPtrToInt(builder_, ptr_v, i64_ty, "dst.addr");
          uint64_t align_mask = (tt.align > 1) ? static_cast<uint64_t>(tt.align - 1u) : 0u;
          LLVMValueRef c_sz = LLVMBuildICmp(builder_, LLVMIntUGE, len_v, LLVMConstInt(i64_ty, tt.size, 0), "dst.csz");
          LLVMValueRef c_al = LLVMBuildICmp(builder_, LLVMIntEQ,
                                            LLVMBuildAnd(builder_, addr_i, LLVMConstInt(i64_ty, align_mask, 0), "dst.rem"),
                                            LLVMConstInt(i64_ty, 0, 0), "dst.cal");
          LLVMValueRef ok_c = LLVMBuildAnd(builder_, c_sz, c_al, "dst.c12");
          if (tt.size > 0) {
            LLVMValueRef c_nn = LLVMBuildICmp(builder_, LLVMIntNE, addr_i, LLVMConstInt(i64_ty, 0, 0), "dst.nn");
            ok_c = LLVMBuildAnd(builder_, ok_c, c_nn, "dst.ok");
          }
          LLVMBasicBlockRef fail_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "dst.trap");
          LLVMBasicBlockRef ok_bb   = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "dst.cont");
          LLVMBuildCondBr(builder_, ok_c, ok_bb, fail_bb);
          LLVMPositionBuilderAtEnd(builder_, fail_bb);
          emit_runtime_trap("destroy");
          LLVMPositionBuilderAtEnd(builder_, ok_bb);

          if (ei.ctor_returns_error) {
            LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx_);
            LLVMValueRef eslot = create_entry_alloca_type(i32_ty, "dst.eslot");
            LLVMBuildStore(builder_, LLVMConstInt(i32_ty, 0, 0), eslot);
            emit_drop_in_place(ptr_v, ttid, eslot);
            return LLVMBuildLoad2(builder_, i32_ty, eslot, "dst.err");
          }
          if (tt.needs_drop) {
            emit_drop_in_place(ptr_v, ttid, nullptr);
          }
          return nullptr;
        }
        if (ei.builtin == expr_builtin_op::view_as_op || ei.builtin == expr_builtin_op::view_as_mut_op) {
          uint32_t ttid = ei.target_elem_tid;
          const auto &tt = sema_.types[ttid];
          LLVMValueRef buf = emit_expr(e->elems[1].get());
          if (!buf) return nullptr;
          LLVMValueRef ptr_v = LLVMBuildExtractValue(builder_, buf, 0, "vas.ptr");
          LLVMValueRef len_v = LLVMBuildExtractValue(builder_, buf, 1, "vas.len");
          LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx_);
          LLVMValueRef addr_i = LLVMBuildPtrToInt(builder_, ptr_v, i64_ty, "vas.addr");
          uint64_t align_mask = (tt.align > 1) ? static_cast<uint64_t>(tt.align - 1u) : 0u;
          LLVMValueRef sz_c = LLVMConstInt(i64_ty, tt.size, 0);
          LLVMValueRef c_rem = LLVMBuildICmp(builder_, LLVMIntEQ,
                                             LLVMBuildURem(builder_, len_v, sz_c, "vas.mod"),
                                             LLVMConstInt(i64_ty, 0, 0), "vas.crem");
          LLVMValueRef c_lz = LLVMBuildICmp(builder_, LLVMIntEQ, len_v, LLVMConstInt(i64_ty, 0, 0), "vas.lz");
          LLVMValueRef c_nn = LLVMBuildICmp(builder_, LLVMIntNE, addr_i, LLVMConstInt(i64_ty, 0, 0), "vas.nn");
          LLVMValueRef c_al = LLVMBuildICmp(builder_, LLVMIntEQ,
                                            LLVMBuildAnd(builder_, addr_i, LLVMConstInt(i64_ty, align_mask, 0), "vas.am"),
                                            LLVMConstInt(i64_ty, 0, 0), "vas.cal");
          LLVMValueRef c_ptr_ok = LLVMBuildOr(builder_, c_lz, LLVMBuildAnd(builder_, c_nn, c_al, "vas.na"), "vas.pok");
          LLVMValueRef ok_c = LLVMBuildAnd(builder_, c_rem, c_ptr_ok, "vas.ok");
          LLVMBasicBlockRef fail_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "vas.trap");
          LLVMBasicBlockRef ok_bb   = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "vas.cont");
          LLVMBuildCondBr(builder_, ok_c, ok_bb, fail_bb);
          LLVMPositionBuilderAtEnd(builder_, fail_bb);
          emit_runtime_trap("view_as");
          LLVMPositionBuilderAtEnd(builder_, ok_bb);
          LLVMValueRef count = LLVMBuildUDiv(builder_, len_v, sz_c, "vas.cnt");
          return make_view_value(ptr_v, count);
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

        // Smart pointer built-ins: `.get()`, `.clone()`, `.strong_count()`, `unique(T, init)`, `shared(T, init)`
        if (ei.builtin == expr_builtin_op::smart_get) {
          LLVMValueRef pptr = emit_smart_payload_ptr(e->lhs->lhs.get());
          if (!pptr) return nullptr;
          return LLVMBuildLoad2(builder_, llvm_types_[ei.target_elem_tid], pptr, "sp.get");
        }
        if (ei.builtin == expr_builtin_op::shared_clone) {
          uint32_t stid = cur_einfo_->at(e->lhs->lhs.get()).type_id;
          LLVMValueRef sval = emit_expr(e->lhs->lhs.get());
          if (!sval) return nullptr;
          LLVMValueRef blk = (sema_.types[stid].kind == sem_type_kind::runtime_iface_t)
                                 ? LLVMBuildExtractValue(builder_, sval, 0, "rs.blk")
                                 : sval;
          LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx_);
          LLVMValueRef rmw = LLVMBuildAtomicRMW(builder_, LLVMAtomicRMWBinOpAdd, blk,
                                                LLVMConstInt(i64_ty, 1, 0),
                                                LLVMAtomicOrderingMonotonic, 0);
          LLVMSetAlignment(rmw, 8);
          return sval;
        }
        if (ei.builtin == expr_builtin_op::shared_strong_count) {
          uint32_t stid = cur_einfo_->at(e->lhs->lhs.get()).type_id;
          LLVMValueRef sval = emit_expr(e->lhs->lhs.get());
          if (!sval) return nullptr;
          LLVMValueRef blk = (sema_.types[stid].kind == sem_type_kind::runtime_iface_t)
                                 ? LLVMBuildExtractValue(builder_, sval, 0, "rs.blk")
                                 : sval;
          LLVMValueRef ld = LLVMBuildLoad2(builder_, LLVMInt64TypeInContext(ctx_), blk, "s.cnt");
          LLVMSetAlignment(ld, 8);
          LLVMSetOrdering(ld, LLVMAtomicOrderingAcquire);
          return ld;
        }
        if (ei.builtin == expr_builtin_op::make_unique || ei.builtin == expr_builtin_op::make_shared) {
          bool is_u = (ei.builtin == expr_builtin_op::make_unique);
          uint32_t elem_tid = ei.target_elem_tid;
          const auto &et = sema_.types[elem_tid];
          const auto &ret_vt = sema_.types[ei.type_id];
          uint32_t owner_tid = ret_vt.variant_alts[0];
          uint32_t err_tid   = ret_vt.variant_alts[1];

          LLVMValueRef init_val = (et.kind != sem_type_kind::unit)
                                      ? emit_expr_coerced(e->elems[1].get(), elem_tid)
                                      : nullptr;
          if (!init_val && et.kind != sem_type_kind::unit) return nullptr;

          uint64_t alloc_sz = 0, alloc_al = 0;
          uint32_t uw_hdr_off = 0, sw_ctx_off = 0;
          if (is_u) {
            uint32_t eal = et.align ? et.align : 1u;
            uint32_t hdr_align = (eal > 8u) ? eal : 8u;
            uw_hdr_off = ei.uses_with_alloc ? round_up_u32(16u, hdr_align)
                                            : round_up_u32(8u, hdr_align);
            alloc_sz = round_up_u32(uw_hdr_off + (et.size ? et.size : 1u), hdr_align);
            alloc_al = hdr_align;
          } else {
            uint32_t base_blk_sz = sema_.types[owner_tid].shared_block_size;
            uint32_t blk_al = sema_.types[owner_tid].shared_block_align;
            if (ei.uses_with_alloc) {
              sw_ctx_off = round_up_u32(base_blk_sz, 8u);
              alloc_sz = round_up_u32(sw_ctx_off + 8u, blk_al);
              alloc_al = blk_al;
            } else {
              alloc_sz = base_blk_sz;
              alloc_al = blk_al;
            }
          }

          LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx_);
          LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx_);
          uint32_t alloc_ret_tid = ei.uses_with_alloc ? ei.with_alloc_ret_tid : sema_.alloc_ret_tid;
          LLVMValueRef a_res = nullptr;
          if (ei.uses_with_alloc) {
            LLVMValueRef a_args[3] = {
                with_alloc_ptrs_.back(),
                LLVMConstInt(i64_ty, alloc_sz, 0),
                LLVMConstInt(i64_ty, alloc_al, 0)
            };
            a_res = LLVMBuildCall2(builder_, fn_types_.at(ei.with_alloc_fn_sym),
                                   fn_vals_.at(ei.with_alloc_fn_sym), a_args, 3, "alloc.res");
          } else {
            LLVMValueRef a_args[2] = {LLVMConstInt(i64_ty, alloc_sz, 0), LLVMConstInt(i64_ty, alloc_al, 0)};
            a_res = LLVMBuildCall2(builder_, fn_types_.at(sema_.alloc_fn_sym),
                                   fn_vals_.at(sema_.alloc_fn_sym), a_args, 2, "alloc.res");
          }
          LLVMValueRef a_slot = create_entry_alloca(alloc_ret_tid, "alloc.slot");
          LLVMBuildStore(builder_, a_res, a_slot);

          const auto &avt = sema_.types[alloc_ret_tid];
          uint32_t ptr_alt = 0, err_alt = 1;
          for (uint32_t a = 0; a < avt.variant_alts.size(); ++a) {
            if (sema_.types[avt.variant_alts[a]].kind == sem_type_kind::pointer) ptr_alt = a;
            if (sema_.types[avt.variant_alts[a]].kind == sem_type_kind::error_t) err_alt = a;
          }

          LLVMValueRef atag = emit_variant_read_tag(a_slot, alloc_ret_tid);
          LLVMValueRef is_ok = LLVMBuildICmp(builder_, LLVMIntEQ, atag,
                                             LLVMConstInt(i32_ty, ptr_alt, 0), "alloc.ok");
          LLVMValueRef res_slot = create_entry_alloca(ei.type_id, "mk.res");

          LLVMBasicBlockRef ok_bb   = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "mk.ok");
          LLVMBasicBlockRef oom_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "mk.oom");
          LLVMBasicBlockRef done_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "mk.done");
          LLVMBuildCondBr(builder_, is_ok, ok_bb, oom_bb);

          LLVMPositionBuilderAtEnd(builder_, ok_bb);
          LLVMValueRef raw_ptr = emit_variant_extract_payload(a_slot, alloc_ret_tid,
                                                              avt.variant_alts[ptr_alt]);
          if (is_u) {
            LLVMValueRef off_v = LLVMConstInt(i64_ty, uw_hdr_off, 0);
            LLVMValueRef data_ptr = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), raw_ptr, &off_v, 1, "u.data");
            LLVMValueRef del_fn = nullptr;
            if (ei.uses_with_alloc) {
              LLVMBuildStore(builder_, with_alloc_ptrs_.back(), raw_ptr);
              del_fn = get_or_emit_unique_with_deleter(ei.with_alloc_tid, ei.with_free_fn_sym, elem_tid);
            } else {
              del_fn = get_or_emit_unique_deleter(elem_tid);
            }
            // Store deleter right before payload at *(data_ptr - 8) so 16B `unique runtime I` can drop uniformly
            LLVMValueRef neg8 = LLVMConstInt(i64_ty, static_cast<unsigned long long>(-8LL), 1);
            LLVMValueRef del_hdr = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), data_ptr, &neg8, 1, "u.dhdr");
            LLVMBuildStore(builder_, del_fn, del_hdr);
            if (et.kind != sem_type_kind::unit) {
              LLVMBuildStore(builder_, init_val, data_ptr);
            }
            LLVMValueRef uval = LLVMGetUndef(unique_struct_type());
            uval = LLVMBuildInsertValue(builder_, uval, data_ptr, 0, "u.p");
            uval = LLVMBuildInsertValue(builder_, uval, del_fn, 1, "u.d");
            LLVMValueRef wrapped = maybe_wrap_variant(uval, owner_tid, ei.type_id);
            LLVMBuildStore(builder_, wrapped, res_slot);
          } else {
            // [strong_count : u64 (0) | deleter : ptr (8) | pad | T (shared_payload_off) | (optional ctx_ptr)]
            LLVMBuildStore(builder_, LLVMConstInt(i64_ty, 1, 0), raw_ptr);
            LLVMValueRef off8 = LLVMConstInt(i64_ty, 8, 0);
            LLVMValueRef del_slot = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), raw_ptr, &off8, 1, "s.dslot");
            LLVMValueRef del_fn = ei.uses_with_alloc
                                      ? get_or_emit_shared_with_deleter(ei.with_alloc_tid, ei.with_free_fn_sym, elem_tid)
                                      : get_or_emit_shared_deleter(elem_tid);
            LLVMBuildStore(builder_, del_fn, del_slot);
            if (et.kind != sem_type_kind::unit) {
              LLVMValueRef offp = LLVMConstInt(i64_ty, sema_.types[owner_tid].shared_payload_off, 0);
              LLVMValueRef pay_ptr = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), raw_ptr, &offp, 1, "s.pay");
              LLVMBuildStore(builder_, init_val, pay_ptr);
            }
            if (ei.uses_with_alloc) {
              LLVMValueRef offc = LLVMConstInt(i64_ty, sw_ctx_off, 0);
              LLVMValueRef ctx_slot = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), raw_ptr, &offc, 1, "sw.cslot");
              LLVMBuildStore(builder_, with_alloc_ptrs_.back(), ctx_slot);
            }
            LLVMValueRef wrapped = maybe_wrap_variant(raw_ptr, owner_tid, ei.type_id);
            LLVMBuildStore(builder_, wrapped, res_slot);
          }
          LLVMBuildBr(builder_, done_bb);

          LLVMPositionBuilderAtEnd(builder_, oom_bb);
          if (et.needs_drop && init_val) {
            LLVMValueRef dtmp = create_entry_alloca(elem_tid, "oom.drop");
            LLVMBuildStore(builder_, init_val, dtmp);
            emit_drop_in_place(dtmp, elem_tid, fn_drop_err_slot_);
          }
          LLVMValueRef err_code = emit_variant_extract_payload(a_slot, alloc_ret_tid,
                                                               avt.variant_alts[err_alt]);
          LLVMValueRef wrapped_err = maybe_wrap_variant(err_code, err_tid, ei.type_id);
          LLVMBuildStore(builder_, wrapped_err, res_slot);
          LLVMBuildBr(builder_, done_bb);

          LLVMPositionBuilderAtEnd(builder_, done_bb);
          return LLVMBuildLoad2(builder_, llvm_types_[ei.type_id], res_slot, "mk.out");
        }

        // Explicit scalar cast `i64(x)` / `f64(x)` / `usize(ptr)` / `pointer(addr)` ...
        if (ei.is_scalar_cast) {
          LLVMValueRef src = emit_expr(e->elems[0].get());
          if (!src) return nullptr;
          uint32_t stid = cur_einfo_->at(e->elems[0].get()).type_id;
          src = maybe_deref_ref(src, stid);
          uint32_t dtid = ei.type_id;
          if (stid == dtid) return src;

          sem_type_kind sk = sema_.types[stid].kind;
          sem_type_kind dk = sema_.types[dtid].kind;
          if (sk == sem_type_kind::enum_t || sk == sem_type_kind::flags_t) {
            sk = sema_.types[sema_.types[stid].underlying_tid].kind;
          }
          if (dk == sem_type_kind::enum_t || dk == sem_type_kind::flags_t) {
            dk = sema_.types[sema_.types[dtid].underlying_tid].kind;
          }
          if (sk == sem_type_kind::c8) sk = sem_type_kind::u8;
          else if (sk == sem_type_kind::c16) sk = sem_type_kind::u16;
          else if (sk == sem_type_kind::c32) sk = sem_type_kind::u32;
          if (dk == sem_type_kind::c8) dk = sem_type_kind::u8;
          else if (dk == sem_type_kind::c16) dk = sem_type_kind::u16;
          else if (dk == sem_type_kind::c32) dk = sem_type_kind::u32;
          LLVMTypeRef dty = llvm_types_[dtid];

          if (sk == sem_type_kind::pointer && is_int_type(dk)) {
            return LLVMBuildPtrToInt(builder_, src, dty, "ptoi");
          }
          if (is_int_type(sk) && dk == sem_type_kind::pointer) {
            return LLVMBuildIntToPtr(builder_, src, dty, "itop");
          }
          if (dk == sem_type_kind::bool_t) {
            if (sk == sem_type_kind::pointer) {
              return LLVMBuildICmp(builder_, LLVMIntNE, src, LLVMConstNull(ptr_type()), "ptob");
            }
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

        // Raw 8-byte `fn_ptr(P...) : R` indirect call (inside `unsafe`)
        if (ei.is_fn_ptr_call) {
          LLVMValueRef fn_p = emit_expr(e->lhs.get());
          if (!fn_p) return nullptr;
          uint32_t fn_p_tid = cur_einfo_->at(e->lhs.get()).type_id;
          fn_p = maybe_deref_ref(fn_p, fn_p_tid);
          const auto &fpt = sema_.types[ei.target_elem_tid];
          std::vector<LLVMTypeRef> ptypes;
          std::vector<LLVMValueRef> cargs;
          std::vector<std::pair<LLVMValueRef, uint32_t>> temp_drops;
          for (size_t i = 0; i < fpt.fn_ptr_params.size(); ++i) {
            uint32_t pt = fpt.fn_ptr_params[i];
            bool by_ptr = (i < ei.runtime_arg_is_mut.size()) && ei.runtime_arg_is_mut[i];
            ptypes.push_back(by_ptr ? ptr_type() : llvm_types_[pt]);
            if (by_ptr) {
              uint32_t ltid = 0;
              LLVMValueRef aptr = emit_lvalue_ptr(e->elems[i].get(), ltid);
              if (!aptr || ltid != pt) {
                LLVMValueRef av = emit_expr_coerced(e->elems[i].get(), pt);
                if (!av) return nullptr;
                aptr = create_entry_alloca(pt, "fp.arg");
                LLVMBuildStore(builder_, av, aptr);
                if (sema_.types[pt].needs_drop) temp_drops.push_back({aptr, pt});
              }
              cargs.push_back(aptr);
            } else {
              LLVMValueRef av = emit_expr_coerced(e->elems[i].get(), pt);
              if (!av) return nullptr;
              cargs.push_back(av);
            }
          }
          abi_slot_desc rabi = compute_std_ret_abi(fpt.fn_ptr_ret);
          LLVMTypeRef fty = LLVMFunctionType(abi_ret_llvm_type(rabi),
                                             ptypes.empty() ? nullptr : ptypes.data(),
                                             static_cast<unsigned>(ptypes.size()), 0);
          const char *rname = (sema_.types[ei.type_id].kind == sem_type_kind::unit) ? "" : "fpcall";
          LLVMValueRef rv = LLVMBuildCall2(builder_, fty, fn_p,
                                           cargs.empty() ? nullptr : cargs.data(),
                                           static_cast<unsigned>(cargs.size()), rname);
          rv = uncoerce_abi_ret(rv, fpt.fn_ptr_ret, rabi);
          for (size_t i = temp_drops.size(); i > 0; --i) {
            emit_drop_in_place(temp_drops[i - 1].first, temp_drops[i - 1].second, fn_drop_err_slot_);
          }
          return rv;
        }

        // Dynamic method dispatch on `runtime I` / `runtime mut I` / `unique runtime I` / `shared runtime I`
        if (ei.is_runtime_method) {
          const expr *recv_e = ei.is_functor_call ? e->lhs.get() : e->lhs->lhs.get();
          LLVMValueRef dptr = nullptr, wptr = nullptr;
          if (!emit_runtime_data_and_wit(recv_e, dptr, wptr)) return nullptr;
          const auto &ifc = sema_.ifaces[ei.runtime_iface_idx];
          const auto &meth = ifc.methods[ei.field_index];

          std::vector<LLVMValueRef> args;
          std::vector<LLVMTypeRef> ptypes;
          std::vector<std::pair<LLVMValueRef, uint32_t>> temp_drops;
          args.push_back(dptr);
          ptypes.push_back(ptr_type());

          for (size_t k = 0; k < ei.runtime_arg_indices.size(); ++k) {
            uint32_t aidx = ei.runtime_arg_indices[k];
            uint32_t pt = meth.param_types[k];
            bool pass_mut = (k < ei.runtime_arg_is_mut.size()) && ei.runtime_arg_is_mut[k];
            if (pass_mut) {
              ptypes.push_back(ptr_type());
              uint32_t ltid = 0;
              LLVMValueRef aptr = emit_lvalue_ptr(e->elems[aidx].get(), ltid);
              if (!aptr) {
                LLVMValueRef av = emit_expr_coerced(e->elems[aidx].get(), pt);
                if (!av) return nullptr;
                aptr = create_entry_alloca(pt, "tmp_rt_arg");
                LLVMBuildStore(builder_, av, aptr);
                if (sema_.types[pt].needs_drop) temp_drops.push_back({aptr, pt});
              }
              args.push_back(aptr);
            } else {
              ptypes.push_back(llvm_types_[pt]);
              LLVMValueRef av = emit_expr_coerced(e->elems[aidx].get(), pt);
              if (!av) return nullptr;
              args.push_back(av);
            }
          }

          LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx_);
          LLVMValueRef off24 = LLVMConstInt(i64_ty, 24u, 0);
          LLVMValueRef moff_p = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), wptr, &off24, 1, "rm.moff.p");
          LLVMValueRef m_base = LLVMBuildLoad2(builder_, i64_ty, moff_p, "rm.mbase");
          LLVMValueRef m_pos = LLVMBuildAdd(builder_, m_base, LLVMConstInt(i64_ty, 8u * ei.field_index, 0), "rm.pos");
          LLVMValueRef m_slot = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), wptr, &m_pos, 1, "rm.slot");
          LLVMValueRef fn_ptr = LLVMBuildLoad2(builder_, ptr_type(), m_slot, "rm.fn");
          abi_slot_desc rabi = compute_std_ret_abi(meth.ret_type);
          LLVMTypeRef fty = LLVMFunctionType(abi_ret_llvm_type(rabi),
                                             ptypes.data(), static_cast<unsigned>(ptypes.size()), 0);
          const char *res_name = (sema_.types[ei.type_id].kind == sem_type_kind::unit) ? "" : "rcall";
          LLVMValueRef call_ret = LLVMBuildCall2(builder_, fty, fn_ptr,
                                                 args.data(), static_cast<unsigned>(args.size()), res_name);
          call_ret = uncoerce_abi_ret(call_ret, meth.ret_type, rabi);
          for (size_t i = temp_drops.size(); i > 0; --i) {
            emit_drop_in_place(temp_drops[i - 1].first, temp_drops[i - 1].second, fn_drop_err_slot_);
          }
          return call_ret;
        }

        // Compile-time no-op intrinsic (e.g. ta::static_assert)
        if (ei.resolved_symbol.empty() && !ei.is_scalar_cast && !ei.is_runtime_method &&
            ei.builtin == expr_builtin_op::none) {
          return nullptr;
        }

        // Method or free function call (uses runtime_arg_indices to omit `type`/`const` args!)
        std::vector<LLVMValueRef> args;
        std::vector<std::pair<LLVMValueRef, uint32_t>> temp_drops;
        if (ei.is_method_call) {
          const expr *recv_e = ei.is_functor_call ? e->lhs.get() : e->lhs->lhs.get();
          if (ei.is_smart_deref) {
            LLVMValueRef pptr = emit_smart_payload_ptr(recv_e);
            if (!pptr) return nullptr;
            args.push_back(pptr);
          } else {
            uint32_t otid = 0;
            LLVMValueRef optr = emit_lvalue_ptr(recv_e, otid);
            if (!optr) {
              // Rvalue receiver: spill into temp alloca and drop after call if needed
              LLVMValueRef oval = emit_expr(recv_e);
              otid = cur_einfo_->at(recv_e).type_id;
              optr = create_entry_alloca(otid, "tmp_this");
              LLVMBuildStore(builder_, oval, optr);
              if (sema_.types[otid].needs_drop) temp_drops.push_back({optr, otid});
            }
            args.push_back(optr);
          }
        }
        const sem_fn *callee_sem = fn_by_sym_.count(ei.resolved_symbol) ? fn_by_sym_.at(ei.resolved_symbol) : nullptr;
        size_t p_offset = ei.is_method_call ? 1u : 0u;
        if (!ei.call_args.empty()) {
          struct spread_eval_entry {
            uint32_t tup_tid = 0;
            LLVMValueRef lval_ptr = nullptr;
            LLVMValueRef rval = nullptr;
          };
          std::unordered_map<uint32_t, spread_eval_entry> spread_cache;
          auto get_spread_entry = [&](uint32_t elem_idx) -> spread_eval_entry * {
            auto it = spread_cache.find(elem_idx);
            if (it != spread_cache.end()) return &it->second;
            const expr *tup_e = e->elems[elem_idx]->lhs.get();
            spread_eval_entry ent{};
            ent.tup_tid = cur_einfo_->at(tup_e).type_id;
            uint32_t ltid = 0;
            ent.lval_ptr = emit_lvalue_ptr(tup_e, ltid);
            if (!ent.lval_ptr) {
              ent.rval = emit_expr(tup_e);
              if (!ent.rval) return nullptr;
              if (sema_.types[ent.tup_tid].needs_drop) {
                ent.lval_ptr = create_entry_alloca(ent.tup_tid, "tmp_spread");
                LLVMBuildStore(builder_, ent.rval, ent.lval_ptr);
                temp_drops.push_back({ent.lval_ptr, ent.tup_tid});
              }
            }
            auto [ins_it, _] = spread_cache.emplace(elem_idx, ent);
            return &ins_it->second;
          };

          auto emit_spread_field_val = [&](const call_arg_source &ca, uint32_t exp_pt, bool by_ptr) -> LLVMValueRef {
            auto *ent = get_spread_entry(ca.elem_idx);
            if (!ent) return nullptr;
            uint32_t ftid = sema_.types[ent->tup_tid].fields[ca.spread_field].type_id;
            if (by_ptr) {
              if (ent->lval_ptr && ftid == exp_pt) {
                return LLVMBuildStructGEP2(builder_, llvm_types_[ent->tup_tid], ent->lval_ptr,
                                           ca.spread_field, "sp.p");
              }
              LLVMValueRef fv = nullptr;
              if (ent->lval_ptr) {
                LLVMValueRef fp = LLVMBuildStructGEP2(builder_, llvm_types_[ent->tup_tid], ent->lval_ptr,
                                                      ca.spread_field, "sp.p");
                fv = emit_load_or_copy(fp, ftid);
              } else {
                fv = LLVMBuildExtractValue(builder_, ent->rval, ca.spread_field, "sp.v");
              }
              if (!fv) return nullptr;
              uint32_t cur_tid = ftid;
              if (sema_.types[cur_tid].kind == sem_type_kind::ref_t && sema_.types[exp_pt].kind != sem_type_kind::ref_t) {
                fv = maybe_deref_ref(fv, cur_tid);
                cur_tid = sema_.types[cur_tid].elem_type_id;
              }
              fv = maybe_wrap_variant(fv, cur_tid, exp_pt);
              LLVMValueRef tmp = create_entry_alloca(exp_pt, "tmp_sp_arg");
              LLVMBuildStore(builder_, fv, tmp);
              if (sema_.types[exp_pt].needs_drop) temp_drops.push_back({tmp, exp_pt});
              return tmp;
            }
            LLVMValueRef fv = nullptr;
            if (ent->lval_ptr) {
              LLVMValueRef fp = LLVMBuildStructGEP2(builder_, llvm_types_[ent->tup_tid], ent->lval_ptr,
                                                    ca.spread_field, "sp.p");
              fv = emit_load_or_copy(fp, ftid);
            } else {
              fv = LLVMBuildExtractValue(builder_, ent->rval, ca.spread_field, "sp.v");
            }
            if (!fv) return nullptr;
            uint32_t cur_tid = ftid;
            if (sema_.types[cur_tid].kind == sem_type_kind::ref_t && sema_.types[exp_pt].kind != sem_type_kind::ref_t) {
              fv = maybe_deref_ref(fv, cur_tid);
              cur_tid = sema_.types[cur_tid].elem_type_id;
            }
            return maybe_wrap_variant(fv, cur_tid, exp_pt);
          };

          for (size_t k = 0; k < ei.call_args.size(); ++k) {
            const auto &ca = ei.call_args[k];
            uint32_t exp_pt = (callee_sem && (p_offset + k) < callee_sem->params.size())
                                  ? callee_sem->params[p_offset + k].type_id
                                  : ca.field_tid;
            if (ca.kind == call_arg_source::kind_t::va_pack) {
              const auto &vtup = sema_.types[ei.va_tuple_tid];
              LLVMValueRef pack = ei.va_pack_elems.empty()
                                      ? LLVMConstNull(llvm_types_[ei.va_tuple_tid])
                                      : LLVMGetUndef(llvm_types_[ei.va_tuple_tid]);
              for (uint32_t j = 0; j < ei.va_pack_elems.size(); ++j) {
                const auto &ve = ei.va_pack_elems[j];
                uint32_t vftid = vtup.fields[j].type_id;
                LLVMValueRef vv = nullptr;
                if (ve.kind == call_arg_source::kind_t::spread_field) {
                  vv = emit_spread_field_val(ve, vftid, false);
                } else {
                  vv = emit_expr_coerced(e->elems[ve.elem_idx].get(), vftid);
                }
                if (!vv) return nullptr;
                pack = LLVMBuildInsertValue(builder_, pack, vv, j, "va.ins");
              }
              args.push_back(pack);
              continue;
            }
            if (ca.kind == call_arg_source::kind_t::spread_field) {
              LLVMValueRef av = emit_spread_field_val(ca, exp_pt, ca.by_ptr);
              if (!av) return nullptr;
              args.push_back(av);
              continue;
            }
            const expr *src_e = (ca.kind == call_arg_source::kind_t::default_arg)
                                    ? ca.def_expr
                                    : e->elems[ca.elem_idx].get();
            const auto *saved_einfo = cur_einfo_;
            if (ca.kind == call_arg_source::kind_t::default_arg) {
              auto ceit = sema_.fn_expr_info.find(ei.resolved_symbol);
              if (ceit != sema_.fn_expr_info.end() && ceit->second.count(ca.def_expr)) {
                cur_einfo_ = &ceit->second;
              }
            }
            if (ca.by_ptr) {
              uint32_t ltid = 0;
              LLVMValueRef aptr = (ca.kind == call_arg_source::kind_t::expr_arg)
                                      ? emit_lvalue_ptr(src_e, ltid)
                                      : nullptr;
              if (!aptr || ltid != exp_pt) {
                LLVMValueRef av = emit_expr_coerced(src_e, exp_pt);
                cur_einfo_ = saved_einfo;
                if (!av) return nullptr;
                aptr = create_entry_alloca(exp_pt, "tmp_arg");
                LLVMBuildStore(builder_, av, aptr);
                if (sema_.types[exp_pt].needs_drop) temp_drops.push_back({aptr, exp_pt});
              } else {
                cur_einfo_ = saved_einfo;
              }
              args.push_back(aptr);
            } else {
              LLVMValueRef av = emit_expr_coerced(src_e, exp_pt);
              cur_einfo_ = saved_einfo;
              if (!av) return nullptr;
              args.push_back(av);
            }
          }
          // Ensure any 0-field spread expressions still execute once
          for (uint32_t idx = 0; idx < e->elems.size(); ++idx) {
            if (e->elems[idx]->kind == expr_kind::spread && !spread_cache.count(idx)) {
              if (!get_spread_entry(idx)) return nullptr;
            }
          }
        } else {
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
            uint32_t exp_pt = (callee_sem && (p_offset + k) < callee_sem->params.size())
                                  ? callee_sem->params[p_offset + k].type_id
                                  : cur_einfo_->at(e->elems[aidx].get()).type_id;
            if (pass_mut) {
              uint32_t ltid = 0;
              LLVMValueRef aptr = emit_lvalue_ptr(e->elems[aidx].get(), ltid);
              if (!aptr || ltid != exp_pt) {
                // Rvalue or coerced value passed to immutable borrow parameter: spill to temp alloca & drop after call
                LLVMValueRef av = emit_expr_coerced(e->elems[aidx].get(), exp_pt);
                if (!av) return nullptr;
                aptr = create_entry_alloca(exp_pt, "tmp_arg");
                LLVMBuildStore(builder_, av, aptr);
                if (sema_.types[exp_pt].needs_drop) temp_drops.push_back({aptr, exp_pt});
              }
              args.push_back(aptr);
            } else {
              LLVMValueRef av = emit_expr_coerced(e->elems[aidx].get(), exp_pt);
              if (!av) return nullptr;
              args.push_back(av);
            }
          }
        }

        LLVMValueRef callee = fn_vals_.at(ei.resolved_symbol);
        LLVMTypeRef fty = fn_types_.at(ei.resolved_symbol);
        const auto &cabi = fn_abis_.at(ei.resolved_symbol);
        std::vector<LLVMValueRef> lowered_args;
        std::vector<std::pair<unsigned, uint32_t>> byval_sites;
        LLVMValueRef sret_slot = nullptr;
        if (cabi.ret.mode == abi_slot_desc::mode_t::indirect_sret) {
          sret_slot = create_entry_alloca(ei.type_id, "sret.tmp");
          lowered_args.push_back(sret_slot);
        }
        for (size_t pi = 0; pi < args.size(); ++pi) {
          if (pi < cabi.params.size()) {
            const auto &pd = cabi.params[pi];
            if (pd.mode == abi_slot_desc::mode_t::ignore) continue;
            if (pd.mode == abi_slot_desc::mode_t::indirect_byval) {
              LLVMValueRef bv_slot = create_entry_alloca(pd.orig_tid, "byval.arg");
              LLVMBuildStore(builder_, args[pi], bv_slot);
              byval_sites.push_back({static_cast<unsigned>(lowered_args.size() + 1u), pd.orig_tid});
              lowered_args.push_back(bv_slot);
              continue;
            }
            if (pd.mode == abi_slot_desc::mode_t::coerced_single ||
                pd.mode == abi_slot_desc::mode_t::coerced_pair) {
              uint32_t sz = sema_.types[pd.orig_tid].size;
              uint32_t al = sema_.types[pd.orig_tid].align ? sema_.types[pd.orig_tid].align : 1u;
              if (al < 8u) al = 8u;
              LLVMValueRef raw = create_entry_alloca_type(
                  LLVMArrayType2(LLVMInt8TypeInContext(ctx_), sz < 16u ? 16u : sz), "abi.arg");
              LLVMSetAlignment(raw, al);
              LLVMBuildStore(builder_, args[pi], raw);
              lowered_args.push_back(LLVMBuildLoad2(builder_, pd.ty0, raw, "abi.a0"));
              if (pd.mode == abi_slot_desc::mode_t::coerced_pair) {
                LLVMValueRef off8 = LLVMConstInt(LLVMInt64TypeInContext(ctx_), 8, 0);
                LLVMValueRef p1 = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), raw, &off8, 1, "abi.ap1");
                lowered_args.push_back(LLVMBuildLoad2(builder_, pd.ty1, p1, "abi.a1"));
              }
              continue;
            }
          }
          lowered_args.push_back(args[pi]);
        }
        bool llvm_ret_void = (cabi.ret.mode == abi_slot_desc::mode_t::indirect_sret) ||
                             (sema_.types[ei.type_id].kind == sem_type_kind::unit) ||
                             (cabi.is_c_abi && sema_.types[ei.type_id].size == 0);
        const char *res_name = llvm_ret_void ? "" : "call";
        LLVMValueRef raw_ret = LLVMBuildCall2(builder_, fty, callee,
                                              lowered_args.empty() ? nullptr : lowered_args.data(),
                                              static_cast<unsigned>(lowered_args.size()), res_name);
        unsigned sret_kind  = LLVMGetEnumAttributeKindForName("sret", 4);
        unsigned byval_kind = LLVMGetEnumAttributeKindForName("byval", 5);
        unsigned align_kind = LLVMGetEnumAttributeKindForName("align", 5);
        if (sret_slot && sret_kind != 0) {
          LLVMAddCallSiteAttribute(raw_ret, 1, LLVMCreateTypeAttribute(ctx_, sret_kind, llvm_types_[ei.type_id]));
          if (align_kind != 0) {
            uint32_t al = sema_.types[ei.type_id].align ? sema_.types[ei.type_id].align : 1u;
            LLVMAddCallSiteAttribute(raw_ret, 1, LLVMCreateEnumAttribute(ctx_, align_kind, al));
          }
        }
        for (const auto &[cidx, btid] : byval_sites) {
          if (byval_kind != 0) {
            LLVMAddCallSiteAttribute(raw_ret, cidx, LLVMCreateTypeAttribute(ctx_, byval_kind, llvm_types_[btid]));
            if (align_kind != 0) {
              uint32_t al = sema_.types[btid].align ? sema_.types[btid].align : 1u;
              LLVMAddCallSiteAttribute(raw_ret, cidx, LLVMCreateEnumAttribute(ctx_, align_kind, al));
            }
          }
        }
        LLVMValueRef call_ret = raw_ret;
        if (sret_slot) {
          call_ret = LLVMBuildLoad2(builder_, llvm_types_[ei.type_id], sret_slot, "sret.ld");
        } else if (cabi.ret.mode == abi_slot_desc::mode_t::coerced_single ||
                   cabi.ret.mode == abi_slot_desc::mode_t::coerced_pair) {
          uint32_t sz = sema_.types[ei.type_id].size;
          uint32_t al = sema_.types[ei.type_id].align ? sema_.types[ei.type_id].align : 1u;
          if (al < 8u) al = 8u;
          LLVMValueRef raw = create_entry_alloca_type(
              LLVMArrayType2(LLVMInt8TypeInContext(ctx_), sz < 16u ? 16u : sz), "abi.cr");
          LLVMSetAlignment(raw, al);
          if (cabi.ret.mode == abi_slot_desc::mode_t::coerced_single) {
            LLVMBuildStore(builder_, raw_ret, raw);
          } else {
            LLVMBuildStore(builder_, LLVMBuildExtractValue(builder_, raw_ret, 0, "abi.cr0"), raw);
            LLVMValueRef off8 = LLVMConstInt(LLVMInt64TypeInContext(ctx_), 8, 0);
            LLVMValueRef p1 = LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), raw, &off8, 1, "abi.crp1");
            LLVMBuildStore(builder_, LLVMBuildExtractValue(builder_, raw_ret, 1, "abi.cr1"), p1);
          }
          call_ret = LLVMBuildLoad2(builder_, llvm_types_[ei.type_id], raw, "abi.cr.ld");
        } else if (cabi.is_c_abi && sema_.types[ei.type_id].size == 0 &&
                   sema_.types[ei.type_id].kind != sem_type_kind::unit) {
          call_ret = LLVMConstNull(llvm_types_[ei.type_id]);
        }
        for (size_t i = temp_drops.size(); i > 0; --i) {
          emit_drop_in_place(temp_drops[i - 1].first, temp_drops[i - 1].second, fn_drop_err_slot_);
        }
        return call_ret;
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
