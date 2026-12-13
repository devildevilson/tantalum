// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

#include "codegen_internal.hpp"
#include "mir/mir.hpp"

#include <cmath>
#include <cstring>
#include <deque>

namespace ta_comp {

namespace {


struct ta_added_section {
  std::string name;
  const uint8_t *data = nullptr;
  size_t len = 0;
};

// Appends non-alloc SHT_PROGBITS sections (.ta.obj, .ta.contract.*) after LLVM's sections, so
// the indices of the emitted sections stay unchanged.
bool append_ta_sections(const std::vector<uint8_t> &in_elf,
                        const std::vector<ta_added_section> &secs,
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
  const Elf64_Shdr old_shstr = shdrs[ehdr.e_shstrndx];
  std::vector<uint8_t> shstrtab(
      in_elf.begin() + static_cast<std::ptrdiff_t>(old_shstr.sh_offset),
      in_elf.begin() + static_cast<std::ptrdiff_t>(old_shstr.sh_offset + old_shstr.sh_size));
  if (shstrtab.empty() || shstrtab.back() != '\0') shstrtab.push_back('\0');

  out_elf = in_elf;
  auto align8 = [&]() {
    while (out_elf.size() % 8 != 0) out_elf.push_back(0);
  };

  for (const auto &sec : secs) {
    align8();
    Elf64_Off sec_off = out_elf.size();
    out_elf.insert(out_elf.end(), sec.data, sec.data + sec.len);

    Elf64_Word name_off = static_cast<Elf64_Word>(shstrtab.size());
    shstrtab.insert(shstrtab.end(), sec.name.begin(), sec.name.end());
    shstrtab.push_back('\0');

    Elf64_Shdr nsh{};
    nsh.sh_name = name_off;
    nsh.sh_type = SHT_PROGBITS;
    nsh.sh_flags = 0;
    nsh.sh_offset = sec_off;
    nsh.sh_size = sec.len;
    nsh.sh_addralign = 8;
    shdrs.push_back(nsh);
  }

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


} // namespace

compile_output llvm_emitter::emit() {
  compile_output out;
  out.module_name = sema_.module_name;
  out.source_only_exports = sema_.source_only_exports;
  out.imports = sema_.library_imports;

  const sem_fn *program_main = nullptr;
  if (opts_.emit_exe_entry) {
    for (const auto &fn : sema_.functions) {
      if (fn.source_name != opts_.exe_entry || !fn.owner_class.empty() ||
          !fn.export_block.empty() || !fn.body ||
          fn.is_extern || fn.is_const_fn || fn.is_fn_thunk) {
        continue;
      }
      if (program_main) {
        out.error = "error: --exe requires a single definition of '" + opts_.exe_entry + "'";
        return out;
      }
      program_main = &fn;
    }
    auto valid_signature = [&] {
      if (!program_main || program_main->is_unsafe || program_main->params.size() != 1) return false;
      const auto &param = program_main->params.front();
      const auto &types = sema_.types;
      const auto &outer = types[param.type_id];
      if (param.is_copy || param.is_move || param.is_this ||
          outer.kind != sem_type_kind::view_t || outer.is_mut_view) return false;
      const auto &inner = types[outer.elem_type_id];
      if (inner.kind != sem_type_kind::view_t || inner.is_mut_view ||
          types[inner.elem_type_id].kind != sem_type_kind::u8) return false;
      const auto &result = types[program_main->ret_type_id];
      return result.kind == sem_type_kind::variant_t && result.variant_alts.size() == 2 &&
             types[result.variant_alts[0]].kind == sem_type_kind::i32 &&
             types[result.variant_alts[1]].kind == sem_type_kind::error_t;
    };
    if (!valid_signature()) {
      out.error = "error: --exe requires fn " + opts_.exe_entry +
                  "(args : view(view(u8))) : variant(i32, error)";
      return out;
    }
  }

  static bool targets_inited = false;
  if (!targets_inited) {
    LLVMInitializeX86TargetInfo();
    LLVMInitializeX86Target();
    LLVMInitializeX86TargetMC();
    LLVMInitializeX86AsmPrinter();
    LLVMInitializeX86AsmParser(); // inline asm of `ta::syscall`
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

  std::unordered_map<uint32_t, const mir::body *> mir_bodies;
  for (const auto &b : mir_.bodies) mir_bodies.emplace(b.fn_index, &b);
  for (uint32_t fi = 0; fi < sema_.functions.size(); ++fi) {
    const auto &sf = sema_.functions[fi];
    if (sf.is_extern || sf.is_const_fn) continue;
    if (sf.is_fn_thunk) {
      emit_fn_thunk(sf);
      continue;
    }
    auto mit = mir_bodies.find(fi);
    if (mit == mir_bodies.end()) {
      cleanup();
      out.error = "internal error: function '" + sf.source_name + "' has no MIR body";
      return out;
    }
    bool ok = emit_mir_body(sf, *mit->second);
    if (!ok) {
      cleanup();
      out.error = err_;
      return out;
    }
    if (sf.is_test) {
      out.tests.push_back({sf.elf_symbol, sf.test_title});
    }
  }
  if (program_main) emit_exe_entry(*program_main);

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

  // An error is the error of the module declaring it: a declared one names its path in this
  // module; one from a module imported from its source names that module and its path there;
  // one from a library imported through its .taexp names the alias it is bound by.
  std::vector<ta_obj_link_id_req_spec_t> err_lids;
  std::deque<std::string> err_keys;
  for (const auto &ed : sema_.errors) {
    ta_obj_link_id_req_spec_t lr{};
    const bool own = !ed.export_block.empty();
    if (!ed.decl_alias.empty()) {
      lr.domain_key = "__ta_err_lib";
      lr.entity_key = err_keys.emplace_back(ed.decl_alias + " " + ed.path).c_str();
    } else if (!ed.decl_module.empty()) {
      lr.domain_key = own ? "__ta_err_src_own" : "__ta_err_src_int";
      lr.entity_key = err_keys.emplace_back(ed.decl_module + " " + ed.path).c_str();
    } else {
      lr.domain_key = own ? "__ta_err_own" : "__ta_err_int";
      lr.entity_key = ed.path.c_str();
    }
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

  // Canonical .taexp contract of every public export block; embedded into the object so the
  // linker can check any .taexp it is given against the code it describes.
  if (!build_exported_taexps(out.exports, out.error)) {
    ta_buf_free(&meta_buf);
    return out;
  }
  std::vector<ta_added_section> added;
  added.push_back({TA_SEC_OBJ, meta_buf.data, meta_buf.len});
  for (const auto &eb : out.exports) {
    added.push_back({std::string(TA_SEC_CONTRACT_PFX) + sema_.module_name + ":" + eb.block_name,
                     eb.taexp_bytes.data(), eb.taexp_bytes.size()});
  }

  std::string wrap_err;
  bool wrapped = append_ta_sections(raw_elf, added, out.taobj_bytes, wrap_err);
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

  return out;
}


void llvm_emitter::cleanup() {
  if (builder_) LLVMDisposeBuilder(builder_);
  if (mod_) LLVMDisposeModule(mod_);
  if (ctx_) LLVMContextDispose(ctx_);
  builder_ = nullptr;
  mod_ = nullptr;
  ctx_ = nullptr;
}


LLVMTypeRef llvm_emitter::ptr_type() { return LLVMPointerTypeInContext(ctx_, 0); }


LLVMTypeRef llvm_emitter::view_struct_type() {
  LLVMTypeRef elems[2] = {ptr_type(), LLVMInt64TypeInContext(ctx_)};
  return LLVMStructTypeInContext(ctx_, elems, 2, 0);
}


LLVMTypeRef llvm_emitter::unique_struct_type() {
  LLVMTypeRef elems[2] = {ptr_type(), ptr_type()};
  return LLVMStructTypeInContext(ctx_, elems, 2, 0);
}


// Build an LLVM aggregate type whose ABI size and alignment match (sz, al) exactly on x86-64.
LLVMTypeRef llvm_emitter::make_aligned_blob_type(uint32_t sz, uint32_t al, const char *named) {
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


LLVMValueRef llvm_emitter::make_view_value(LLVMValueRef ptr_val, LLVMValueRef len_val) {
  LLVMValueRef agg = LLVMGetUndef(view_struct_type());
  agg = LLVMBuildInsertValue(builder_, agg, ptr_val, 0, "v.ptr");
  agg = LLVMBuildInsertValue(builder_, agg, len_val, 1, "v.len");
  return agg;
}


void llvm_emitter::build_llvm_types() {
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


void llvm_emitter::declare_error_slots() {
  LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx_);
  for (const auto &ed : sema_.errors) {
    LLVMValueRef g = LLVMAddGlobal(mod_, i32_ty, ed.slot_symbol.c_str());
    LLVMSetInitializer(g, LLVMConstInt(i32_ty, 0, 0));
    LLVMSetSection(g, TA_SEC_ERROR_SLOTS);
    LLVMSetAlignment(g, 4);
    err_globals_[ed.slot_symbol] = g;
  }
}


LLVMTypeRef llvm_emitter::variant_tag_llvm_type(uint8_t tag_bytes) {
  if (tag_bytes == 1) return LLVMInt8TypeInContext(ctx_);
  if (tag_bytes == 2) return LLVMInt16TypeInContext(ctx_);
  return LLVMInt32TypeInContext(ctx_);
}


void llvm_emitter::declare_global_functors() {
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


LLVMValueRef llvm_emitter::make_const_str_view_for_elem(const std::string &utf8, uint32_t elem_tid) {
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


LLVMValueRef llvm_emitter::static_default(uint32_t tid) {
  const auto &t = sema_.types[tid];
  LLVMTypeRef ty = llvm_types_[tid];
  if (t.kind == sem_type_kind::variant_t) {
    uint32_t tag = 0;
    while (tag < t.variant_alts.size() && sema_.types[t.variant_alts[tag]].kind != sem_type_kind::unit) ++tag;
    if (tag != 0 && tag < t.variant_alts.size()) {
      if (LLVMGetTypeKind(ty) == LLVMIntegerTypeKind) return LLVMConstInt(ty, tag, 0);
      // Variant tags occupy the low bytes of the first storage word on linux-x86_64.
      std::vector<LLVMValueRef> words(LLVMCountStructElementTypes(ty));
      for (unsigned i = 0; i < words.size(); ++i) words[i] = LLVMConstNull(LLVMStructGetTypeAtIndex(ty, i));
      LLVMTypeRef head = LLVMStructGetTypeAtIndex(ty, 0);
      if (LLVMGetTypeKind(head) == LLVMArrayTypeKind) {
        LLVMTypeRef word = LLVMGetElementType(head);
        std::vector<LLVMValueRef> values(LLVMGetArrayLength2(head), LLVMConstNull(word));
        values[0] = LLVMConstInt(word, tag, 0);
        words[0] = LLVMConstArray2(word, values.data(), values.size());
      } else {
        words[0] = LLVMConstInt(head, tag, 0);
      }
      return LLVMConstNamedStruct(ty, words.data(), static_cast<unsigned>(words.size()));
    }
  } else if (t.kind == sem_type_kind::array_t && t.array_len != 0) {
    LLVMValueRef elem = static_default(t.elem_type_id);
    if (!LLVMIsNull(elem)) {
      std::vector<LLVMValueRef> values(t.array_len, elem);
      return LLVMConstArray2(llvm_types_[t.elem_type_id], values.data(), values.size());
    }
  } else if (t.kind == sem_type_kind::tuple_t || t.kind == sem_type_kind::class_t) {
    std::vector<LLVMValueRef> fields;
    for (const auto &f : t.fields) {
      fields.push_back(f.is_ref_capture ? LLVMConstNull(ptr_type()) : static_default(f.type_id));
    }
    return LLVMConstNamedStruct(ty, fields.data(), static_cast<unsigned>(fields.size()));
  }
  return LLVMConstNull(ty);
}

void llvm_emitter::declare_static_vars() {
  for (const auto &sv : sema_.static_vars) {
    const auto &st = sema_.types[sv.type_id];
    LLVMTypeRef sty = llvm_types_[sv.type_id];
    LLVMValueRef init_c = sv.zero_init ? static_default(sv.type_id) : LLVMConstNull(sty);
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


void llvm_emitter::declare_module_consts() {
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


void llvm_emitter::declare_rt_hooks() {
  if (!sema_.uses_rt_hooks) return;
  LLVMTypeRef i64_ty = LLVMInt64TypeInContext(ctx_);
  LLVMTypeRef arr_ty = LLVMArrayType2(i64_ty, 4);
  // The loader replaces the record length with the registry pointer. Legacy triples start at zero.
  LLVMValueRef hooks[4] = {
      LLVMConstInt(i64_ty, 4, 0),
      LLVMConstInt(i64_ty, 0, 0),
      LLVMConstInt(i64_ty, 0, 0),
      LLVMConstInt(i64_ty, 0, 0)
  };
  LLVMValueRef g = LLVMAddGlobal(mod_, arr_ty, "__ta_rt_hooks");
  LLVMSetInitializer(g, LLVMConstArray2(i64_ty, hooks, 4));
  LLVMSetGlobalConstant(g, 0);
  LLVMSetLinkage(g, LLVMPrivateLinkage);
  LLVMSetSection(g, TA_SEC_RT_HOOKS);
  LLVMSetAlignment(g, 8);
  rt_hooks_global_ = g;
}


void llvm_emitter::declare_link_id_slots() {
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


LLVMValueRef llvm_emitter::emit_str_lit_view(const std::string &s) {
  LLVMValueRef str_const = LLVMConstStringInContext2(ctx_, s.data(), s.size(), 1);
  LLVMValueRef gv = LLVMAddGlobal(mod_, LLVMTypeOf(str_const), ".str");
  LLVMSetInitializer(gv, str_const);
  LLVMSetGlobalConstant(gv, 1);
  LLVMSetLinkage(gv, LLVMPrivateLinkage);
  LLVMSetUnnamedAddress(gv, LLVMGlobalUnnamedAddr);
  LLVMValueRef len_v = LLVMConstInt(LLVMInt64TypeInContext(ctx_), s.size(), 0);
  return make_view_value(gv, len_v);
}


LLVMValueRef llvm_emitter::emit_variant_read_tag(LLVMValueRef var_ptr, uint32_t vtid) {
  const auto &vt = sema_.types[vtid];
  LLVMTypeRef i32_ty = LLVMInt32TypeInContext(ctx_);
  if (vt.variant_tag_bytes == 0) return LLVMConstInt(i32_ty, 0, 0);
  LLVMTypeRef tty = variant_tag_llvm_type(vt.variant_tag_bytes);
  LLVMValueRef raw = LLVMBuildLoad2(builder_, tty, var_ptr, "v.tag");
  if (vt.variant_tag_bytes < 4) return LLVMBuildZExt(builder_, raw, i32_ty, "v.tag32");
  return raw;
}


LLVMValueRef llvm_emitter::emit_variant_payload_ptr(LLVMValueRef var_ptr, uint32_t vtid) {
  const auto &vt = sema_.types[vtid];
  LLVMValueRef off_v = LLVMConstInt(LLVMInt64TypeInContext(ctx_), vt.variant_payload_off, 0);
  return LLVMBuildGEP2(builder_, LLVMInt8TypeInContext(ctx_), var_ptr, &off_v, 1, "v.pay");
}


LLVMValueRef llvm_emitter::emit_variant_extract_payload(LLVMValueRef var_ptr, uint32_t vtid, uint32_t alt_tid) {
  if (sema_.types[alt_tid].kind == sem_type_kind::unit) return nullptr;
  LLVMValueRef pptr = emit_variant_payload_ptr(var_ptr, vtid);
  return LLVMBuildLoad2(builder_, llvm_types_[alt_tid], pptr, "v.val");
}


void llvm_emitter::emit_exe_entry(const sem_fn &main) {
  LLVMTypeRef i32 = LLVMInt32TypeInContext(ctx_);
  LLVMTypeRef params[] = {ptr_type(), LLVMInt64TypeInContext(ctx_), ptr_type()};
  LLVMTypeRef entry_type = LLVMFunctionType(i32, params, 3, 0);
  LLVMValueRef entry = LLVMAddFunction(mod_, TA_EXE_ENTRY_V0, entry_type);
  LLVMSetVisibility(entry, LLVMHiddenVisibility);
  cur_llvm_fn_ = entry;
  cur_fn_ = nullptr;
  LLVMPositionBuilderAtEnd(builder_, LLVMAppendBasicBlockInContext(ctx_, entry, "entry"));

  LLVMValueRef args = make_view_value(LLVMGetParam(entry, 0), LLVMGetParam(entry, 1));
  const auto &symbol = main.elf_symbol;
  const uint32_t ret_tid = main.ret_type_id;
  LLVMValueRef result = emit_abi_call(fn_vals_.at(symbol), fn_types_.at(symbol),
                                      fn_abis_.at(symbol), {args}, ret_tid);
  LLVMValueRef storage = create_entry_alloca(ret_tid, "main.result");
  LLVMBuildStore(builder_, result, storage);
  // Both alternatives carry 32 bits. Bootstrap interprets the payload using the separate tag.
  LLVMValueRef payload = emit_variant_extract_payload(storage, ret_tid, sema_.types[ret_tid].variant_alts[0]);
  LLVMBuildStore(builder_, payload, LLVMGetParam(entry, 2));
  LLVMBuildRet(builder_, emit_variant_read_tag(storage, ret_tid));
}


void llvm_emitter::declare_functions() {
  unsigned nounwind_kind = LLVMGetEnumAttributeKindForName("nounwind", 8);
  unsigned memory_kind   = LLVMGetEnumAttributeKindForName("memory", 6);
  unsigned nosync_kind   = LLVMGetEnumAttributeKindForName("nosync", 6);
  unsigned nofree_kind   = LLVMGetEnumAttributeKindForName("nofree", 6);
  unsigned sret_kind     = LLVMGetEnumAttributeKindForName("sret", 4);
  unsigned byval_kind    = LLVMGetEnumAttributeKindForName("byval", 5);
  unsigned align_kind    = LLVMGetEnumAttributeKindForName("align", 5);
  for (const auto &sf : sema_.functions) {
    if ((sf.is_extern && !sf.is_used) || sf.is_const_fn) continue;
    fn_abi_desc abi = compute_fn_abi(sf);
    LLVMTypeRef fty = abi_function_type(abi);
    LLVMValueRef fn = LLVMAddFunction(mod_, sf.elf_symbol.c_str(), fty);
    if (abi.ret.mode == abi_slot_desc::mode_t::indirect_sret && sret_kind != 0) {
      LLVMAddAttributeAtIndex(fn, 1, LLVMCreateTypeAttribute(ctx_, sret_kind, llvm_types_[sf.ret_type_id]));
      // The caller passes a slot no one else can reach while the call runs.
      unsigned noalias_kind = LLVMGetEnumAttributeKindForName("noalias", 7);
      if (noalias_kind != 0) LLVMAddAttributeAtIndex(fn, 1, LLVMCreateEnumAttribute(ctx_, noalias_kind, 0));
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
        // A result returned through a pointer is written there: argmem readwrite.
        if (abi.ret.mode == abi_slot_desc::mode_t::indirect_sret) mem_bits |= 0x3ULL;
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
    fn_abis_[sf.elf_symbol] = std::move(abi);
  }
}


void llvm_emitter::emit_witness_tables() {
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


bool llvm_emitter::build_exported_taexps(std::vector<emitted_export_block> &out_exps, std::string &out_err) {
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
    if (bg.user_tids.count(tid)) return;
    bg.user_tids.insert(tid);
    if (t.kind == sem_type_kind::view_t || t.kind == sem_type_kind::ref_t || t.kind == sem_type_kind::flags_t ||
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

  // A block may consist solely of public errors. An imported v1 is another contract.
  auto public_error = [](const sem_error_def &e) {
    return !e.export_block.empty() && e.decl_module.empty() && e.decl_alias.empty();
  };
  for (const auto &e : sema_.errors) {
    if (public_error(e)) blocks.try_emplace(e.export_block);
  }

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

  for (const auto &mc : sema_.module_consts) {
    if (mc.export_block.empty()) continue;
    collect_type_rec(collect_type_rec, collect_iface_rec, mc.type_id, blocks[mc.export_block]);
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
      return local_to_wire.at(ltid);
    };

    // Field defaults as ConstDef entries (1-based). A default is recorded when it folds to a
    // constant: bool, integer, enum value, float, null, no-error, byte string, or a class,
    // tuple or array initializer of such values. Other defaults run code and cannot cross a
    // binary contract.
    std::vector<ta_const_spec_t> const_specs;
    std::deque<std::vector<ta_const_elem_spec_t>> const_elem_storage;
    std::deque<std::string> const_text_storage;
    std::string const_err;
    auto encode_const = [&](auto &self, const expr *e, uint32_t ltid,
                            const std::unordered_map<const expr *, expr_info> &infos) -> uint32_t {
      const auto &t = sema_.types[ltid];
      ta_const_spec_t cs{};
      cs.type_id = map_tid(ltid);
      const bool agg_type = t.kind == sem_type_kind::class_t || t.kind == sem_type_kind::tuple_t ||
                            t.kind == sem_type_kind::array_t;
      if (agg_type && (e->kind == expr_kind::tuple_lit || e->kind == expr_kind::type_ctor)) {
        auto &elems = const_elem_storage.emplace_back();
        for (size_t j = 0; j < e->elems.size(); ++j) {
          const std::string name = j < e->elem_names.size() ? e->elem_names[j] : std::string();
          uint32_t etid = UINT32_MAX;
          if (t.kind == sem_type_kind::array_t) {
            etid = t.elem_type_id;
          } else if (!name.empty()) {
            for (const auto &f : t.fields) {
              if (f.name == name) etid = f.type_id;
            }
          } else if (j < t.fields.size()) {
            etid = t.fields[j].type_id;
          }
          if (etid == UINT32_MAX || e->elems[j]->kind == expr_kind::spread) {
            const_err = "an initializer element of " + t.name;
            return 0;
          }
          uint32_t ref = self(self, e->elems[j].get(), etid, infos);
          if (!ref) return 0;
          if (!name.empty()) const_text_storage.push_back(name);
          elems.push_back({name.empty() ? nullptr : const_text_storage.back().c_str(), ref});
        }
        cs.kind = TA_CONST_AGG;
        cs.elems = elems.empty() ? nullptr : elems.data();
        cs.elem_count = static_cast<uint32_t>(elems.size());
      } else {
        auto it = infos.find(e);
        if (it == infos.end()) {
          const_err = "a value of " + t.name;
          return 0;
        }
        const auto &ei = it->second;
        const sem_type_kind k = t.kind == sem_type_kind::flags_t ? sema_.types[t.underlying_tid].kind : t.kind;
        const bool wide = k == sem_type_kind::i128 || k == sem_type_kind::u128;
        if (k == sem_type_kind::bool_t && ei.is_const_bool) {
          cs.kind = TA_CONST_INT;
          cs.bits = ei.const_bool ? 1u : 0u;
        } else if (!wide && (is_int_type(k) || k == sem_type_kind::enum_t || k == sem_type_kind::error_t) &&
                   ei.is_const_int && (k != sem_type_kind::error_t || ei.const_int == 0)) {
          cs.kind = TA_CONST_INT;
          cs.bits = static_cast<uint64_t>(ei.const_int);
        } else if (k == sem_type_kind::pointer && e->kind == expr_kind::null_lit) {
          cs.kind = TA_CONST_INT;
          cs.bits = 0;
        } else if (is_float_type(k) && ei.is_const_float && std::isfinite(ei.const_float)) {
          cs.kind = TA_CONST_FLOAT;
          std::memcpy(&cs.bits, &ei.const_float, sizeof(cs.bits));
        } else if (k == sem_type_kind::view_t && !t.is_mut_view && sema_.types[t.elem_type_id].kind == sem_type_kind::u8 &&
                   ei.is_const_str) {
          const_text_storage.push_back(ei.const_str);
          cs.kind = TA_CONST_BYTES;
          cs.bytes = reinterpret_cast<const uint8_t *>(const_text_storage.back().data());
          cs.len = static_cast<uint32_t>(const_text_storage.back().size());
        } else {
          const_err = "a value of " + t.name;
          return 0;
        }
      }
      const_specs.push_back(cs);
      return static_cast<uint32_t>(const_specs.size());
    };

    std::vector<std::vector<ta_type_field_spec_t>> field_storage(named_types.size());
    std::vector<std::vector<uint32_t>> alt_storage(named_types.size());
    std::vector<std::vector<ta_fn_param_spec_t>> fnptr_param_storage(named_types.size());
    std::vector<std::vector<ta_enum_variant_spec_t>> variant_storage(named_types.size());
    std::vector<std::vector<uint32_t>> impl_storage(named_types.size());
    std::vector<ta_type_spec_t> type_specs(named_types.size());
    for (size_t i = 0; i < named_types.size(); ++i) {
      const auto &t = sema_.types[named_types[i].second];
      ta_type_spec_t ts{};
      ts.name = named_types[i].first.c_str();
      if (t.kind == sem_type_kind::enum_t) {
        auto &vs = variant_storage[i];
        vs.reserve(t.enum_variants.size());
        for (const auto &v : t.enum_variants) {
          vs.push_back({v.name.c_str(), static_cast<uint64_t>(v.value), static_cast<uint8_t>(v.is_composite_mask ? 1 : 0)});
        }
        ts.kind = TA_TYPE_KIND_ENUM;
        ts.size = t.size;
        ts.align = t.align ? t.align : 1u;
        ts.elem_type_id = map_tid(t.underlying_tid);
        ts.enum_flags = t.is_flags_enum ? TA_ENUM_FLAG_FLAGS : 0;
        ts.variants = vs.empty() ? nullptr : vs.data();
        ts.variant_count = static_cast<uint32_t>(vs.size());
      } else if (t.kind == sem_type_kind::flags_t) {
        ts.kind = TA_TYPE_KIND_FLAGS;
        ts.size = t.size;
        ts.align = t.align ? t.align : 1u;
        ts.elem_type_id = map_tid(t.elem_type_id);
      } else if (t.kind == sem_type_kind::view_t) {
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
                         static_cast<uint8_t>(pm ? TA_PASS_MUT_VALUE : TA_PASS_VALUE)});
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
          fs.push_back({f.name.c_str(), map_tid(f.type_id), 0, 0});
        }
        ts.kind = TA_TYPE_KIND_UNION;
        ts.size = t.size;
        ts.align = t.align ? t.align : 1u;
        ts.fields = fs.empty() ? nullptr : fs.data();
        ts.field_count = static_cast<uint32_t>(fs.size());
      } else {
        auto &fs = field_storage[i];
        fs.reserve(t.fields.size());
        const auto infos = sema_.fn_expr_info.find("__field_defaults__" + t.name);
        for (const auto &f : t.fields) {
          uint32_t dflt = 0;
          if (t.kind == sem_type_kind::class_t && f.default_expr) {
            if (infos != sema_.fn_expr_info.end()) dflt = encode_const(encode_const, f.default_expr, f.type_id, infos->second);
            if (!dflt) {
              out_err = std::to_string(f.default_expr->loc.line) + ":" + std::to_string(f.default_expr->loc.col) +
                        ": default of field '" + f.name + "' of exported class '" + named_types[i].first +
                        "' is not a constant that a binary contract can carry" +
                        (const_err.empty() ? std::string() : " (" + const_err + ")");
              return false;
            }
          }
          fs.push_back({t.kind == sem_type_kind::class_t ? f.name.c_str() : "",
                        map_tid(f.type_id), f.offset, dflt});
        }
        ts.kind = (t.kind == sem_type_kind::class_t) ? TA_TYPE_KIND_CLASS : TA_TYPE_KIND_TUPLE;
        if (t.kind == sem_type_kind::class_t) {
          // The interfaces of the block it implements, by wire index.
          auto &is = impl_storage[i];
          for (uint32_t iidx = 0; iidx < sema_.ifaces.size(); ++iidx) {
            auto wit = local_iface_to_wire.find(iidx);
            if (wit != local_iface_to_wire.end() && t.implemented_ifaces.count(sema_.ifaces[iidx].name)) {
              is.push_back(wit->second);
            }
          }
          std::sort(is.begin(), is.end());
          ts.impl_ifaces = is.empty() ? nullptr : is.data();
          ts.impl_iface_count = static_cast<uint32_t>(is.size());
        }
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
                            : (pmut ? TA_PASS_MUT_VALUE
                                    : (pmov ? TA_PASS_MOVE : TA_PASS_VALUE));
          ps.push_back({map_tid(meth.param_types[p]), pm});
        }
        ta_iface_method_spec_t ms{};
        ms.name = meth.name.c_str();
        ms.receiver_mode = meth.receiver_mut ? TA_PASS_MUT_VALUE : TA_PASS_VALUE;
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
                               : (p.is_mut ? TA_PASS_MUT_VALUE
                                           : (p.is_move ? TA_PASS_MOVE : TA_PASS_VALUE));
        ps.push_back({map_tid(p.type_id), pm});
      }
      ta_fn_spec_t fs{};
      fs.name = sf->export_name.c_str();
      fs.calling_conv = nullptr;
      fs.flags = (sf->is_pure ? TA_FN_FLAG_PURE : 0) |
                 (sf->is_unsafe ? TA_FN_FLAG_UNSAFE_BOUNDARY : 0) |
                 (sf->is_method_export ? TA_FN_FLAG_METHOD : 0);
      fs.ret_type_id = map_tid(sf->ret_type_id);
      fs.params = ps.empty() ? nullptr : ps.data();
      fs.param_count = static_cast<uint32_t>(ps.size());
      fn_specs[i] = fs;
    }

    std::vector<const char *> pub_errs;
    for (const auto &ed : sema_.errors) {
      if (public_error(ed) && ed.export_block == blk_name) pub_errs.push_back(ed.path.c_str());
    }

    // Exported module constants: their values join the ConstDef table, named by ValueDef.
    std::vector<ta_value_spec_t> value_specs;
    for (const auto &mc : sema_.module_consts) {
      if (mc.export_block != blk_name) continue;
      auto encode_elem = [&](const sem_const_elem &ce, uint32_t ltid) -> uint32_t {
        const auto &t = sema_.types[ltid];
        const sem_type_kind k = t.kind == sem_type_kind::flags_t ? sema_.types[t.underlying_tid].kind : t.kind;
        ta_const_spec_t cs{};
        cs.type_id = map_tid(ltid);
        if (ce.is_bool) {
          cs.kind = TA_CONST_INT;
          cs.bits = ce.bval ? 1u : 0u;
        } else if (ce.is_int && k != sem_type_kind::i128 && k != sem_type_kind::u128) {
          cs.kind = TA_CONST_INT;
          cs.bits = static_cast<uint64_t>(ce.ival);
        } else if (ce.is_float && std::isfinite(ce.fval)) {
          cs.kind = TA_CONST_FLOAT;
          std::memcpy(&cs.bits, &ce.fval, sizeof(cs.bits));
        } else if (ce.is_str && k == sem_type_kind::view_t && !t.is_mut_view &&
                   sema_.types[t.elem_type_id].kind == sem_type_kind::u8) {
          const_text_storage.push_back(ce.sval);
          cs.kind = TA_CONST_BYTES;
          cs.bytes = reinterpret_cast<const uint8_t *>(const_text_storage.back().data());
          cs.len = static_cast<uint32_t>(const_text_storage.back().size());
        } else {
          return 0;
        }
        const_specs.push_back(cs);
        return static_cast<uint32_t>(const_specs.size());
      };
      uint32_t ref = 0;
      if (mc.is_array) {
        const uint32_t etid = sema_.types[mc.type_id].elem_type_id;
        auto &elems = const_elem_storage.emplace_back();
        bool all = true;
        for (const auto &ce : mc.array_elems) {
          const uint32_t r = encode_elem(ce, etid);
          if (!r) { all = false; break; }
          elems.push_back({nullptr, r});
        }
        if (all) {
          ta_const_spec_t cs{};
          cs.kind = TA_CONST_AGG;
          cs.type_id = map_tid(mc.type_id);
          cs.elems = elems.empty() ? nullptr : elems.data();
          cs.elem_count = static_cast<uint32_t>(elems.size());
          const_specs.push_back(cs);
          ref = static_cast<uint32_t>(const_specs.size());
        }
      } else {
        ref = encode_elem(mc.scalar, mc.type_id);
      }
      if (!ref) {
        out_err = "constant '" + mc.source_name + "' of export '" + blk_name + "' (" + sema_.types[mc.type_id].name +
                  ") cannot cross a binary contract";
        return false;
      }
      value_specs.push_back({mc.source_name.c_str(), ref});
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
    ein.consts = const_specs.empty() ? nullptr : const_specs.data();
    ein.const_count = static_cast<uint32_t>(const_specs.size());
    ein.values = value_specs.empty() ? nullptr : value_specs.data();
    ein.value_count = static_cast<uint32_t>(value_specs.size());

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



// The forwarding `operator()` of the zero-sized functor of a named function (it fills witness
// tables): calls the function with the arguments after the functor.
void llvm_emitter::emit_fn_thunk(const sem_fn &sf) {
  cur_fn_ = &sf;
  cur_llvm_fn_ = fn_vals_.at(sf.elf_symbol);
  LLVMBasicBlockRef entry = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "entry");
  LLVMPositionBuilderAtEnd(builder_, entry);
  // A result returned through a hidden pointer: the thunk passes its own on.
  const bool sret = fn_abis_.at(sf.elf_symbol).ret.mode == abi_slot_desc::mode_t::indirect_sret;
  const unsigned shift = sret ? 1u : 0u;
  std::vector<LLVMValueRef> fargs;
  if (sret) fargs.push_back(LLVMGetParam(cur_llvm_fn_, 0));
  for (size_t i = 1; i < sf.params.size(); ++i) {
    fargs.push_back(LLVMGetParam(cur_llvm_fn_, static_cast<unsigned>(i) + shift));
  }
  LLVMValueRef target = fn_vals_.at(sf.thunk_target_sym);
  LLVMTypeRef tfty = fn_types_.at(sf.thunk_target_sym);
  const bool is_void = sret || sema_.types[sf.ret_type_id].kind == sem_type_kind::unit;
  LLVMValueRef rv = LLVMBuildCall2(builder_, tfty, target, fargs.empty() ? nullptr : fargs.data(),
                                   static_cast<unsigned>(fargs.size()), is_void ? "" : "thunk.ret");
  if (sret) add_sret_call_attrs(rv, sf.ret_type_id);
  if (is_void) {
    LLVMBuildRetVoid(builder_);
  } else {
    LLVMBuildRet(builder_, rv);
  }
}

compile_output emit_llvm_taobj(const sema_result &sema, const compile_options &opts, const mir::module &mir) {
  llvm_emitter em(sema, opts, mir);
  return em.emit();
}

} // namespace ta_comp
