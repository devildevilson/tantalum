// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

#include "codegen_llvm.hpp"

#include "ta/format_v0.h"
#include "ta_runtime/obj.h"

#include <elf.h>
#include <llvm-c/Analysis.h>
#include <llvm-c/Core.h>
#include <llvm-c/Target.h>
#include <llvm-c/TargetMachine.h>

#include <cstring>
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
    declare_functions();

    for (const auto &sf : sema_.functions) {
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

    ta_obj_meta_build_input_t min{};
    min.kind = TA_OBJ_KIND_TAOBJ;
    min.target_triplet = opts_.target_triplet.c_str();
    min.compiler_id = opts_.compiler_id.c_str();
    min.module_or_lib_id = sema_.module_name.c_str();
    min.export_frags = exps.empty() ? nullptr : exps.data();
    min.export_frag_count = static_cast<uint32_t>(exps.size());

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

  void build_llvm_types() {
    llvm_types_.resize(sema_.types.size(), nullptr);
    for (size_t i = 0; i < sema_.types.size(); ++i) {
      const auto &t = sema_.types[i];
      switch (t.kind) {
        case sem_type_kind::unit:    llvm_types_[i] = LLVMVoidTypeInContext(ctx_); break;
        case sem_type_kind::bool_t:  llvm_types_[i] = LLVMInt1TypeInContext(ctx_); break;
        case sem_type_kind::i8:
        case sem_type_kind::u8:      llvm_types_[i] = LLVMInt8TypeInContext(ctx_); break;
        case sem_type_kind::i16:
        case sem_type_kind::u16:     llvm_types_[i] = LLVMInt16TypeInContext(ctx_); break;
        case sem_type_kind::i32:
        case sem_type_kind::u32:
        case sem_type_kind::error_t: llvm_types_[i] = LLVMInt32TypeInContext(ctx_); break;
        case sem_type_kind::i64:
        case sem_type_kind::u64:
        case sem_type_kind::usize:
        case sem_type_kind::isize:   llvm_types_[i] = LLVMInt64TypeInContext(ctx_); break;
        case sem_type_kind::f32:     llvm_types_[i] = LLVMFloatTypeInContext(ctx_); break;
        case sem_type_kind::f64:     llvm_types_[i] = LLVMDoubleTypeInContext(ctx_); break;
        case sem_type_kind::pointer: llvm_types_[i] = ptr_type(); break;
        case sem_type_kind::class_t:
        case sem_type_kind::tuple_t:
          llvm_types_[i] = LLVMStructCreateNamed(ctx_, t.name.c_str());
          break;
      }
    }
    for (size_t i = 0; i < sema_.types.size(); ++i) {
      const auto &t = sema_.types[i];
      if (t.kind == sem_type_kind::class_t || t.kind == sem_type_kind::tuple_t) {
        std::vector<LLVMTypeRef> fts;
        for (const auto &f : t.fields) {
          fts.push_back(llvm_types_[f.type_id]);
        }
        LLVMStructSetBody(llvm_types_[i], fts.empty() ? nullptr : fts.data(),
                          static_cast<unsigned>(fts.size()), 0);
      }
    }
  }

  void declare_functions() {
    unsigned nounwind_kind = LLVMGetEnumAttributeKindForName("nounwind", 8);
    for (const auto &sf : sema_.functions) {
      std::vector<LLVMTypeRef> ptypes;
      for (const auto &p : sf.params) {
        ptypes.push_back(p.is_this ? ptr_type() : llvm_types_[p.type_id]);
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
    }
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
    return nullptr;
  }

  bool emit_stmt(const stmt *s) {
    switch (s->kind) {
      case stmt_kind::var_decl: {
        uint32_t tid = cur_sinfo_->at(s).var_type_id;
        LLVMValueRef val = emit_expr(s->expr1.get());
        if (!val) return false;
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
          LLVMBuildRet(builder_, v);
        }
        return true;
      }

      case stmt_kind::if_stmt: {
        LLVMValueRef cond = emit_expr(s->expr1.get());
        if (!cond) return false;
        LLVMBasicBlockRef then_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "if.then");
        LLVMBasicBlockRef else_bb = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "if.else");
        LLVMBasicBlockRef end_bb  = LLVMAppendBasicBlockInContext(ctx_, cur_llvm_fn_, "if.end");
        LLVMBuildCondBr(builder_, cond, then_bb, s->else_body.empty() ? end_bb : else_bb);

        LLVMPositionBuilderAtEnd(builder_, then_bb);
        if (!emit_block(s->body)) return false;
        if (!block_terminated()) LLVMBuildBr(builder_, end_bb);

        if (!s->else_body.empty()) {
          LLVMPositionBuilderAtEnd(builder_, else_bb);
          if (!emit_block(s->else_body)) return false;
          if (!block_terminated()) LLVMBuildBr(builder_, end_bb);
        } else {
          LLVMDeleteBasicBlock(else_bb);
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
      case expr_kind::this_expr:
      case expr_kind::ident: {
        uint32_t ltid = 0;
        LLVMValueRef ptr = emit_lvalue_ptr(e, ltid);
        return LLVMBuildLoad2(builder_, llvm_types_[ltid], ptr, "ld");
      }

      case expr_kind::tuple_lit: {
        if (e->elems.empty()) {
          return LLVMConstNull(lty);
        }
        LLVMValueRef agg = LLVMGetUndef(lty);
        for (size_t i = 0; i < e->elems.size(); ++i) {
          LLVMValueRef ev = emit_expr(e->elems[i].get());
          if (!ev) return nullptr;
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

        // Explicit scalar cast `i64(x)` / `f64(x)` / ...
        if (ei.is_scalar_cast) {
          LLVMValueRef src = emit_expr(e->elems[0].get());
          if (!src) return nullptr;
          uint32_t stid = cur_einfo_->at(e->elems[0].get()).type_id;
          uint32_t dtid = ei.type_id;
          if (stid == dtid) return src;

          sem_type_kind sk = sema_.types[stid].kind;
          sem_type_kind dk = sema_.types[dtid].kind;
          LLVMTypeRef dty = llvm_types_[dtid];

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

        // Method or free function call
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
        for (const auto &a : e->elems) {
          LLVMValueRef av = emit_expr(a.get());
          if (!av) return nullptr;
          args.push_back(av);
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
