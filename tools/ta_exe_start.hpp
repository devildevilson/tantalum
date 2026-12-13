// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: GPL-3.0-or-later

#ifndef TA_TOOLS_EXE_START_HPP
#define TA_TOOLS_EXE_START_HPP

#include "ta/format_v0.h"

namespace ta_tools {

// Assembled by ta link. The linker appends the read-only error tables: the message for an error
// out of `main`, and the path and owner `ta::error_str` / `ta::error_owner` give. Each object
// that uses those built-ins holds a `{registry, error_str, error_owner, error_module}` hook record; the linker
// gathers them into the `ta_rt_hooks` section, and `_start` fills every record before `main`.
inline constexpr char exe_start_asm[] = R"asm(
.set SYS_write, 1
.set SYS_mmap, 9
.set SYS_rt_sigprocmask, 14
.set SYS_exit_group, 231
.set EINTR, 4
.set PROT_READ_WRITE, 3
.set MAP_PRIVATE_ANONYMOUS, 0x22
.set STACK_VIEWS, 16
.set VIEW_BYTES, 16
.set START_FAILURE, 125

.text
.globl _start
.type _start,@function
_start:
    xorl %ebp, %ebp
    cld
    movabsq $__start_ta_rt_hooks, %rax
    movabsq $__stop_ta_rt_hooks, %rcx
    leaq .Lerror_paths(%rip), %rdx
    leaq .Lerror_str(%rip), %rsi
    leaq .Lerror_owner(%rip), %rdi
.Lfill_hooks:
    cmpq %rcx, %rax
    jae .Lhooks_done
    cmpq $4, (%rax)
    jne .Llegacy_hooks
    leaq .Lerror_module(%rip), %r8
    movq %r8, 24(%rax)
    movq %rdx, (%rax)
    movq %rsi, 8(%rax)
    movq %rdi, 16(%rax)
    addq $32, %rax
    jmp .Lfill_hooks
.Llegacy_hooks:
    movq %rdx, (%rax)
    movq %rsi, 8(%rax)
    movq %rdi, 16(%rax)
    addq $24, %rax
    jmp .Lfill_hooks
.Lhooks_done:
    movq (%rsp), %r12
    leaq 8(%rsp), %r13

    cmpq $STACK_VIEWS, %r12
    ja .Lmap_views
    subq $(STACK_VIEWS * VIEW_BYTES), %rsp
    movq %rsp, %r14
    jmp .Lfill_views

.Lmap_views:
    # Linux argc is at most INT_MAX, so the allocation size fits in 64 bits.
    xorl %edi, %edi
    imulq $VIEW_BYTES, %r12, %rsi
    movl $PROT_READ_WRITE, %edx
    movl $MAP_PRIVATE_ANONYMOUS, %r10d
    movq $-1, %r8
    xorl %r9d, %r9d
    movl $SYS_mmap, %eax
    syscall
    cmpq $-4095, %rax
    jae .Lstart_failure
    movq %rax, %r14

.Lfill_views:
    movq %r14, %r9
    xorl %ecx, %ecx
.Lnext_arg:
    cmpq %r12, %rcx
    je .Lcall_entry
    movq (%r13,%rcx,8), %rdx
    movq %rdx, %r8
.Lscan_arg:
    cmpb $0, (%r8)
    je .Lstore_view
    incq %r8
    jmp .Lscan_arg
.Lstore_view:
    subq %rdx, %r8
    movq %rdx, (%r9)
    movq %r8, 8(%r9)
    addq $VIEW_BYTES, %r9
    incq %rcx
    jmp .Lnext_arg

.Lcall_entry:
    subq $16, %rsp
    movq %r14, %rdi
    movq %r12, %rsi
    movq %rsp, %rdx
    call )asm" TA_EXE_ENTRY_V0 R"asm(
    movl (%rsp), %edi
    testl %eax, %eax
    jne .Lprogram_error
    cmpl $255, %edi
    ja .Linvalid_status
    cmpl $.Lerror_status, %edi
    je .Linvalid_status
    jmp .Lexit

.Lprogram_error:
    movl $.Lerror_status, %r12d
    cmpl $.Lerror_count, %edi
    jbe .Llookup_error
    xorl %edi, %edi
.Llookup_error:
    shlq $4, %rdi
    leaq .Lerrors(%rip), %rax
    movq (%rax,%rdi), %rsi
    movq 8(%rax,%rdi), %rdx
    jmp .Lreport

.Linvalid_status:
    movl $1, %r12d
    leaq .Linvalid_message(%rip), %rsi
    movl $.Linvalid_size, %edx
    jmp .Lreport

.Lstart_failure:
    movl $START_FAILURE, %r12d
    leaq .Lstart_message(%rip), %rsi
    movl $.Lstart_size, %edx

.Lreport:
    # Preserve the selected exit status even if stderr is a broken pipe.
    movq %rsi, %r8
    movq %rdx, %r9
    xorl %edi, %edi
    leaq .Lsigpipe_mask(%rip), %rsi
    xorl %edx, %edx
    movl $8, %r10d
    movl $SYS_rt_sigprocmask, %eax
    syscall
    movq %r8, %rsi
    movq %r9, %rdx
.Lwrite:
    movl $2, %edi
    movl $SYS_write, %eax
    syscall
    cmpq $-EINTR, %rax
    je .Lwrite
    testq %rax, %rax
    jle .Lreport_done
    addq %rax, %rsi
    subq %rax, %rdx
    jne .Lwrite
.Lreport_done:
    movl %r12d, %edi
.Lexit:
    movl $SYS_exit_group, %eax
    syscall
    ud2
.size _start, . - _start

# The path or the owner of error `id` (%esi) as a byte view in %rax:%rdx; empty for no error
# and for an id that no linked object declares.
.Lerror_str:
    leaq .Lerror_paths(%rip), %rax
    jmp .Lerror_view
.Lerror_module:
    leaq .Lerror_modules(%rip), %rax
    jmp .Lerror_view
.Lerror_owner:
    leaq .Lerror_owners(%rip), %rax
.Lerror_view:
    movl %esi, %esi
    cmpq $.Lerror_count, %rsi
    ja .Lno_error
    shlq $4, %rsi
    movq 8(%rax,%rsi), %rdx
    movq (%rax,%rsi), %rax
    ret
.Lno_error:
    xorl %eax, %eax
    xorl %edx, %edx
    ret

.weak __start_ta_rt_hooks
.weak __stop_ta_rt_hooks

.section .note.GNU-stack,"",@progbits
.section .rodata
.p2align 3
.Lsigpipe_mask:
    .quad 1 << (13 - 1)
.Linvalid_message:
    .ascii "error: invalid or reserved exit status\n"
.set .Linvalid_size, . - .Linvalid_message
.Lstart_message:
    .ascii "error: cannot prepare program arguments\n"
.set .Lstart_size, . - .Lstart_message
)asm";

} // namespace ta_tools

#endif
