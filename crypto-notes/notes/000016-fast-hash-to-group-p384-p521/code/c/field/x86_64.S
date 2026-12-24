/* The field routines of the backends adx and ifma, for ELF and the System V convention.  Contracts that are not given
 * here are those of routines.h; the entries named h2g serve runs.c.
 *
 * Two rules on loads hold throughout, but for the AVX2 kernel (README.md): no word that may be secret enters a general
 * register by a pop or by a move from base plus constant, and no loaded word becomes an address or decides a jump.  So
 * pointers, counts and saved registers wait in vector registers, or come back from the stack through one (RELOAD). */
#ifdef SCHEDULE_ICX
#define TUNED(f) f
#else
#define TUNED(f) f##_gnr
#endif

.macro FASTP_TEXT name
  .section .text.\name,"ax",@progbits
.endm
.macro FASTP_RODATA name
  .section .rodata.\name,"a",@progbits
.endm
/* A function with a landing pad, and one without.  C calls those of routines.h and the entries named h2g only. */
.macro FASTP_LOCAL name
  .globl \name
  .hidden \name
  .type \name,@function
\name:
  .cfi_startproc
  endbr64
.endm
.macro FASTP_STATIC name
  .type \name,@function
\name:
  .cfi_startproc
.endm
.macro FASTP_END name
  .cfi_endproc
  .size \name,.-\name
.endm
/* The stack need not be executable, and the code is fit for indirect branch tracking and shadow stacks. */
.pushsection .note.GNU-stack,"",@progbits
.popsection
.pushsection .note.gnu.property,"a",@note
.p2align 3
.long 4, 16, 5
.asciz "GNU"
.long 0xc0000002, 4, 3, 0
.popsection

/* The frame of the entries for runs.c. */
.macro SAVE
  .irp reg, %rbx, %rbp, %r12, %r13, %r14, %r15
  pushq \reg
  .cfi_adjust_cfa_offset 8
  .cfi_rel_offset \reg, 0
  .endr
.endm
.macro RELOAD at, reg
  vmovq \at(%rsp), %xmm0
  vmovq %xmm0, \reg
.endm
.macro RESTORE
  RELOAD 0, %r15
  RELOAD 8, %r14
  RELOAD 16, %r13
  RELOAD 24, %r12
  RELOAD 32, %rbp
  RELOAD 40, %rbx
  addq $48, %rsp
  .cfi_adjust_cfa_offset -48
  .irp reg, %rbx, %rbp, %r12, %r13, %r14, %r15
  .cfi_restore \reg
  .endr
.endm
/* The first bytes at rsi to rdi. */
.macro COPY reg, size, bytes
  .set at, 0
  .rept \bytes / \size
  vmovdqa64 at(%rsi), \reg
  vmovdqa64 \reg, at(%rdi)
  .set at, at + \size
  .endr
.endm

/* ---- P-384, six words ---- */

/* (w0, …, w6) = (w0, …, w5) + a b[at], for a at rsi and b at rbp. The row is summed on the chain of ADCX and added on
 * that of ADOX; high halves wait in rbx and w6 in turn. The pointer is an index, so that the load is not plain. */
.macro ROW at, w0, w1, w2, w3, w4, w5, w6
  movq 8 * \at(,%rbp,1), %rdx
  xorl %eax, %eax
  mulxq 0(%rsi), %rax, %rbx
  adoxq %rax, \w0
  mulxq 8(%rsi), %rax, \w6
  adcxq %rbx, %rax
  adoxq %rax, \w1
  mulxq 16(%rsi), %rax, %rbx
  adcxq \w6, %rax
  adoxq %rax, \w2
  mulxq 24(%rsi), %rax, \w6
  adcxq %rbx, %rax
  adoxq %rax, \w3
  mulxq 32(%rsi), %rax, %rbx
  adcxq \w6, %rax
  adoxq %rax, \w4
  mulxq 40(%rsi), %rax, \w6
  adcxq %rbx, %rax
  adoxq %rax, \w5
  movl $0, %eax
  adcxq %rax, \w6
  adoxq %rax, \w6
.endm
/* A fold adds h d to the six words t, for h = (h0, h1, h2, h3) and d = 2^384 - p = 1 + y^2 + (y - 1) 2^32, y = 2^64.
 * Before this part, h0, h1, h2, h1, h2 have been added to t0 to t4; rdx holds their carry plus h3, for t5; rbx holds
 * word 3 of e = 2^32 h; rsi holds h3. It adds (y - 1) e, h0 to t2 and rsi to t3, and leaves the carry in the flag: h d
 * is below 2^323. Changes rax, rbx, h1 and h2. */
.macro FOLD t0, t1, t2, t3, t4, t5, h0, h1, h2
  shldq $32, \h1, \h2
  shldq $32, \h0, \h1
  movq \h0, %rax
  shlq $32, %rax
  subq %rax, \t0 /* e0 off t0, and the differences of the words of e for t1 to t4 */
  sbbq \h1, %rax
  sbbq \h2, \h1
  sbbq %rbx, \h2
  sbbq $0, %rbx
  addq \h0, \h1
  adcq %rsi, \h2
  adcq $0, %rbx
  addq %rax, \t1
  adcq \h1, \t2
  adcq \h2, \t3
  adcq %rbx, \t4
  adcq %rdx, \t5
.endm

/* rdi = r, rsi = a, rdx = b: r = a b; a, b any six words, r below p; r may be a or b. Changes all general registers
 * but rsp and rdi.
 * Six rows give twelve words, of which 0 to 2 wait below the stack pointer. Two folds by 2^384 = d modulo p bring them
 * to six words and a carry. The first also adds 2^384, which the second turns into d: for the v below 2 p that two
 * plain folds would give, the sum is v + d, and it carries if and only if v >= p. With the carry the six words are
 * v - p; without it, adding p modulo 2^384 takes d off again. */
FASTP_TEXT fastp384_x86_mul
  .p2align 6
FASTP_LOCAL fastp384_x86_mul
  movq %rdx, %rbp
  /* row 0 has nothing to be added to */
  movq 0(,%rbp,1), %rdx
  mulxq 0(%rsi), %r10, %r11
  mulxq 8(%rsi), %rax, %r12
  addq %rax, %r11
  mulxq 16(%rsi), %rax, %r14
  adcq %rax, %r12
  mulxq 24(%rsi), %rax, %rcx
  adcq %rax, %r14
  mulxq 32(%rsi), %rax, %r15
  adcq %rax, %rcx
  mulxq 40(%rsi), %rax, %r8
  adcq %rax, %r15
  adcq $0, %r8
  movq %r10, -24(%rsp)
  ROW 1, %r11, %r12, %r14, %rcx, %r15, %r8, %r9
  movq %r11, -16(%rsp)
  ROW 2, %r12, %r14, %rcx, %r15, %r8, %r9, %r10
  movq %r12, -8(%rsp)
  ROW 3, %r14, %rcx, %r15, %r8, %r9, %r10, %r11
  ROW 4, %rcx, %r15, %r8, %r9, %r10, %r11, %r12
  ROW 5, %r15, %r8, %r9, %r10, %r11, %r12, %r13
  /* words 9 to 11 into words 3 to 8; h3 is 0, and a 1 in rsi adds 2^384 */
  addq %r11, %r14
  adcq %r12, %rcx
  adcq %r13, %r15
  adcq %r12, %r8
  adcq %r13, %r9
  movl $0, %edx
  adcq $0, %rdx
  movq %r13, %rbx
  shrq $32, %rbx
  movl $1, %esi
  FOLD %r14, %rcx, %r15, %r8, %r9, %r10, %r11, %r12, %r13
  movl $0, %esi
  adcq $0, %rsi
  /* words 6 to 8 and the carry into words 0 to 5 */
  movq %r8, %r11
  movq %r9, %r12
  movq %r10, %r13
  addq -24(%rsp), %r11
  adcq -16(%rsp), %r12
  adcq -8(%rsp), %r13
  adcq %r9, %r14
  adcq %r10, %rcx
  movq %rsi, %rdx
  adcq $0, %rdx
  movq %rsi, %rbx
  shldq $32, %r10, %rbx
  FOLD %r11, %r12, %r13, %r14, %rcx, %r15, %r8, %r9, %r10
  /* plus p under the mask of no carry */
  movl $0, %esi
  adcq $-1, %rsi
  movl %esi, %eax
  movq %rsi, %rbx
  shlq $32, %rbx
  leaq (%rsi,%rsi), %rdx
  addq %rax, %r11
  adcq %rbx, %r12
  adcq %rdx, %r13
  adcq %rsi, %r14
  adcq %rsi, %rcx
  adcq %rsi, %r15
  movq %r11, 0(%rdi)
  movq %r12, 8(%rdi)
  movq %r13, 16(%rdi)
  movq %r14, 24(%rdi)
  movq %rcx, 32(%rdi)
  movq %r15, 40(%rdi)
  retq
FASTP_END fastp384_x86_mul

/* rdi = r, rsi = a: r = a^2; a any six words, r below p; r may be a. Changes all general registers but rsp, and
 * xmm15. 15 cross products, doubled, and 6 squares; two folds with d added once, as above. The order of the
 * instructions comes from a timed search. */
FASTP_TEXT fastp384_x86_sqr
  .p2align 6
FASTP_LOCAL fastp384_x86_sqr
  subq $40, %rsp
  .cfi_def_cfa %rsp, 48
  movq 0(,%rsi,1), %rdx
  xorl %r11d, %r11d
  mulxq 8(%rsi), %rax, %rcx
  mulxq 16(%rsi), %r12, %r11
  adcxq %r12, %rcx
  mulxq 32(%rsi), %rbx, %r13
  mulxq 24(%rsi), %r10, %r12
  adcq %r10, %r11
  adcq %rbx, %r12
  mulxq 40(%rsi), %rbp, %r14
  movq 8(,%rsi,1), %rdx
  adcq %rbp, %r13
  adcq $0, %r14
  mulxq 16(%rsi), %r15, %rbp
  xorl %ebx, %ebx
  adoxq %rbp, %r12
  adcxq %r15, %r11
  mulxq 24(%rsi), %r10, %rbp
  movq %rdi, 24(%rsp)
  vmovq %rdi, %xmm15
  adoxq %rbp, %r13
  mulxq 32(%rsi), %r15, %r8
  adcxq %r10, %r12
  adcxq %r15, %r13
  adoxq %r8, %r14
  mulxq 40(%rsi), %rdx, %r15
  adcxq %rdx, %r14
  adoxq %rbx, %r15
  adcxq %rbx, %r15
  movq 16(,%rsi,1), %rdx
  mulxq 24(%rsi), %rdi, %rbp
  xorl %r10d, %r10d
  adcxq %rdi, %r13
  mulxq 32(%rsi), %rdi, %r9
  adoxq %rbp, %r14
  adcxq %rdi, %r14
  adoxq %r9, %r15
  mulxq 40(%rsi), %rdi, %rbx
  adoxq %r10, %rbx
  adcxq %rdi, %r15
  adcxq %r10, %rbx
  movq 24(,%rsi,1), %rdx
  xorl %r10d, %r10d
  mulxq 32(%rsi), %r9, %r8
  adoxq %r8, %rbx
  mulxq 40(%rsi), %rbp, %r8
  adcxq %r9, %r15
  adcxq %rbp, %rbx
  adoxq %r10, %r8
  adcq %r10, %r8
  movq 32(,%rsi,1), %rdx
  mulxq 40(%rsi), %rbp, %r9
  addq %rbp, %r8
  adcq %r10, %r9
  movq 0(,%rsi,1), %rdx
  mulxq %rdx, %rdi, %rdx
  xorl %ebp, %ebp
  adcxq %rbp, %rbp
  adcxq %rax, %rax
  adoxq %rbp, %rdi
  movq %rdi, (%rsp)
  adcxq %rcx, %rcx
  adoxq %rdx, %rax
  movq %rax, 8(%rsp)
  movq 8(,%rsi,1), %rdx
  mulxq %rdx, %rdi, %rax
  adoxq %rdi, %rcx
  adcxq %r11, %r11
  movq 16(,%rsi,1), %rdx
  adcxq %r12, %r12
  adoxq %rax, %r11
  mulxq %rdx, %rbp, %rax
  movq 24(,%rsi,1), %rdx
  adcxq %r13, %r13
  adoxq %rbp, %r12
  movq %rcx, 16(%rsp)
  mulxq %rdx, %rbp, %rdi
  adoxq %rax, %r13
  adcxq %r14, %r14
  movq 32(,%rsi,1), %rdx
  adoxq %rbp, %r14
  adcxq %r15, %r15
  mulxq %rdx, %rdx, %rcx
  adcxq %rbx, %rbx
  adoxq %rdi, %r15
  adoxq %rdx, %rbx
  adcxq %r8, %r8
  movq 40(,%rsi,1), %rdx
  adcxq %r9, %r9
  mulxq %rdx, %rsi, %rdx
  adoxq %rcx, %r8
  adoxq %rsi, %r9
  movl $1, %esi
  movl $0, %ebp
  adcxq %rdx, %r10
  adoxq %rbp, %r10
  xorl %edx, %edx
  addq %r8, %r11
  movq %rbp, %rax
  movq %r8, %rdi
  adcxq %r9, %r12
  adcxq %r10, %r13
  adcq %r9, %r14
  adcq %r10, %r15
  adcq $0, %rax
  shldq $32, %r10, %rbp
  shldq $32, %r9, %r10
  shlq $32, %rdi
  shldq $32, %r8, %r9
  subq %rdi, %r11
  sbbq %r9, %rdi
  sbbq %r10, %r9
  sbbq %rbp, %r10
  sbbq $0, %rbp
  addq %r8, %r9
  adcq %rsi, %r10
  adcq $0, %rbp
  addq %rdi, %r12
  adcxq %r9, %r13
  adcxq %r10, %r14
  movl $0, %r9d
  movq 8(%rsp,%r9,1), %r9
  movl $0, %r10d
  movq 16(%rsp,%r10,1), %r10
  movl $0, %r8d
  movq (%rsp,%r8,1), %r8
  adcxq %rbp, %r15
  adcq %rax, %rbx
  adcq $0, %rdx
  xorl %edi, %edi
  addq %r14, %r8
  movq $-1, %rbp
  adcxq %r15, %r9
  adcxq %rbx, %r10
  movq %rdx, %rsi
  adcq %r15, %r11
  adcq %rbx, %r12
  adcq %rdx, %rdi
  shldq $32, %rbx, %rsi
  shldq $32, %r15, %rbx
  movq %r14, %rcx
  shldq $32, %r14, %r15
  shlq $32, %rcx
  subq %rcx, %r8
  sbbq %r15, %rcx
  sbbq %rbx, %r15
  sbbq %rsi, %rbx
  sbbq $0, %rsi
  addq %r14, %r15
  adcq %rdx, %rbx
  adcq $0, %rsi
  addq %rcx, %r9
  adcq %r15, %r10
  adcq %rbx, %r11
  adcq %rsi, %r12
  adcxq %rdi, %r13
  adcq $0, %rbp
  vmovq %xmm15, %rdi
  movl %ebp, %r14d
  andnq %rbp, %r14, %rax
  xorl %ebx, %ebx
  adcq %r14, %r8
  leaq (%rbp,%rbp), %rsi
  adcxq %rax, %r9
  adcq %rsi, %r10
  adcxq %rbp, %r11
  adcq %rbp, %r12
  adcq %rbp, %r13
  movq %r8, (%rdi)
  movq %r9, 8(%rdi)
  movq %r10, 16(%rdi)
  movq %r11, 24(%rdi)
  movq %r12, 32(%rdi)
  movq %r13, 40(%rdi)
  addq $40, %rsp
  .cfi_def_cfa %rsp, 8
  retq
FASTP_END fastp384_x86_sqr

/* The product with the registers of the caller saved. */
FASTP_TEXT fastp384_fe_mul_x86
  .p2align 6
FASTP_LOCAL fastp384_fe_mul_x86
  pushq %rbx
  .cfi_def_cfa %rsp, 16
  .cfi_offset %rbx, -16
  vmovq %rbx, %xmm14
  pushq %rbp
  .cfi_def_cfa %rsp, 24
  .cfi_offset %rbp, -24
  vpinsrq $1, %rbp, %xmm14, %xmm14
  pushq %r12
  .cfi_def_cfa %rsp, 32
  .cfi_offset %r12, -32
  vmovq %r12, %xmm13
  pushq %r13
  .cfi_def_cfa %rsp, 40
  .cfi_offset %r13, -40
  vpinsrq $1, %r13, %xmm13, %xmm13
  pushq %r14
  .cfi_def_cfa %rsp, 48
  .cfi_offset %r14, -48
  vmovq %r14, %xmm12
  pushq %r15
  .cfi_def_cfa %rsp, 56
  .cfi_offset %r15, -56
  vpinsrq $1, %r15, %xmm12, %xmm12
  leaq -8(%rsp), %rsp
  .cfi_def_cfa %rsp, 64
  callq fastp384_x86_mul
  leaq 8(%rsp), %rsp
  .cfi_def_cfa %rsp, 56
  vpextrq $1, %xmm12, %r15
  vmovq %xmm12, %r14
  vpextrq $1, %xmm13, %r13
  vmovq %xmm13, %r12
  vpextrq $1, %xmm14, %rbp
  vmovq %xmm14, %rbx
  leaq 48(%rsp), %rsp
  .cfi_def_cfa %rsp, 8
  .cfi_restore %rbx
  .cfi_restore %r15
  .cfi_restore %r14
  .cfi_restore %r13
  .cfi_restore %r12
  .cfi_restore %rbp
  retq
FASTP_END fastp384_fe_mul_x86

/* The square, likewise. */
FASTP_TEXT fastp384_fe_sqr_x86
  .p2align 6
FASTP_LOCAL fastp384_fe_sqr_x86
  pushq %rbx
  .cfi_def_cfa %rsp, 16
  .cfi_offset %rbx, -16
  vmovq %rbx, %xmm14
  pushq %rbp
  .cfi_def_cfa %rsp, 24
  .cfi_offset %rbp, -24
  vpinsrq $1, %rbp, %xmm14, %xmm14
  pushq %r12
  .cfi_def_cfa %rsp, 32
  .cfi_offset %r12, -32
  vmovq %r12, %xmm13
  pushq %r13
  .cfi_def_cfa %rsp, 40
  .cfi_offset %r13, -40
  vpinsrq $1, %r13, %xmm13, %xmm13
  pushq %r14
  .cfi_def_cfa %rsp, 48
  .cfi_offset %r14, -48
  vmovq %r14, %xmm12
  pushq %r15
  .cfi_def_cfa %rsp, 56
  .cfi_offset %r15, -56
  vpinsrq $1, %r15, %xmm12, %xmm12
  leaq -8(%rsp), %rsp
  .cfi_def_cfa %rsp, 64
  callq fastp384_x86_sqr
  leaq 8(%rsp), %rsp
  .cfi_def_cfa %rsp, 56
  vpextrq $1, %xmm12, %r15
  vmovq %xmm12, %r14
  vpextrq $1, %xmm13, %r13
  vmovq %xmm13, %r12
  vpextrq $1, %xmm14, %rbp
  vmovq %xmm14, %rbx
  leaq 48(%rsp), %rsp
  .cfi_def_cfa %rsp, 8
  .cfi_restore %rbx
  .cfi_restore %r15
  .cfi_restore %r14
  .cfi_restore %r13
  .cfi_restore %r12
  .cfi_restore %rbp
  retq
FASTP_END fastp384_fe_sqr_x86

/* a + b, and a + b - p unless that borrows from the seventh word. */
FASTP_TEXT fastp384_fe_add_x86
  .p2align 6
FASTP_LOCAL fastp384_fe_add_x86
  pushq %rbx
  .cfi_def_cfa %rsp, 16
  .cfi_offset %rbx, -16
  vmovq %rbx, %xmm15
  pushq %rbp
  .cfi_def_cfa %rsp, 24
  .cfi_offset %rbp, -24
  vpinsrq $1, %rbp, %xmm15, %xmm15
  pushq %r12
  .cfi_def_cfa %rsp, 32
  .cfi_offset %r12, -32
  vmovq %r12, %xmm14
  pushq %r13
  .cfi_def_cfa %rsp, 40
  .cfi_offset %r13, -40
  vpinsrq $1, %r13, %xmm14, %xmm14
  pushq %r14
  .cfi_def_cfa %rsp, 48
  .cfi_offset %r14, -48
  vmovq %r14, %xmm13
  movq %rdx, %r10
  movq 0(,%rsi,1), %rax
  addq (%r10), %rax
  movq 8(,%rsi,1), %rcx
  adcq 8(%r10), %rcx
  movq 16(,%rsi,1), %r8
  adcq 16(%r10), %r8
  movq 24(,%rsi,1), %r9
  adcq 24(%r10), %r9
  movq 32(,%rsi,1), %r11
  adcq 32(%r10), %r11
  movq 40(,%rsi,1), %rsi
  adcq 40(%r10), %rsi
  movl $0, %r10d
  setb %r10b
  movl $4294967295, %edx
  movq %rax, %rbx
  subq %rdx, %rbx
  movq %rcx, %rdx
  sbbq Lp384_cffffffff00000000(%rip), %rdx
  movq %r8, %rbp
  sbbq $-2, %rbp
  movq %r9, %r12
  sbbq $-1, %r12
  movq %r11, %r13
  sbbq $-1, %r13
  movq %rsi, %r14
  sbbq $-1, %r14
  sbbq $0, %r10
  sbbq %r10, %r10
  testq %r10, %r10
  cmovneq %rax, %rbx
  cmovneq %rcx, %rdx
  cmovneq %r8, %rbp
  cmovneq %r9, %r12
  cmovneq %r11, %r13
  cmovneq %rsi, %r14
  movq %rbx, (%rdi)
  movq %rdx, 8(%rdi)
  movq %rbp, 16(%rdi)
  movq %r12, 24(%rdi)
  movq %r13, 32(%rdi)
  movq %r14, 40(%rdi)
  vmovq %xmm13, %r14
  vpextrq $1, %xmm14, %r13
  vmovq %xmm14, %r12
  vpextrq $1, %xmm15, %rbp
  vmovq %xmm15, %rbx
  leaq 40(%rsp), %rsp
  .cfi_def_cfa %rsp, 8
  .cfi_restore %rbx
  .cfi_restore %r14
  .cfi_restore %r13
  .cfi_restore %r12
  .cfi_restore %rbp
  retq
FASTP_END fastp384_fe_add_x86

/* a - b, plus the words of p under the mask of the borrow. */
FASTP_TEXT fastp384_fe_sub_x86
  .p2align 6
FASTP_LOCAL fastp384_fe_sub_x86
  pushq %rbx
  .cfi_def_cfa %rsp, 16
  .cfi_offset %rbx, -16
  vmovq %rbx, %xmm15
  pushq %rbp
  .cfi_def_cfa %rsp, 24
  .cfi_offset %rbp, -24
  vpinsrq $1, %rbp, %xmm15, %xmm15
  movq %rdx, %r10
  movq 0(,%rsi,1), %rax
  subq (%r10), %rax
  movq 8(,%rsi,1), %rcx
  sbbq 8(%r10), %rcx
  movq 16(,%rsi,1), %r8
  sbbq 16(%r10), %r8
  movq 24(,%rsi,1), %r9
  sbbq 24(%r10), %r9
  movq 32(,%rsi,1), %r11
  sbbq 32(%r10), %r11
  movq 40(,%rsi,1), %rsi
  sbbq 40(%r10), %rsi
  sbbq %r10, %r10
  movl %r10d, %edx
  movq %r10, %rbx
  andq Lp384_cffffffff00000000(%rip), %rbx
  movq %r10, %rbp
  andq $-2, %rbp
  addq %rdx, %rax
  adcq %rbx, %rcx
  adcq %rbp, %r8
  adcq %r10, %r9
  adcq %r10, %r11
  adcq %r10, %rsi
  movq %rax, (%rdi)
  movq %rcx, 8(%rdi)
  movq %r8, 16(%rdi)
  movq %r9, 24(%rdi)
  movq %r11, 32(%rdi)
  movq %rsi, 40(%rdi)
  vpextrq $1, %xmm15, %rbp
  vmovq %xmm15, %rbx
  leaq 16(%rsp), %rsp
  .cfi_def_cfa %rsp, 8
  .cfi_restore %rbx
  .cfi_restore %rbp
  retq
FASTP_END fastp384_fe_sub_x86

/* A copy. */
FASTP_TEXT fastp384_fe_from_words_x86
  .p2align 6
FASTP_LOCAL fastp384_fe_from_words_x86
  vmovdqu (%rsi), %xmm0
  vmovdqu %xmm0, (%rdi)
  vmovdqu 16(%rsi), %xmm0
  vmovdqu %xmm0, 16(%rdi)
  vmovdqu 32(%rsi), %xmm0
  vmovdqu %xmm0, 32(%rdi)
  retq
FASTP_END fastp384_fe_from_words_x86

/* Six byte-swapping loads. */
FASTP_TEXT fastp384_words_from_bytes_x86
  .p2align 6
FASTP_LOCAL fastp384_words_from_bytes_x86
  movbeq 40(%rsi), %rax
  movbeq 32(%rsi), %rcx
  movbeq 24(%rsi), %r8
  movbeq 16(%rsi), %r9
  movbeq 8(%rsi), %r10
  movbeq (%rsi), %rsi
  movq %rax, (%rdi)
  movq %rcx, 8(%rdi)
  movq %r8, 16(%rdi)
  movq %r9, 24(%rdi)
  movq %r10, 32(%rdi)
  movq %rsi, 40(%rdi)
  retq
FASTP_END fastp384_words_from_bytes_x86

/* Six byte-swapping stores of the masked words. */
FASTP_TEXT fastp384_words_to_bytes_x86
  .p2align 6
FASTP_LOCAL fastp384_words_to_bytes_x86
  movq 0(,%rsi,1), %rax
  andq %rdx, %rax
  movq 8(,%rsi,1), %rcx
  andq %rdx, %rcx
  movq 16(,%rsi,1), %r8
  andq %rdx, %r8
  movq 24(,%rsi,1), %r9
  andq %rdx, %r9
  movq 32(,%rsi,1), %r10
  andq %rdx, %r10
  movq 40(,%rsi,1), %rsi
  andq %rdx, %rsi
  movbeq %rax, 40(%rdi)
  movbeq %rcx, 32(%rdi)
  movbeq %r8, 24(%rdi)
  movbeq %r9, 16(%rdi)
  movbeq %r10, 8(%rdi)
  movbeq %rsi, (%rdi)
  retq
FASTP_END fastp384_words_to_bytes_x86

FASTP_RODATA p384_words
  .p2align 3, 0x0
Lp384_cffffffff00000000:
  .quad 0xffffffff00000000

/* (r, a, n): r = a^(2^n), n >= 1. The kernel squares in place and keeps xmm0 to xmm14. */
FASTP_TEXT h2g384_sqrn_x86
  .p2align 6
FASTP_LOCAL h2g384_sqrn_x86
  SAVE
  vmovq %rdi, %xmm1
  vmovq %rdx, %xmm2
  vpcmpeqq %xmm3, %xmm3, %xmm3
  vmovq %xmm3, %xmm3
1:
  callq fastp384_x86_sqr
  vmovq %xmm1, %rdi
  movq %rdi, %rsi
  vpaddq %xmm3, %xmm2, %xmm2
  vptest %xmm2, %xmm2
  jne 1b
  RESTORE
  retq
FASTP_END h2g384_sqrn_x86

#ifndef BACKEND_IFMA
/* (r, a, n): the same for two elements, one after the other in memory, in turns. */
FASTP_TEXT h2g384_sqrn2_x86
  .p2align 6
FASTP_LOCAL h2g384_sqrn2_x86
  SAVE
  vmovq %rdi, %xmm1
  vmovq %rdx, %xmm2
  vpcmpeqq %xmm3, %xmm3, %xmm3
  vmovq %xmm3, %xmm3
  vmovq %rsi, %xmm4
1:
  callq fastp384_x86_sqr
  vmovq %xmm1, %rdi
  vmovq %xmm4, %rsi
  addq $48, %rdi
  addq $48, %rsi
  callq fastp384_x86_sqr
  vmovdqa %xmm1, %xmm4
  vmovq %xmm1, %rdi
  movq %rdi, %rsi
  vpaddq %xmm3, %xmm2, %xmm2
  vptest %xmm2, %xmm2
  jne 1b
  RESTORE
  retq
FASTP_END h2g384_sqrn2_x86
#endif

/* ---- P-521, nine limbs of 58 bits ---- */

/* rdi = r, rsi = a: r = a^2; a loose, r tight and apart from a. Changes all general registers but rsp, rdi and rsi.
 * As 2^(58 9) = 2 mod p, a product of limbs i and j falls into column i + j, or doubled into column i + j - 9. 45
 * products give nine columns of two words; one chain of carries follows, and what leaves limb 8 enters limbs 0 and
 * 1. The order of the instructions comes from a timed search. */
FASTP_TEXT fastp521_x86_sqr
  .p2align 6, 0x90
FASTP_LOCAL fastp521_x86_sqr
  subq $8, %rsp
  .cfi_def_cfa %rsp, 16
  movq 48(,%rsi,1), %rdx
  shlq %rdx
  mulxq 48(%rsi), %rbx, %rax
  shlq %rdx
  mulxq 56(%rsi), %r8, %rbp
  movq 0(,%rsi,1), %rdx
  mulxq %rdx, %r10, %r9
  shlq %rdx
  mulxq 8(%rsi), %r12, %r11
  mulxq 16(%rsi), %r14, %r13
  mulxq 24(%rsi), %rcx, %r15
  addq %rcx, %rbx
  adcq %r15, %rax
  mulxq 32(%rsi), %r15, %rcx
  addq %r15, %r8
  adcq %rcx, %rbp
  movq 8(,%rsi,1), %rdx
  mulxq %rdx, %rcx, %r15
  addq %rcx, %r14
  adcq %r15, %r13
  shlq %rdx
  mulxq 16(%rsi), %r15, %rcx
  addq %r15, %rbx
  adcq %rcx, %rax
  mulxq 24(%rsi), %rcx, %r15
  addq %rcx, %r8
  adcq %r15, %rbp
  shlq %rdx
  mulxq 64(%rsi), %r15, %rcx
  addq %r15, %r10
  adcq %rcx, %r9
  movq 16(,%rsi,1), %rdx
  mulxq %rdx, %rcx, %r15
  addq %rcx, %r8
  adcq %r15, %rbp
  shlq $2, %rdx
  mulxq 56(%rsi), %r15, %rcx
  addq %r15, %r10
  adcq %rcx, %r9
  mulxq 64(%rsi), %rcx, %r15
  addq %rcx, %r12
  adcq %r15, %r11
  movq 24(,%rsi,1), %rdx
  shlq $2, %rdx
  mulxq 48(%rsi), %r15, %rcx
  addq %r15, %r10
  adcq %rcx, %r9
  mulxq 56(%rsi), %rcx, %r15
  addq %rcx, %r12
  adcq %r15, %r11
  mulxq 64(%rsi), %r15, %rcx
  addq %r15, %r14
  adcq %rcx, %r13
  movq 32(,%rsi,1), %rdx
  shlq $2, %rdx
  mulxq 40(%rsi), %rcx, %r15
  addq %rcx, %r10
  adcq %r15, %r9
  mulxq 48(%rsi), %r15, %rcx
  addq %r15, %r12
  adcq %rcx, %r11
  mulxq 56(%rsi), %rcx, %r15
  addq %rcx, %r14
  adcq %r15, %r13
  mulxq 64(%rsi), %r15, %rcx
  addq %r15, %rbx
  adcq %rcx, %rax
  movq 40(,%rsi,1), %rdx
  shlq %rdx
  mulxq 40(%rsi), %rcx, %r15
  addq %rcx, %r12
  adcq %r15, %r11
  shlq %rdx
  mulxq 48(%rsi), %r15, %rcx
  addq %r15, %r14
  adcq %rcx, %r13
  mulxq 56(%rsi), %rcx, %r15
  addq %rcx, %rbx
  adcq %r15, %rax
  mulxq 64(%rsi), %r15, %rcx
  addq %r15, %r8
  adcq %rcx, %rbp
  movl $58, %edx
  bzhiq %rdx, %r10, %r15
  movq %r15, (%rdi)
  shrdq $58, %r9, %r10
  shrq $58, %r9
  addq %r10, %r12
  adcq %r9, %r11
  bzhiq %rdx, %r12, %rcx
  movq %rcx, 8(%rdi)
  shrdq $58, %r11, %r12
  shrq $58, %r11
  addq %r12, %r14
  adcq %r11, %r13
  bzhiq %rdx, %r14, %r15
  movq %r15, 16(%rdi)
  shrdq $58, %r13, %r14
  shrq $58, %r13
  addq %r14, %rbx
  adcq %r13, %rax
  bzhiq %rdx, %rbx, %r10
  movq %r10, 24(%rdi)
  shrdq $58, %rax, %rbx
  shrq $58, %rax
  addq %rbx, %r8
  adcq %rax, %rbp
  bzhiq %rdx, %r8, %r9
  movq %r9, 32(%rdi)
  shrdq $58, %rbp, %r8
  shrq $58, %rbp
  movq %r8, 40(%rdi)
  movq %rbp, 48(%rdi)
  movq 48(,%rsi,1), %rdx
  shlq $2, %rdx
  mulxq 64(%rsi), %r12, %rcx
  movq 56(,%rsi,1), %rdx
  shlq %rdx
  mulxq 56(%rsi), %r15, %r11
  addq %r15, %r12
  adcq %r11, %rcx
  shlq %rdx
  mulxq 64(%rsi), %r13, %r14
  movq 64(,%rsi,1), %rdx
  shlq %rdx
  mulxq 64(%rsi), %rbx, %r10
  movq 0(,%rsi,1), %rdx
  shlq %rdx
  mulxq 40(%rsi), %r9, %rax
  addq %r9, %r12
  adcq %rax, %rcx
  mulxq 48(%rsi), %rbp, %r8
  addq %rbp, %r13
  adcq %r8, %r14
  mulxq 56(%rsi), %r11, %r15
  addq %r11, %rbx
  adcq %r15, %r10
  mulxq 64(%rsi), %rax, %r9
  movq 8(,%rsi,1), %rdx
  shlq %rdx
  mulxq 32(%rsi), %r8, %rbp
  addq %r8, %r12
  adcq %rbp, %rcx
  mulxq 40(%rsi), %r15, %r11
  addq %r15, %r13
  adcq %r11, %r14
  mulxq 48(%rsi), %rbp, %r8
  addq %rbp, %rbx
  adcq %r8, %r10
  mulxq 56(%rsi), %r11, %r15
  addq %r11, %rax
  adcq %r15, %r9
  movq 16(,%rsi,1), %rdx
  shlq %rdx
  mulxq 24(%rsi), %r8, %rbp
  addq %r8, %r12
  adcq %rbp, %rcx
  mulxq 32(%rsi), %r15, %r11
  addq %r15, %r13
  adcq %r11, %r14
  mulxq 40(%rsi), %rbp, %r8
  addq %rbp, %rbx
  adcq %r8, %r10
  mulxq 48(%rsi), %r11, %r15
  addq %r11, %rax
  adcq %r15, %r9
  movq 24(,%rsi,1), %rdx
  mulxq %rdx, %r8, %rbp
  addq %r8, %r13
  adcq %rbp, %r14
  shlq %rdx
  mulxq 32(%rsi), %r15, %r11
  addq %r15, %rbx
  adcq %r11, %r10
  mulxq 40(%rsi), %rbp, %r8
  addq %rbp, %rax
  adcq %r8, %r9
  movq 32(,%rsi,1), %rdx
  mulxq %rdx, %r11, %r15
  addq %r11, %rax
  adcq %r15, %r9
  addq 40(%rdi), %r12
  adcq 48(%rdi), %rcx
  movl $58, %edx
  bzhiq %rdx, %r12, %rbp
  movq %rbp, 40(%rdi)
  shrdq $58, %rcx, %r12
  shrq $58, %rcx
  addq %r12, %r13
  adcq %rcx, %r14
  bzhiq %rdx, %r13, %r8
  movq %r8, 48(%rdi)
  shrdq $58, %r14, %r13
  shrq $58, %r14
  addq %r13, %rbx
  adcq %r14, %r10
  bzhiq %rdx, %rbx, %r11
  movq %r11, 56(%rdi)
  shrdq $58, %r10, %rbx
  shrq $58, %r10
  addq %rbx, %rax
  adcq %r10, %r9
  movl $57, %edx
  bzhiq %rdx, %rax, %r15
  movq %r15, 64(%rdi)
  shrdq $57, %r9, %rax
  shrq $57, %r9
  movl $58, %edx
  bzhiq %rdx, %rax, %rbp
  shrdq $58, %r9, %rax
  addq (%rdi), %rbp
  movq %rbp, %r12
  shrq $58, %r12
  bzhiq %rdx, %rbp, %rbp
  movq %rbp, (%rdi)
  addq %r12, %rax
  addq %rax, 8(%rdi)
  addq $8, %rsp
  .cfi_def_cfa %rsp, 8
  retq
FASTP_END fastp521_x86_sqr

/* rdi = r, rsi = a, rdx = b: r = a b; a, b loose, r tight and apart from both. Changes the same registers.
 * The columns are a Toeplitz matrix of the limbs of a times the vector b. Cut into 3 by 3 blocks, it takes six block
 * products in place of nine, 54 products of words: three of blocks by differences of pieces of b (signed, IMUL; kept
 * on the stack) and three of sums of blocks by pieces of b (MULX). The order of the instructions comes from a timed
 * search. */
  .p2align 6, 0x90
FASTP_LOCAL fastp521_x86_mul
  movq %rdx, %rcx
  subq $344, %rsp
  .cfi_def_cfa %rsp, 352
  movq (,%rcx,1), %rbx
  subq 48(%rcx), %rbx
  movq %rbx, 128(%rsp)
  movq 8(,%rcx,1), %rbp
  subq 56(%rcx), %rbp
  movq %rbp, 136(%rsp)
  movq 16(,%rcx,1), %r8
  subq 64(%rcx), %r8
  movq %r8, 144(%rsp)
  movq 64(,%rsi,1), %r9
  addq %r9, %r9
  movq %r9, 32(%rsp)
  movq 56(,%rsi,1), %r10
  addq %r10, %r10
  movq %r10, 24(%rsp)
  movq 24(,%rcx,1), %r11
  subq 48(%rcx), %r11
  movq %r11, 152(%rsp)
  movq 32(,%rcx,1), %r12
  subq 56(%rcx), %r12
  movq %r12, 160(%rsp)
  movq 40(,%rcx,1), %r13
  subq 64(%rcx), %r13
  movq %r13, 168(%rsp)
  movq 48(,%rsi,1), %r14
  addq %r14, %r14
  movq %r14, 16(%rsp)
  movq 40(,%rsi,1), %r15
  addq %r15, %r15
  movq %r15, 8(%rsp)
  movq 32(,%rsi,1), %rbx
  addq %rbx, %rbx
  movq %rbx, (%rsp)
  movq (,%rsi,1), %rbp
  movq 24(,%rsi,1), %r8
  movq 48(,%rsi,1), %r9
  addq %r8, %rbp
  addq %r9, %rbp
  movq %rbp, 104(%rsp)
  addq %r9, %rbp
  movq %rbp, 80(%rsp)
  addq %r8, %rbp
  movq %rbp, 56(%rsp)
  movq (,%rsi,1), %rax
  imulq 128(%rsp)
  movq %rax, %r10
  movq %rdx, %r11
  movl $0, %eax
  movq 32(%rsp,%rax,1), %rax
  imulq 136(%rsp)
  addq %rax, %r10
  adcq %rdx, %r11
  movl $0, %eax
  movq 24(%rsp,%rax,1), %rax
  imulq 144(%rsp)
  addq %rax, %r10
  adcq %rdx, %r11
  movq 8(,%rsi,1), %rax
  imulq 128(%rsp)
  movq %rax, %r12
  movq %rdx, %r13
  movq (,%rsi,1), %rax
  imulq 136(%rsp)
  addq %rax, %r12
  adcq %rdx, %r13
  movl $0, %eax
  movq 32(%rsp,%rax,1), %rax
  imulq 144(%rsp)
  addq %rax, %r12
  adcq %rdx, %r13
  movq 16(,%rsi,1), %rax
  imulq 128(%rsp)
  movq %rax, %r14
  movq %rdx, %r15
  movq 8(,%rsi,1), %rax
  imulq 136(%rsp)
  addq %rax, %r14
  adcq %rdx, %r15
  movq (,%rsi,1), %rax
  imulq 144(%rsp)
  addq %rax, %r14
  adcq %rdx, %r15
  movq %r10, 200(%rsp)
  movq %r11, 208(%rsp)
  movq %r12, 216(%rsp)
  movq %r13, 224(%rsp)
  movq %r14, 232(%rsp)
  movq %r15, 240(%rsp)
  movq 8(,%rsi,1), %rbx
  movq 32(,%rsi,1), %r9
  movq 56(,%rsi,1), %r8
  addq %r9, %rbx
  addq %r8, %rbx
  movq %rbx, 112(%rsp)
  leaq (%rbx,%rbx), %rbp
  movq %rbp, 40(%rsp)
  addq %r8, %rbx
  movq %rbx, 88(%rsp)
  addq %r9, %rbx
  movq %rbx, 64(%rsp)
  movl $0, %eax
  movq 16(%rsp,%rax,1), %rax
  imulq 152(%rsp)
  addq %rax, %r10
  adcq %rdx, %r11
  movl $0, %eax
  movq 8(%rsp,%rax,1), %rax
  imulq 160(%rsp)
  addq %rax, %r10
  adcq %rdx, %r11
  movl $0, %eax
  movq (%rsp,%rax,1), %rax
  imulq 168(%rsp)
  addq %rax, %r10
  adcq %rdx, %r11
  movl $0, %eax
  movq 24(%rsp,%rax,1), %rax
  imulq 152(%rsp)
  addq %rax, %r12
  adcq %rdx, %r13
  movl $0, %eax
  movq 16(%rsp,%rax,1), %rax
  imulq 160(%rsp)
  addq %rax, %r12
  adcq %rdx, %r13
  movq 16(,%rsi,1), %rbp
  movq 40(,%rsi,1), %r8
  movq 64(,%rsi,1), %r9
  addq %r8, %rbp
  addq %r9, %rbp
  movq %rbp, 120(%rsp)
  leaq (%rbp,%rbp), %rbx
  movq %rbx, 48(%rsp)
  addq %r9, %rbp
  movq %rbp, 96(%rsp)
  addq %r8, %rbp
  movq %rbp, 72(%rsp)
  movl $0, %eax
  movq 8(%rsp,%rax,1), %rax
  imulq 168(%rsp)
  addq %rax, %r12
  adcq %rdx, %r13
  movl $0, %eax
  movq 32(%rsp,%rax,1), %rax
  imulq 152(%rsp)
  addq %rax, %r14
  adcq %rdx, %r15
  movl $0, %eax
  movq 24(%rsp,%rax,1), %rax
  imulq 160(%rsp)
  addq %rax, %r14
  adcq %rdx, %r15
  movl $0, %eax
  movq 16(%rsp,%rax,1), %rax
  imulq 168(%rsp)
  addq %rax, %r14
  adcq %rdx, %r15
  movq %r10, 248(%rsp)
  movq %r11, 256(%rsp)
  movq %r12, 264(%rsp)
  movq %r13, 272(%rsp)
  movq %r14, 280(%rsp)
  movq %r15, 288(%rsp)
  movq (,%rcx,1), %rbx
  subq 24(%rcx), %rbx
  movq %rbx, 176(%rsp)
  movq 48(,%rcx,1), %rdx
  mulxq 56(%rsp), %rax, %r9
  addq %rax, %r10
  adcq %r9, %r11
  mulxq 64(%rsp), %rax, %r8
  addq %rax, %r12
  adcq %r8, %r13
  mulxq 72(%rsp), %rax, %rbp
  addq %rax, %r14
  adcq %rbp, %r15
  movq 8(,%rcx,1), %rbx
  subq 32(%rcx), %rbx
  movq %rbx, 184(%rsp)
  movq 56(,%rcx,1), %rdx
  mulxq 48(%rsp), %rax, %r9
  addq %rax, %r10
  adcq %r9, %r11
  mulxq 56(%rsp), %rax, %r8
  addq %rax, %r12
  adcq %r8, %r13
  mulxq 64(%rsp), %rax, %rbp
  addq %rax, %r14
  adcq %rbp, %r15
  movq 16(,%rcx,1), %rbx
  subq 40(%rcx), %rbx
  movq %rbx, 192(%rsp)
  movq 64(,%rcx,1), %rdx
  mulxq 40(%rsp), %rax, %r9
  addq %rax, %r10
  adcq %r9, %r11
  mulxq 48(%rsp), %rax, %r8
  addq %rax, %r12
  adcq %r8, %r13
  mulxq 56(%rsp), %rax, %rbp
  addq %rax, %r14
  adcq %rbp, %r15
  movl $58, %edx
  bzhiq %rdx, %r10, %rax
  movq %rax, (%rdi)
  shrdq $58, %r11, %r10
  shrq $58, %r11
  addq %r10, %r12
  adcq %r11, %r13
  bzhiq %rdx, %r12, %rax
  movq %rax, 8(%rdi)
  shrdq $58, %r13, %r12
  shrq $58, %r13
  addq %r12, %r14
  adcq %r13, %r15
  bzhiq %rdx, %r14, %rax
  movq %rax, 16(%rdi)
  shrdq $58, %r15, %r14
  shrq $58, %r15
  movq %r14, 24(%rdi)
  movq %r15, 32(%rdi)
  movq 24(,%rsi,1), %rax
  imulq 176(%rsp)
  addq 200(%rsp), %rax
  adcq 208(%rsp), %rdx
  movq %rax, %rbx
  movq %rdx, %r9
  movq 16(,%rsi,1), %rax
  imulq 184(%rsp)
  addq %rax, %rbx
  adcq %rdx, %r9
  movq 8(,%rsi,1), %rax
  imulq 192(%rsp)
  addq %rax, %rbx
  adcq %rdx, %r9
  movq 32(,%rsi,1), %rax
  imulq 176(%rsp)
  addq 216(%rsp), %rax
  adcq 224(%rsp), %rdx
  movq %rax, %r8
  movq %rdx, %rbp
  movq 24(,%rsi,1), %rax
  imulq 184(%rsp)
  addq %rax, %r8
  adcq %rdx, %rbp
  movq 16(,%rsi,1), %rax
  imulq 192(%rsp)
  addq %rax, %r8
  adcq %rdx, %rbp
  movq 40(,%rsi,1), %rax
  imulq 176(%rsp)
  addq 232(%rsp), %rax
  adcq 240(%rsp), %rdx
  movq %rax, %r10
  movq %rdx, %r11
  movq 32(,%rsi,1), %rax
  imulq 184(%rsp)
  addq %rax, %r10
  adcq %rdx, %r11
  movq 24(,%rsi,1), %rax
  imulq 192(%rsp)
  addq %rax, %r10
  adcq %rdx, %r11
  movq %rbx, 296(%rsp)
  movq %r9, 304(%rsp)
  movq %r8, 312(%rsp)
  movq %rbp, 320(%rsp)
  movq %r10, 328(%rsp)
  movq %r11, 336(%rsp)
  subq 248(%rsp), %rbx
  sbbq 256(%rsp), %r9
  subq 264(%rsp), %r8
  sbbq 272(%rsp), %rbp
  subq 280(%rsp), %r10
  sbbq 288(%rsp), %r11
  movq 24(,%rcx,1), %rdx
  mulxq 80(%rsp), %rax, %r12
  addq %rax, %rbx
  adcq %r12, %r9
  mulxq 88(%rsp), %rax, %r13
  addq %rax, %r8
  adcq %r13, %rbp
  mulxq 96(%rsp), %rax, %r14
  addq %rax, %r10
  adcq %r14, %r11
  movq 32(,%rcx,1), %rdx
  mulxq 72(%rsp), %rax, %r15
  addq %rax, %rbx
  adcq %r15, %r9
  mulxq 80(%rsp), %rax, %r12
  addq %rax, %r8
  adcq %r12, %rbp
  mulxq 88(%rsp), %rax, %r13
  addq %rax, %r10
  adcq %r13, %r11
  movq 40(,%rcx,1), %rdx
  mulxq 64(%rsp), %rax, %r14
  addq %rax, %rbx
  adcq %r14, %r9
  mulxq 72(%rsp), %rax, %r15
  addq %rax, %r8
  adcq %r15, %rbp
  mulxq 80(%rsp), %rax, %r12
  addq %rax, %r10
  adcq %r12, %r11
  movl $58, %edx
  addq 24(%rdi), %rbx
  adcq 32(%rdi), %r9
  bzhiq %rdx, %rbx, %rax
  movq %rax, 24(%rdi)
  shrdq $58, %r9, %rbx
  shrq $58, %r9
  addq %rbx, %r8
  adcq %r9, %rbp
  bzhiq %rdx, %r8, %rax
  movq %rax, 32(%rdi)
  shrdq $58, %rbp, %r8
  shrq $58, %rbp
  addq %r8, %r10
  adcq %rbp, %r11
  bzhiq %rdx, %r10, %rax
  movq %rax, 40(%rdi)
  shrdq $58, %r11, %r10
  shrq $58, %r11
  movq %r10, 48(%rdi)
  movq %r11, 56(%rdi)
  movq (,%rcx,1), %rdx
  mulxq 104(%rsp), %r14, %r13
  mulxq 112(%rsp), %r12, %r15
  mulxq 120(%rsp), %r9, %rbx
  movq 8(,%rcx,1), %rdx
  mulxq 96(%rsp), %rax, %r8
  addq %rax, %r14
  adcq %r8, %r13
  mulxq 104(%rsp), %rax, %rbp
  addq %rax, %r12
  adcq %rbp, %r15
  mulxq 112(%rsp), %rax, %r10
  addq %rax, %r9
  adcq %r10, %rbx
  movq 16(,%rcx,1), %rdx
  mulxq 88(%rsp), %rax, %r11
  addq %rax, %r14
  adcq %r11, %r13
  mulxq 96(%rsp), %rax, %r8
  addq %rax, %r12
  adcq %r8, %r15
  mulxq 104(%rsp), %rax, %rbp
  addq %rax, %r9
  adcq %rbp, %rbx
  subq 296(%rsp), %r14
  sbbq 304(%rsp), %r13
  subq 312(%rsp), %r12
  sbbq 320(%rsp), %r15
  subq 328(%rsp), %r9
  sbbq 336(%rsp), %rbx
  movl $58, %edx
  addq 48(%rdi), %r14
  adcq 56(%rdi), %r13
  bzhiq %rdx, %r14, %rax
  movq %rax, 48(%rdi)
  shrdq $58, %r13, %r14
  shrq $58, %r13
  addq %r14, %r12
  adcq %r13, %r15
  bzhiq %rdx, %r12, %rax
  movq %rax, 56(%rdi)
  shrdq $58, %r15, %r12
  shrq $58, %r15
  addq %r12, %r9
  adcq %r15, %rbx
  movl $57, %eax
  bzhiq %rax, %r9, %rax
  movq %rax, 64(%rdi)
  shrdq $57, %rbx, %r9
  shrq $57, %rbx
  bzhiq %rdx, %r9, %r10
  shrdq $58, %rbx, %r9
  addq (%rdi), %r10
  movq %r10, %r11
  shrq $58, %r11
  bzhiq %rdx, %r10, %r10
  movq %r10, (%rdi)
  addq %r11, %r9
  addq %r9, 8(%rdi)
  addq $344, %rsp
  .cfi_def_cfa %rsp, 8
  retq
FASTP_END fastp521_x86_mul

/* The product with the registers of the caller saved. */
FASTP_TEXT fastp521_fe_mul_x86
  .p2align 6
FASTP_LOCAL fastp521_fe_mul_x86
  pushq %rbx
  .cfi_def_cfa %rsp, 16
  .cfi_offset %rbx, -16
  vmovq %rbx, %xmm15
  pushq %rbp
  .cfi_def_cfa %rsp, 24
  .cfi_offset %rbp, -24
  vpinsrq $1, %rbp, %xmm15, %xmm15
  pushq %r12
  .cfi_def_cfa %rsp, 32
  .cfi_offset %r12, -32
  vmovq %r12, %xmm14
  pushq %r13
  .cfi_def_cfa %rsp, 40
  .cfi_offset %r13, -40
  vpinsrq $1, %r13, %xmm14, %xmm14
  pushq %r14
  .cfi_def_cfa %rsp, 48
  .cfi_offset %r14, -48
  vmovq %r14, %xmm13
  pushq %r15
  .cfi_def_cfa %rsp, 56
  .cfi_offset %r15, -56
  vpinsrq $1, %r15, %xmm13, %xmm13
  leaq -8(%rsp), %rsp
  .cfi_def_cfa %rsp, 64
  callq fastp521_x86_mul
  leaq 8(%rsp), %rsp
  .cfi_def_cfa %rsp, 56
  vpextrq $1, %xmm13, %r15
  vmovq %xmm13, %r14
  vpextrq $1, %xmm14, %r13
  vmovq %xmm14, %r12
  vpextrq $1, %xmm15, %rbp
  vmovq %xmm15, %rbx
  leaq 48(%rsp), %rsp
  .cfi_def_cfa %rsp, 8
  .cfi_restore %rbx
  .cfi_restore %r15
  .cfi_restore %r14
  .cfi_restore %r13
  .cfi_restore %r12
  .cfi_restore %rbp
  retq
FASTP_END fastp521_fe_mul_x86

/* The square, likewise. */
FASTP_TEXT fastp521_fe_sqr_x86
  .p2align 6
FASTP_LOCAL fastp521_fe_sqr_x86
  pushq %rbx
  .cfi_def_cfa %rsp, 16
  .cfi_offset %rbx, -16
  vmovq %rbx, %xmm15
  pushq %rbp
  .cfi_def_cfa %rsp, 24
  .cfi_offset %rbp, -24
  vpinsrq $1, %rbp, %xmm15, %xmm15
  pushq %r12
  .cfi_def_cfa %rsp, 32
  .cfi_offset %r12, -32
  vmovq %r12, %xmm14
  pushq %r13
  .cfi_def_cfa %rsp, 40
  .cfi_offset %r13, -40
  vpinsrq $1, %r13, %xmm14, %xmm14
  pushq %r14
  .cfi_def_cfa %rsp, 48
  .cfi_offset %r14, -48
  vmovq %r14, %xmm13
  pushq %r15
  .cfi_def_cfa %rsp, 56
  .cfi_offset %r15, -56
  vpinsrq $1, %r15, %xmm13, %xmm13
  leaq -8(%rsp), %rsp
  .cfi_def_cfa %rsp, 64
  callq fastp521_x86_sqr
  leaq 8(%rsp), %rsp
  .cfi_def_cfa %rsp, 56
  vpextrq $1, %xmm13, %r15
  vmovq %xmm13, %r14
  vpextrq $1, %xmm14, %r13
  vmovq %xmm14, %r12
  vpextrq $1, %xmm15, %rbp
  vmovq %xmm15, %rbx
  leaq 48(%rsp), %rsp
  .cfi_def_cfa %rsp, 8
  .cfi_restore %rbx
  .cfi_restore %r15
  .cfi_restore %r14
  .cfi_restore %r13
  .cfi_restore %r12
  .cfi_restore %rbp
  retq
FASTP_END fastp521_fe_sqr_x86

/* Limb by limb, without carries. */
FASTP_TEXT fastp521_fe_add_x86
  .p2align 6
FASTP_LOCAL fastp521_fe_add_x86
  movq %rdx, %r10
  movq 0(,%rsi,1), %rax
  addq (%r10), %rax
  movq %rax, (%rdi)
  movq 8(,%rsi,1), %rax
  addq 8(%r10), %rax
  movq %rax, 8(%rdi)
  movq 16(,%rsi,1), %rax
  addq 16(%r10), %rax
  movq %rax, 16(%rdi)
  movq 24(,%rsi,1), %rax
  addq 24(%r10), %rax
  movq %rax, 24(%rdi)
  movq 32(,%rsi,1), %rax
  addq 32(%r10), %rax
  movq %rax, 32(%rdi)
  movq 40(,%rsi,1), %rax
  addq 40(%r10), %rax
  movq %rax, 40(%rdi)
  movq 48(,%rsi,1), %rax
  addq 48(%r10), %rax
  movq %rax, 48(%rdi)
  movq 56(,%rsi,1), %rax
  addq 56(%r10), %rax
  movq %rax, 56(%rdi)
  movq 64(,%rsi,1), %rax
  addq 64(%r10), %rax
  movq %rax, 64(%rdi)
  retq
FASTP_END fastp521_fe_add_x86

/* a + 2 p - b limb by limb; each limb of 2 p is above that of a tight b. */
FASTP_TEXT fastp521_fe_sub_x86
  .p2align 6
FASTP_LOCAL fastp521_fe_sub_x86
  movq %rdx, %r10
  movq 0(,%rsi,1), %rax
  addq Lp521_c7fffffffffffffe(%rip), %rax
  subq (%r10), %rax
  movq %rax, (%rdi)
  movq 8(,%rsi,1), %rax
  addq Lp521_c7fffffffffffffe(%rip), %rax
  subq 8(%r10), %rax
  movq %rax, 8(%rdi)
  movq 16(,%rsi,1), %rax
  addq Lp521_c7fffffffffffffe(%rip), %rax
  subq 16(%r10), %rax
  movq %rax, 16(%rdi)
  movq 24(,%rsi,1), %rax
  addq Lp521_c7fffffffffffffe(%rip), %rax
  subq 24(%r10), %rax
  movq %rax, 24(%rdi)
  movq 32(,%rsi,1), %rax
  addq Lp521_c7fffffffffffffe(%rip), %rax
  subq 32(%r10), %rax
  movq %rax, 32(%rdi)
  movq 40(,%rsi,1), %rax
  addq Lp521_c7fffffffffffffe(%rip), %rax
  subq 40(%r10), %rax
  movq %rax, 40(%rdi)
  movq 48(,%rsi,1), %rax
  addq Lp521_c7fffffffffffffe(%rip), %rax
  subq 48(%r10), %rax
  movq %rax, 48(%rdi)
  movq 56(,%rsi,1), %rax
  addq Lp521_c7fffffffffffffe(%rip), %rax
  subq 56(%r10), %rax
  movq %rax, 56(%rdi)
  movq 64(,%rsi,1), %rax
  addq Lp521_c3fffffffffffffe(%rip), %rax
  subq 64(%r10), %rax
  movq %rax, 64(%rdi)
  retq
FASTP_END fastp521_fe_sub_x86

/* Limb i is bits 58 i to 58 i + 57, by double shifts. */
FASTP_TEXT fastp521_fe_from_words_x86
  .p2align 6
FASTP_LOCAL fastp521_fe_from_words_x86
  pushq %rbx
  .cfi_def_cfa %rsp, 16
  .cfi_offset %rbx, -16
  vmovq %rbx, %xmm15
  pushq %rbp
  .cfi_def_cfa %rsp, 24
  .cfi_offset %rbp, -24
  vpinsrq $1, %rbp, %xmm15, %xmm15
  pushq %r12
  .cfi_def_cfa %rsp, 32
  .cfi_offset %r12, -32
  vmovq %r12, %xmm14
  movq 0(,%rsi,1), %rax
  andq Lp521_c3ffffffffffffff(%rip), %rax
  movq 0(,%rsi,1), %rcx
  movq 8(,%rsi,1), %r8
  shrdq $58, %r8, %rcx
  andq Lp521_c3ffffffffffffff(%rip), %rcx
  movq 16(,%rsi,1), %r9
  shrdq $52, %r9, %r8
  andq Lp521_c3ffffffffffffff(%rip), %r8
  movq 24(,%rsi,1), %r10
  shrdq $46, %r10, %r9
  andq Lp521_c3ffffffffffffff(%rip), %r9
  movq 32(,%rsi,1), %r11
  shrdq $40, %r11, %r10
  andq Lp521_c3ffffffffffffff(%rip), %r10
  movq 40(,%rsi,1), %rdx
  shrdq $34, %rdx, %r11
  andq Lp521_c3ffffffffffffff(%rip), %r11
  movq 48(,%rsi,1), %rbx
  shrdq $28, %rbx, %rdx
  andq Lp521_c3ffffffffffffff(%rip), %rdx
  movq 56(,%rsi,1), %rbp
  shrdq $22, %rbp, %rbx
  andq Lp521_c3ffffffffffffff(%rip), %rbx
  movq 64(,%rsi,1), %r12
  shrdq $16, %r12, %rbp
  andq Lp521_c1ffffffffffffff(%rip), %rbp
  movq %rax, (%rdi)
  movq %rcx, 8(%rdi)
  movq %r8, 16(%rdi)
  movq %r9, 24(%rdi)
  movq %r10, 32(%rdi)
  movq %r11, 40(%rdi)
  movq %rdx, 48(%rdi)
  movq %rbx, 56(%rdi)
  movq %rbp, 64(%rdi)
  vmovq %xmm14, %r12
  vpextrq $1, %xmm15, %rbp
  vmovq %xmm15, %rbx
  leaq 24(%rsp), %rsp
  .cfi_def_cfa %rsp, 8
  .cfi_restore %rbx
  .cfi_restore %r12
  .cfi_restore %rbp
  retq
FASTP_END fastp521_fe_from_words_x86

/* Eight byte-swapping loads and the two leading bytes. */
FASTP_TEXT fastp521_words_from_bytes_x86
  .p2align 6
FASTP_LOCAL fastp521_words_from_bytes_x86
  pushq %rbx
  .cfi_def_cfa %rsp, 16
  .cfi_offset %rbx, -16
  vmovq %rbx, %xmm15
  pushq %rbp
  .cfi_def_cfa %rsp, 24
  .cfi_offset %rbp, -24
  vpinsrq $1, %rbp, %xmm15, %xmm15
  movbeq 58(%rsi), %rax
  movbeq 50(%rsi), %rcx
  movbeq 42(%rsi), %r8
  movbeq 34(%rsi), %r9
  movbeq 26(%rsi), %r10
  movbeq 18(%rsi), %r11
  movbeq 10(%rsi), %rdx
  movbeq 2(%rsi), %rbx
  movzbl 0(,%rsi,1), %ebp
  shlq $8, %rbp
  movzbl 1(,%rsi,1), %esi
  orq %rsi, %rbp
  movq %rax, (%rdi)
  movq %rcx, 8(%rdi)
  movq %r8, 16(%rdi)
  movq %r9, 24(%rdi)
  movq %r10, 32(%rdi)
  movq %r11, 40(%rdi)
  movq %rdx, 48(%rdi)
  movq %rbx, 56(%rdi)
  movq %rbp, 64(%rdi)
  vpextrq $1, %xmm15, %rbp
  vmovq %xmm15, %rbx
  leaq 16(%rsp), %rsp
  .cfi_def_cfa %rsp, 8
  .cfi_restore %rbx
  .cfi_restore %rbp
  retq
FASTP_END fastp521_words_from_bytes_x86

/* The reverse, of the masked words. */
FASTP_TEXT fastp521_words_to_bytes_x86
  .p2align 6
FASTP_LOCAL fastp521_words_to_bytes_x86
  pushq %rbx
  .cfi_def_cfa %rsp, 16
  .cfi_offset %rbx, -16
  vmovq %rbx, %xmm15
  pushq %rbp
  .cfi_def_cfa %rsp, 24
  .cfi_offset %rbp, -24
  vpinsrq $1, %rbp, %xmm15, %xmm15
  movq 0(,%rsi,1), %rax
  andq %rdx, %rax
  movq 8(,%rsi,1), %rcx
  andq %rdx, %rcx
  movq 16(,%rsi,1), %r8
  andq %rdx, %r8
  movq 24(,%rsi,1), %r9
  andq %rdx, %r9
  movq 32(,%rsi,1), %r10
  andq %rdx, %r10
  movq 40(,%rsi,1), %r11
  andq %rdx, %r11
  movq 48(,%rsi,1), %rbx
  andq %rdx, %rbx
  movq 56(,%rsi,1), %rbp
  andq %rdx, %rbp
  movq 64(,%rsi,1), %rsi
  andq %rdx, %rsi
  movbeq %rax, 58(%rdi)
  movbeq %rcx, 50(%rdi)
  movbeq %r8, 42(%rdi)
  movbeq %r9, 34(%rdi)
  movbeq %r10, 26(%rdi)
  movbeq %r11, 18(%rdi)
  movbeq %rbx, 10(%rdi)
  movbeq %rbp, 2(%rdi)
  movq %rsi, %rax
  shrq $8, %rax
  andq $255, %rax
  movb %al, (%rdi)
  andq $255, %rsi
  movb %sil, 1(%rdi)
  vpextrq $1, %xmm15, %rbp
  vmovq %xmm15, %rbx
  leaq 16(%rsp), %rsp
  .cfi_def_cfa %rsp, 8
  .cfi_restore %rbx
  .cfi_restore %rbp
  retq
FASTP_END fastp521_words_to_bytes_x86

/* (r, a, n): r = a^(4^n), n >= 1; a tight, all nine limbs of r at most 2^58 + 31.
 * A turn squares twice as fastp521_x86_sqr does, from the bottom of the frame to the limbs above it and back,
 * without a call. The count lies at 168(%rsp) and is tested in xmm0. The order of the instructions comes from a
 * timed search. */
FASTP_TEXT h2g521_sqr2n_x86
  .p2align 6
FASTP_LOCAL h2g521_sqr2n_x86
  SAVE
  callq 1f
  RESTORE
  retq
1:
  subq $184, %rsp
  .cfi_adjust_cfa_offset 184
  vmovq %rdi, %xmm15
  movq %rdx, 168(%rsp)
  vmovdqu (%rsi), %xmm0
  vmovdqu 16(%rsi), %xmm1
  vmovdqu 32(%rsi), %xmm2
  vmovdqu 48(%rsi), %xmm3
  vmovq 64(%rsi), %xmm4
  vmovdqu %xmm0, (%rsp)
  vmovdqu %xmm1, 16(%rsp)
  vmovdqu %xmm2, 32(%rsp)
  vmovdqu %xmm3, 48(%rsp)
  vmovq %xmm4, 64(%rsp)
  leaq 128(%rsp), %rdi
  movl $58, %r15d
  jmp Lp521_x86_loop
  .p2align 6, 0x90
Lp521_x86_loop:
  movq -112(,%rdi,1), %rdx
  mulxq %rdx, %rax, %rcx
  movq -104(,%rdi,1), %rdx
  mulxq %rdx, %rbx, %rbp
  rorxq $63, -112(%rdi), %rdx
  mulxq -96(%rdi), %rsi, %r8
  clc
  adcq %rsi, %rbx
  adcq %r8, %rbp
  rorxq $62, -88(%rdi), %rdx
  mulxq -96(%rdi), %rsi, %r8
  rorxq $63, -88(%rdi), %rdx
  mulxq -88(%rdi), %r9, %r10
  rorxq $62, -80(%rdi), %rdx
  mulxq -96(%rdi), %r11, %r12
  adcq %r11, %r9
  adcq %r12, %r10
  mulxq -104(%rdi), %r11, %r12
  clc
  adcq %r11, %rsi
  adcq %r12, %r8
  rorxq $62, -72(%rdi), %rdx
  mulxq -64(%rdi), %r11, %r12
  clc
  adcq %r11, %rbx
  adcq %r12, %rbp
  mulxq -88(%rdi), %r11, %r12
  mulxq -112(%rdi), %r13, %r14
  adcq %r13, %rsi
  adcq %r14, %r8
  mulxq -104(%rdi), %r13, %r14
  clc
  adcq %r13, %r9
  adcq %r14, %r10
  rorxq $63, -80(%rdi), %rdx
  mulxq -80(%rdi), %r13, %r14
  clc
  adcq %r13, %r11
  adcq %r14, %r12
  movq -128(,%rdi,1), %rdx
  mulxq %rdx, %r13, %r14
  adcq %r13, %rsi
  adcq %r14, %r8
  addq %rdx, %rdx
  mulxq -104(%rdi), %r13, %r14
  adcq %r13, %r11
  adcq %r14, %r12
  mulxq -80(%rdi), %r13, %r14
  adcq %r13, %rbx
  adcq %r14, %rbp
  rorxq $62, -64(%rdi), %rdx
  mulxq -88(%rdi), %r13, %r14
  clc
  adcq %r13, %rax
  adcq %r14, %rcx
  mulxq -96(%rdi), %r13, %r14
  adcq %r13, %r11
  adcq %r14, %r12
  mulxq -112(%rdi), %r13, %r14
  adcq %r13, %r9
  adcq %r14, %r10
  mulxq -120(%rdi), %r13, %r14
  adcq %r13, %rsi
  adcq %r14, %r8
  rorxq $63, -120(%rdi), %rdx
  mulxq -88(%rdi), %r13, %r14
  clc
  adcq %r13, %rbx
  adcq %r14, %rbp
  mulxq -128(%rdi), %r13, %r14
  adcq %r13, %r9
  adcq %r14, %r10
  bzhiq %r15, %rbx, %r13
  shrdq $58, %rbp, %rbx
  mulxq -104(%rdi), %rbp, %r14
  clc
  adcq %rbp, %rax
  adcq %r14, %rcx
  mulxq -112(%rdi), %rbp, %r14
  clc
  adcq %rbp, %r11
  adcq %r14, %r12
  bzhiq %r15, %r11, %rbp
  shrdq $58, %r12, %r11
  rorxq $63, -128(%rdi), %rdx
  mulxq -96(%rdi), %r12, %r14
  clc
  adcq %r12, %rax
  adcq %r14, %rcx
  adcq %r11, %rax
  adcq $0, %rcx
  bzhiq %r15, %rsi, %r11
  shrdq $58, %r8, %rsi
  mulxq -72(%rdi), %r8, %r12
  clc
  adcq %rsi, %r9
  adcq $0, %r10
  rorxq $62, -72(%rdi), %rdx
  mulxq -80(%rdi), %rsi, %r14
  adcq %rsi, %rax
  adcq %r14, %rcx
  bzhiq %r15, %r9, %rsi
  shrdq $58, %r10, %r9
  clc
  adcq %rbx, %r8
  adcq $0, %r12
  mulxq -96(%rdi), %rbx, %r10
  rorxq $63, -64(%rdi), %rdx
  movq %rsi, 16(%rdi)
  mulxq -64(%rdi), %r14, %rsi
  adcq %r14, %r8
  adcq %rsi, %r12
  movq -120(,%rdi,1), %rdx
  mulxq %rdx, %rsi, %r14
  clc
  adcq %rsi, %rbx
  adcq %r14, %r10
  addq %rdx, %rdx
  mulxq -80(%rdi), %rsi, %r14
  adcq %rsi, %r8
  adcq %r14, %r12
  bzhiq %r15, %rax, %rsi
  shrdq $58, %rcx, %rax
  rorxq $62, -80(%rdi), %rdx
  mulxq -88(%rdi), %rcx, %r14
  clc
  adcq %rcx, %rbx
  adcq %r14, %r10
  rorxq $63, -112(%rdi), %rdx
  mulxq -128(%rdi), %rcx, %r14
  clc
  adcq %rcx, %rbx
  adcq %r14, %r10
  rorxq $62, -64(%rdi), %rdx
  mulxq -104(%rdi), %rcx, %r14
  adcq %rcx, %rbx
  adcq %r14, %r10
  mulxq -80(%rdi), %rcx, %r14
  clc
  adcq %rax, %rcx
  adcq $0, %r14
  adcq %r9, %rbx
  adcq $0, %r10
  rorxq $63, -96(%rdi), %rdx
  mulxq -120(%rdi), %rax, %r9
  adcq %rax, %rcx
  adcq %r9, %r14
  mulxq -104(%rdi), %rax, %r9
  clc
  adcq %rax, %r8
  adcq %r9, %r12
  bzhiq %r15, %rbx, %rax
  shrdq $58, %r10, %rbx
  movq %rax, -40(%rdi)
  rorxq $63, -112(%rdi), %rdx
  mulxq -88(%rdi), %r9, %r10
  clc
  adcq %r9, %r8
  adcq %r10, %r12
  bzhiq %r15, %r8, %r9
  shrdq $58, %r12, %r8
  mulxq -80(%rdi), %r10, %r12
  clc
  adcq %r8, %r10
  adcq $0, %r12
  mulxq -104(%rdi), %r8, %rax
  clc
  adcq %r8, %rcx
  adcq %rax, %r14
  movq -96(,%rdi,1), %rdx
  mulxq %rdx, %rax, %r8
  adcq %rax, %r10
  adcq %r8, %r12
  rorxq $63, -72(%rdi), %rdx
  mulxq -72(%rdi), %rax, %r8
  clc
  adcq %rax, %rcx
  adcq %r8, %r14
  mulxq -120(%rdi), %rax, %r8
  addq %rax, %r10
  adcq %r8, %r12
  rorxq $63, -88(%rdi), %rdx
  mulxq -128(%rdi), %rax, %r8
  addq %rax, %rcx
  adcq %r8, %r14
  mulxq -104(%rdi), %rax, %r8
  addq %rax, %r10
  adcq %r8, %r12
  addq %rbx, %rbp
  rorxq $63, -64(%rdi), %rdx
  mulxq -128(%rdi), %rax, %rbx
  adcq %rax, %r10
  adcq %rbx, %r12
  bzhiq %r15, %rbp, %rax
  movq %rax, -32(%rdi)
  bzhiq %r15, %rcx, %rbx
  shrdq $58, %r14, %rcx
  movq %rbx, -16(%rdi)
  addq %rcx, %r13
  bzhiq %r15, %r10, %rcx
  shrdq $58, %r12, %r10
  movq %rcx, 8(%rdi)
  bzhiq %r15, %r13, %r8
  movq %r8, -8(%rdi)
  shrq $58, %rbp
  addq %rbp, %rsi
  movq %rsi, -24(%rdi)
  movq %rax, %rdx
  mulxq %rdx, %rbp, %r12
  rorxq $62, %rax, %rdx
  mulxq %r8, %r14, %rcx
  leaq (%r11,%r10,2), %r11
  bzhiq %r15, %r11, %r10
  movq %r10, -56(%rdi)
  rorxq $62, %rsi, %rdx
  mulxq %rbx, %r10, %rax
  clc
  adcq %r10, %r14
  adcq %rax, %rcx
  shrq $58, %r13
  addq %r13, %r9
  movq %r9, (%rdi)
  mulxq %r8, %rax, %r10
  rorxq $63, %rsi, %rdx
  mulxq -40(%rdi), %r13, %rbx
  adcq %r13, %rbp
  adcq %rbx, %r12
  rorxq $63, %r8, %rdx
  mulxq %r8, %rbx, %r13
  rorxq $62, %r9, %rdx
  mulxq -40(%rdi), %r8, %rsi
  addq %r8, %r14
  adcq %rsi, %rcx
  mulxq -32(%rdi), %rsi, %r8
  addq %rsi, %rax
  adcq %r8, %r10
  mulxq -16(%rdi), %rsi, %r8
  addq %rsi, %rbx
  adcq %r8, %r13
  mulxq 8(%rdi), %rsi, %r8
  clc
  adcq %rsi, %rbp
  adcq %r8, %r12
  movq 16(,%rdi,1), %rsi
  shrq $58, %r11
  addq %r11, %rsi
  movq %rsi, -48(%rdi)
  rorxq $62, 8(%rdi), %rdx
  mulxq %rsi, %r8, %r11
  clc
  adcq %r8, %r14
  adcq %r11, %rcx
  mulxq -16(%rdi), %r8, %r11
  movq %rax, 16(%rdi)
  mulxq -24(%rdi), %r9, %rax
  clc
  adcq %r9, %rbx
  adcq %rax, %r13
  rorxq $63, %rsi, %rdx
  mulxq -40(%rdi), %rax, %r9
  adcq %rax, %rbx
  adcq %r9, %r13
  mulxq -32(%rdi), %rax, %r9
  addq %rax, %r8
  adcq %r9, %r11
  mulxq -16(%rdi), %rax, %r9
  clc
  adcq %rax, %rbp
  adcq %r9, %r12
  movq -56(,%rdi,1), %rdx
  mulxq %rdx, %rax, %r9
  addq %rax, %r14
  adcq %r9, %rcx
  addq %rdx, %rdx
  mulxq -32(%rdi), %rax, %r9
  adcq %rax, %rbx
  adcq %r9, %r13
  bzhiq %r15, %r14, %rax
  shrdq $58, %rcx, %r14
  bzhiq %r15, %rbx, %rcx
  shrdq $58, %r13, %rbx
  mulxq -8(%rdi), %r9, %r13
  addq %r9, %rbp
  adcq %r13, %r12
  rorxq $63, -16(%rdi), %rdx
  movq 16(,%rdi,1), %r9
  movq %rax, 16(%rdi)
  mulxq -16(%rdi), %r13, %rax
  addq %r13, %r9
  adcq %rax, %r10
  bzhiq %r15, %rbp, %rax
  shrdq $58, %r12, %rbp
  mulxq -40(%rdi), %r12, %r13
  rorxq $63, %rsi, %rdx
  movq %rax, 24(%rdi)
  movq %rcx, 32(%rdi)
  mulxq -56(%rdi), %rax, %rcx
  addq %rax, %r9
  adcq %rcx, %r10
  mulxq -8(%rdi), %rax, %rcx
  addq %rax, %r12
  adcq %rcx, %r13
  adcq %rbp, %r12
  adcq $0, %r13
  addq %rbx, %r8
  adcq $0, %r11
  adcq %r14, %r9
  adcq $0, %r10
  mulxq -24(%rdi), %rax, %rcx
  rorxq $62, 8(%rdi), %rdx
  mulxq -32(%rdi), %rbx, %rbp
  mulxq -40(%rdi), %r14, %rsi
  clc
  adcq %r14, %r9
  adcq %rsi, %r10
  rorxq $62, (%rdi), %rdx
  mulxq -24(%rdi), %rsi, %r14
  clc
  adcq %rsi, %rbx
  adcq %r14, %rbp
  mulxq -8(%rdi), %rsi, %r14
  clc
  adcq %rsi, %r8
  adcq %r14, %r11
  rorxq $62, -16(%rdi), %rdx
  mulxq -8(%rdi), %rsi, %r14
  clc
  adcq %rsi, %rbx
  adcq %r14, %rbp
  movq -40(,%rdi,1), %rdx
  mulxq %rdx, %rsi, %r14
  clc
  adcq %rsi, %r8
  adcq %r14, %r11
  rorxq $63, (%rdi), %rdx
  mulxq (%rdi), %rsi, %r14
  clc
  adcq %rsi, %rax
  adcq %r14, %rcx
  rorxq $63, 8(%rdi), %rdx
  mulxq 8(%rdi), %rsi, %r14
  clc
  adcq %rsi, %r12
  adcq %r14, %r13
  movq -48(,%rdi,1), %rdx
  mulxq %rdx, %rsi, %r14
  clc
  adcq %rsi, %rbx
  adcq %r14, %rbp
  rorxq $63, -32(%rdi), %rdx
  mulxq -24(%rdi), %rsi, %r14
  adcq %rsi, %r12
  adcq %r14, %r13
  rorxq $63, -56(%rdi), %rdx
  mulxq (%rdi), %rsi, %r14
  adcq %rsi, %r12
  adcq %r14, %r13
  bzhiq %r15, %r9, %rsi
  shrdq $58, %r10, %r9
  clc
  adcq %r9, %rbx
  adcq $0, %rbp
  mulxq -40(%rdi), %r9, %r10
  adcq %r9, %rbx
  adcq %r10, %rbp
  mulxq -24(%rdi), %r9, %r10
  clc
  adcq %r9, %r8
  adcq %r10, %r11
  rorxq $62, 8(%rdi), %rdx
  mulxq -8(%rdi), %r9, %r10
  adcq %r9, %rax
  adcq %r10, %rcx
  bzhiq %r15, %rbx, %r9
  shrdq $58, %rbp, %rbx
  movq %r9, -112(%rdi)
  rorxq $63, -56(%rdi), %rdx
  mulxq 8(%rdi), %rbp, %r10
  bzhiq %r15, %r8, %r14
  shrdq $58, %r11, %r8
  mulxq -16(%rdi), %r11, %r9
  clc
  adcq %r11, %rax
  adcq %r9, %rcx
  rorxq $63, -8(%rdi), %rdx
  mulxq -40(%rdi), %r9, %r11
  adcq %r9, %rbp
  adcq %r11, %r10
  movq 32(,%rdi,1), %r9
  addq %rbx, %r9
  bzhiq %r15, %r9, %rbx
  movq %rbx, -104(%rdi)
  rorxq $63, -32(%rdi), %rdx
  mulxq -40(%rdi), %r11, %rbx
  clc
  adcq %r11, %rax
  adcq %rbx, %rcx
  clc
  adcq %r8, %rax
  adcq $0, %rcx
  bzhiq %r15, %rax, %rbx
  shrdq $58, %rcx, %rax
  movq %rbx, -88(%rdi)
  bzhiq %r15, %r12, %rcx
  shrdq $58, %r13, %r12
  movq 24(,%rdi,1), %r8
  addq %rax, %r8
  shrq $58, %r9
  addq %r9, %r14
  movq %r14, -96(%rdi)
  bzhiq %r15, %r8, %rax
  movq %rax, -80(%rdi)
  mulxq -16(%rdi), %r9, %r11
  clc
  adcq %r9, %rbp
  adcq %r11, %r10
  clc
  adcq %r12, %rbp
  adcq $0, %r10
  movq -24(,%rdi,1), %rdx
  mulxq %rdx, %r9, %r11
  clc
  adcq %r9, %rbp
  adcq %r11, %r10
  rorxq $63, -48(%rdi), %rdx
  mulxq (%rdi), %r9, %r11
  clc
  adcq %r9, %rbp
  adcq %r11, %r10
  bzhiq %r15, %rbp, %r9
  shrdq $58, %r10, %rbp
  movq %r9, -64(%rdi)
  movq 16(,%rdi,1), %r10
  leaq (%r10,%rbp,2), %r10
  shrq $58, %r8
  addq %r8, %rcx
  movq %rcx, -72(%rdi)
  bzhiq %r15, %r10, %rbp
  movq %rbp, -128(%rdi)
  shrq $58, %r10
  addq %r10, %rsi
  movq %rsi, -120(%rdi)
  vmovq 168(%rsp), %xmm0
  vpaddq Lp521_minus_one(%rip), %xmm0, %xmm0
  vmovq %xmm0, 168(%rsp)
  vptest %xmm0, %xmm0
  jne Lp521_x86_loop
  vmovq %xmm15, %rdi
  vmovdqu (%rsp), %xmm0
  vmovdqu %xmm0, (%rdi)
  vmovdqu 16(%rsp), %xmm0
  vmovdqu %xmm0, 16(%rdi)
  vmovdqu 32(%rsp), %xmm0
  vmovdqu %xmm0, 32(%rdi)
  vmovdqu 48(%rsp), %xmm0
  vmovdqu %xmm0, 48(%rdi)
  vmovq 64(%rsp), %xmm0
  vmovq %xmm0, 64(%rdi)
  addq $184, %rsp
  .cfi_def_cfa %rsp, 8
  retq
FASTP_END h2g521_sqr2n_x86

FASTP_RODATA p521_words
  .p2align 3, 0x0
Lp521_c7fffffffffffffe:
  .quad 0x7fffffffffffffe
  .p2align 3, 0x0
Lp521_c3fffffffffffffe:
  .quad 0x3fffffffffffffe
  .p2align 3, 0x0
Lp521_c3ffffffffffffff:
  .quad 0x3ffffffffffffff
  .p2align 3, 0x0
Lp521_c1ffffffffffffff:
  .quad 0x1ffffffffffffff
  .p2align 4, 0x0
Lp521_minus_one:
  .quad 0xffffffffffffffff, 0x0

#ifndef BACKEND_IFMA
/* ---- P-521, two chains of squarings in AVX2 ---- */
/* An element keeps its nine limbs, at most 2^58 + 2^35 (limb 8: 2^57 + 2^35), in a slot of 256 bytes around an
 * address: the even limbs at -128, the odd ones at -96, limb 8 at +48, and between and behind them the 29-bit halves
 * of the limbs, in 32 bits each, some doubled. Loads at an offset into the halves give the rotations that the
 * columns need.
 * Throughout, ymm14 = 2^29 - 1, ymm15 = 2^58 - 1 and r15 = 2^29 - 1. The store changes r8, r9 and ymm2 to ymm7;
 * the squarings keep rdi, r12, r15, ymm14 and ymm15 only. Their loads are plain. */

/* The even limbs in ymm0, the odd ones in ymm1 and limb 8 in rax, to the slot at rbp. */
FASTP_TEXT p521_avx2_roots_store
  .p2align 6, 0x90
FASTP_STATIC p521_avx2_roots_store
  vpunpckhqdq %ymm1, %ymm0, %ymm3
  vpunpcklqdq %ymm1, %ymm0, %ymm2
  andnq %rax, %r15, %r9
  imulq $7, %r9, %r9
  addq %rax, %r9
  vinserti128 $1, %xmm3, %ymm2, %ymm6
  vperm2i128 $49, %ymm3, %ymm2, %ymm7
  vpand %ymm6, %ymm14, %ymm2
  vpand %ymm7, %ymm14, %ymm3
  vpsllq $3, %ymm6, %ymm4
  vpsllq $3, %ymm7, %ymm5
  vpblendd $170, %ymm4, %ymm2, %ymm4
  vpblendd $170, %ymm5, %ymm3, %ymm5
  vmovdqa %ymm4, -32(%rbp)
  vmovdqa %ymm5, (%rbp)
  vpaddd %ymm5, %ymm5, %ymm6
  movq %r9, 32(%rbp)
  vmovdqu %ymm6, -72(%rbp)
  vmovdqa %ymm0, -128(%rbp)
  vmovdqa %ymm1, -96(%rbp)
  movq %rax, 48(%rbp)
  leaq (%r9,%r9), %r8
  movq %r8, -40(%rbp)
  vmovdqa %ymm4, 64(%rbp)
  vmovdqa %ymm5, 96(%rbp)
  retq
FASTP_END p521_avx2_roots_store

/* The elements in the slots at rdi + 128 and rdi + 384 are squared r14 >= 1 times.
 * With limbs a0 + 2^29 a1, columns 0 to 7 come from three sums of 32-bit products, of low halves, high halves and
 * sums of halves, four columns a register: 30 VPMULUDQ a square. Five MULX beside them give column 8. The order of
 * the instructions comes from a timed search on Ice Lake. */
  .p2align 5, 0x90
FASTP_STATIC p521_avx2_roots_squares
  leaq 128(%rdi), %rsi
  leaq 384(%rdi), %rbx
  movl $57, %ebp
  movq Lp521_avx2_m57(%rip), %r13
  .p2align 6, 0x90
Lp521_avx2_loop:
  vmovdqu 72(%rsi), %ymm0
  vmovdqu 68(%rsi), %ymm1
  vmovdqu -32(%rsi), %ymm4
  vpmuludq %ymm0, %ymm4, %ymm2
  movq -128(%rsi), %rdx
  vpaddd %ymm1, %ymm4, %ymm6
  vmovdqu 76(%rsi), %ymm3
  vpaddd %ymm0, %ymm3, %ymm5
  mulxq 48(%rsi), %rax, %rcx
  vpmuludq %ymm3, %ymm1, %ymm4
  vmovdqu -36(%rsi), %ymm9
  vmovdqu -40(%rsi), %ymm7
  vpmuludq %ymm3, %ymm9, %ymm12
  vpaddd %ymm7, %ymm9, %ymm8
  vpmuludq %ymm5, %ymm8, %ymm1
  vmovdqu 80(%rsi), %ymm3
  vpmuludq %ymm5, %ymm6, %ymm10
  vmovdqu 84(%rsi), %ymm5
  movq -96(%rsi), %rdx
  vpaddd %ymm5, %ymm3, %ymm13
  vpmuludq %ymm0, %ymm7, %ymm11
  mulxq -72(%rsi), %r11, %r8
  addq %r11, %rax
  movq -120(%rsi), %rdx
  vpmuludq %ymm5, %ymm9, %ymm0
  vmovdqu -48(%rsi), %ymm9
  adcq %r8, %rcx
  vpmuludq %ymm13, %ymm8, %ymm6
  vpaddq %ymm6, %ymm10, %ymm8
  vpmuludq %ymm3, %ymm9, %ymm10
  vpaddq %ymm10, %ymm11, %ymm6
  vpmuludq %ymm3, %ymm7, %ymm3
  vmovdqu -44(%rsi), %ymm7
  vpaddd %ymm7, %ymm9, %ymm11
  mulxq -104(%rsi), %r9, %r10
  vpaddq %ymm0, %ymm4, %ymm10
  vpmuludq %ymm13, %ymm11, %ymm4
  addq %r9, %rax
  vpaddq %ymm2, %ymm3, %ymm13
  vpmuludq %ymm5, %ymm7, %ymm0
  vpaddq %ymm0, %ymm12, %ymm2
  vpaddq %ymm1, %ymm4, %ymm12
  vmovdqu 92(%rsi), %ymm1
  vmovdqu 88(%rsi), %ymm4
  adcq %r10, %rcx
  vpmuludq %ymm1, %ymm7, %ymm0
  movq -88(%rsi), %rdx
  vpaddd %ymm1, %ymm4, %ymm7
  vpaddq %ymm0, %ymm10, %ymm10
  vpmuludq %ymm4, %ymm9, %ymm3
  vpmuludq %ymm7, %ymm11, %ymm9
  vpaddq %ymm3, %ymm13, %ymm0
  mulxq -80(%rsi), %r10, %r11
  addq %r10, %rax
  vmovdqu -56(%rsi), %ymm5
  adcq %r11, %rcx
  vpaddq %ymm8, %ymm9, %ymm11
  vmovdqu -52(%rsi), %ymm8
  vpmuludq %ymm1, %ymm8, %ymm3
  vpaddd %ymm5, %ymm8, %ymm9
  vmovdqu 4(%rsi), %ymm13
  vpmuludq %ymm5, %ymm4, %ymm4
  vpaddq %ymm2, %ymm3, %ymm2
  vpmuludq %ymm7, %ymm9, %ymm1
  vpaddq %ymm1, %ymm12, %ymm7
  movq -112(%rsi), %rdx
  mulxq %rdx, %r11, %r8
  vpaddq %ymm6, %ymm4, %ymm1
  vmovdqu (%rsi), %ymm4
  vpmuludq %ymm4, %ymm5, %ymm12
  vpaddd %ymm4, %ymm13, %ymm3
  addq %rax, %rax
  adcq %rcx, %rcx
  vpaddq %ymm0, %ymm12, %ymm5
  vpmuludq %ymm8, %ymm13, %ymm0
  vpmuludq %ymm3, %ymm9, %ymm8
  vpaddq %ymm0, %ymm10, %ymm12
  vmovdqu -60(%rsi), %ymm6
  vmovdqu -64(%rsi), %ymm0
  vpaddq %ymm11, %ymm8, %ymm9
  vpaddd %ymm6, %ymm0, %ymm8
  vpmuludq %ymm6, %ymm13, %ymm10
  vpmuludq %ymm4, %ymm0, %ymm13
  addq %r11, %rax
  adcq %r8, %rcx
  vpaddq %ymm2, %ymm10, %ymm4
  vpmuludq %ymm3, %ymm8, %ymm2
  vpaddq %ymm7, %ymm2, %ymm3
  vpaddq %ymm1, %ymm13, %ymm8
  vmovdqu 8(%rsi), %ymm7
  vpmuludq %ymm7, %ymm7, %ymm13
  vmovdqu -60(%rsi), %ymm11
  vmovdqu 12(%rsi), %ymm6
  shldq $7, %rax, %rcx
  vpaddq %ymm5, %ymm13, %ymm10
  vpsubq %ymm5, %ymm9, %ymm1
  vpsubq %ymm12, %ymm1, %ymm9
  vpmuludq %ymm7, %ymm11, %ymm5
  andq %r13, %rax
  vpaddq %ymm4, %ymm10, %ymm11
  vpaddq %ymm11, %ymm11, %ymm1
  vpmuludq %ymm6, %ymm6, %ymm13
  vpaddq %ymm5, %ymm9, %ymm0
  vpsubq %ymm8, %ymm3, %ymm10
  vmovdqu -32(%rsi), %ymm11
  vpaddq %ymm13, %ymm12, %ymm5
  vpaddq %ymm5, %ymm5, %ymm7
  vpsubq %ymm4, %ymm10, %ymm6
  vmovdqu 68(%rsi), %ymm5
  vpmuludq %ymm5, %ymm5, %ymm2
  vpaddq %ymm2, %ymm1, %ymm13
  vpmuludq %ymm5, %ymm11, %ymm1
  vpaddq %ymm8, %ymm8, %ymm2
  vpsllq $30, %ymm0, %ymm10
  vpsrlq $30, %ymm13, %ymm4
  vpaddq %ymm1, %ymm6, %ymm9
  vpaddq %ymm0, %ymm4, %ymm3
  vpsrlq $28, %ymm3, %ymm5
  vpaddq %ymm10, %ymm13, %ymm8
  vpaddq %ymm5, %ymm7, %ymm0
  vpmuludq %ymm11, %ymm11, %ymm1
  vpand %ymm15, %ymm8, %ymm7
  vpaddq %ymm2, %ymm1, %ymm11
  vpermq $147, %ymm0, %ymm6
  vmovq %xmm6, %r9
  vmovq %rcx, %xmm13
  vpblendd $3, %ymm13, %ymm6, %ymm12
  vpaddq %ymm12, %ymm11, %ymm8
  vpsrlq $30, %ymm8, %ymm4
  addq %r9, %rax
  vpsllq $30, %ymm9, %ymm2
  vpaddq %ymm2, %ymm8, %ymm0
  vpaddq %ymm4, %ymm9, %ymm5
  vpsrlq $28, %ymm5, %ymm2
  shrxq %rbp, %rax, %r9
  vpand %ymm0, %ymm15, %ymm3
  vpaddq %ymm7, %ymm2, %ymm12
  vmovq %r9, %xmm10
  vpaddq %ymm3, %ymm10, %ymm7
  andq %r13, %rax
  vpunpckhqdq %ymm12, %ymm7, %ymm5
  vpunpcklqdq %ymm12, %ymm7, %ymm6
  vinserti128 $1, %xmm5, %ymm6, %ymm1
  vperm2i128 $49, %ymm5, %ymm6, %ymm0
  vpand %ymm1, %ymm14, %ymm6
  andnq %rax, %r15, %r9
  imulq $7, %r9, %r9
  addq %rax, %r9
  movq %rax, 48(%rsi)
  vpsllq $3, %ymm1, %ymm10
  movq %r9, 32(%rsi)
  vpsllq $3, %ymm0, %ymm8
  vpand %ymm0, %ymm14, %ymm3
  vmovdqu -32(%rbx), %ymm0
  leaq (%r9,%r9), %r8
  vpblendd $170, %ymm8, %ymm3, %ymm4
  vpblendd $170, %ymm10, %ymm6, %ymm13
  vmovdqa %ymm13, 64(%rsi)
  vmovdqa %ymm4, 96(%rsi)
  movq %r8, -40(%rsi)
  vmovdqa %ymm13, -32(%rsi)
  movq -128(%rbx), %rdx
  vmovdqa %ymm7, -128(%rsi)
  vpaddd %ymm4, %ymm4, %ymm2
  vmovdqu %ymm2, -72(%rsi)
  vmovdqa %ymm4, (%rsi)
  vmovdqa %ymm12, -96(%rsi)
  vmovdqu 68(%rbx), %ymm12
  vmovdqu 76(%rbx), %ymm5
  vmovdqu 72(%rbx), %ymm1
  vpmuludq %ymm0, %ymm1, %ymm2
  mulxq 48(%rbx), %rax, %rcx
  vmovdqu -40(%rbx), %ymm7
  vmovdqu 80(%rbx), %ymm6
  vpmuludq %ymm5, %ymm12, %ymm4
  vpmuludq %ymm7, %ymm1, %ymm11
  vpaddd %ymm0, %ymm12, %ymm13
  vpaddd %ymm5, %ymm1, %ymm0
  vmovdqu -36(%rbx), %ymm3
  vpmuludq %ymm5, %ymm3, %ymm12
  vpmuludq %ymm0, %ymm13, %ymm9
  vmovdqu 84(%rbx), %ymm5
  vpaddd %ymm5, %ymm6, %ymm13
  vpaddd %ymm7, %ymm3, %ymm8
  movq -96(%rbx), %rdx
  vpmuludq %ymm0, %ymm8, %ymm1
  mulxq -72(%rbx), %r8, %r11
  vpmuludq %ymm13, %ymm8, %ymm10
  movq -120(%rbx), %rdx
  vpaddq %ymm9, %ymm10, %ymm8
  vmovdqu -48(%rbx), %ymm9
  addq %r8, %rax
  vpmuludq %ymm5, %ymm3, %ymm0
  adcq %r11, %rcx
  vpmuludq %ymm6, %ymm7, %ymm3
  mulxq -104(%rbx), %r11, %r8
  vmovdqu -44(%rbx), %ymm7
  vpmuludq %ymm6, %ymm9, %ymm10
  vpaddq %ymm10, %ymm11, %ymm6
  vpaddd %ymm7, %ymm9, %ymm11
  addq %r11, %rax
  adcq %r8, %rcx
  vpaddq %ymm0, %ymm4, %ymm10
  vpmuludq %ymm5, %ymm7, %ymm0
  vpmuludq %ymm13, %ymm11, %ymm5
  vpaddq %ymm2, %ymm3, %ymm13
  vpaddq %ymm0, %ymm12, %ymm4
  vpaddq %ymm1, %ymm5, %ymm12
  vmovdqu 88(%rbx), %ymm1
  vmovdqu 92(%rbx), %ymm3
  vpmuludq %ymm3, %ymm7, %ymm2
  vpaddd %ymm3, %ymm1, %ymm7
  vpaddq %ymm2, %ymm10, %ymm10
  vpmuludq %ymm1, %ymm9, %ymm2
  vpaddq %ymm2, %ymm13, %ymm0
  vpmuludq %ymm7, %ymm11, %ymm9
  vmovdqu -56(%rbx), %ymm5
  movq -88(%rbx), %rdx
  mulxq -80(%rbx), %r11, %r10
  vmovdqu 4(%rbx), %ymm13
  addq %r11, %rax
  adcq %r10, %rcx
  vpaddq %ymm8, %ymm9, %ymm11
  vmovdqu -52(%rbx), %ymm8
  vpmuludq %ymm3, %ymm8, %ymm9
  vpaddq %ymm4, %ymm9, %ymm2
  movq -112(%rbx), %rdx
  vpaddd %ymm5, %ymm8, %ymm9
  vpmuludq %ymm7, %ymm9, %ymm4
  vpmuludq %ymm5, %ymm1, %ymm7
  vpaddq %ymm6, %ymm7, %ymm1
  mulxq %rdx, %r9, %r8
  vpaddq %ymm4, %ymm12, %ymm7
  vmovdqu (%rbx), %ymm6
  vpmuludq %ymm6, %ymm5, %ymm4
  addq %rax, %rax
  vpaddd %ymm6, %ymm13, %ymm3
  vpmuludq %ymm3, %ymm9, %ymm12
  vpaddq %ymm11, %ymm12, %ymm9
  vmovdqu -64(%rbx), %ymm11
  vpaddq %ymm0, %ymm4, %ymm5
  adcq %rcx, %rcx
  vpmuludq %ymm8, %ymm13, %ymm0
  vmovdqu -60(%rbx), %ymm4
  vpmuludq %ymm4, %ymm13, %ymm8
  addq %r9, %rax
  vpaddq %ymm0, %ymm10, %ymm12
  vpmuludq %ymm6, %ymm11, %ymm0
  adcq %r8, %rcx
  shldq $7, %rax, %rcx
  vpaddd %ymm4, %ymm11, %ymm13
  vpaddq %ymm2, %ymm8, %ymm4
  vpaddq %ymm1, %ymm0, %ymm10
  vpmuludq %ymm3, %ymm13, %ymm1
  vmovdqu 8(%rbx), %ymm6
  vpsubq %ymm5, %ymm9, %ymm11
  vmovdqu -60(%rbx), %ymm0
  vpaddq %ymm7, %ymm1, %ymm8
  vmovdqu 12(%rbx), %ymm1
  vpmuludq %ymm6, %ymm6, %ymm13
  vpaddq %ymm5, %ymm13, %ymm3
  vpsubq %ymm12, %ymm11, %ymm2
  vpmuludq %ymm1, %ymm1, %ymm13
  vmovdqu -32(%rbx), %ymm11
  vpmuludq %ymm6, %ymm0, %ymm5
  vpaddq %ymm4, %ymm3, %ymm9
  vpaddq %ymm13, %ymm12, %ymm7
  vpsubq %ymm10, %ymm8, %ymm12
  vpaddq %ymm9, %ymm9, %ymm8
  vpaddq %ymm5, %ymm2, %ymm1
  vmovdqu 68(%rbx), %ymm0
  vpaddq %ymm7, %ymm7, %ymm2
  vpmuludq %ymm0, %ymm0, %ymm6
  vpsubq %ymm4, %ymm12, %ymm9
  vpaddq %ymm6, %ymm8, %ymm13
  vpsrlq $30, %ymm13, %ymm7
  vpsllq $30, %ymm1, %ymm12
  vpaddq %ymm10, %ymm10, %ymm6
  vpmuludq %ymm0, %ymm11, %ymm3
  vpmuludq %ymm11, %ymm11, %ymm5
  vpaddq %ymm3, %ymm9, %ymm10
  vpaddq %ymm1, %ymm7, %ymm0
  vpsrlq $28, %ymm0, %ymm9
  vpaddq %ymm6, %ymm5, %ymm3
  andq %r13, %rax
  vpaddq %ymm12, %ymm13, %ymm11
  vpaddq %ymm2, %ymm9, %ymm0
  vpand %ymm15, %ymm11, %ymm13
  vpermq $147, %ymm0, %ymm6
  vmovq %xmm6, %r9
  vmovq %rcx, %xmm5
  vpblendd $3, %ymm5, %ymm6, %ymm2
  addq %r9, %rax
  shrxq %rbp, %rax, %r9
  andq %r13, %rax
  vmovq %r9, %xmm4
  movq %rax, 48(%rbx)
  vpaddq %ymm3, %ymm2, %ymm9
  vpsrlq $30, %ymm9, %ymm2
  vpsllq $30, %ymm10, %ymm3
  vpaddq %ymm3, %ymm9, %ymm1
  vpaddq %ymm2, %ymm10, %ymm0
  vpsrlq $28, %ymm0, %ymm2
  vpaddq %ymm2, %ymm13, %ymm10
  vpand %ymm1, %ymm15, %ymm7
  vpaddq %ymm4, %ymm7, %ymm13
  vpunpcklqdq %ymm10, %ymm13, %ymm6
  vpunpckhqdq %ymm10, %ymm13, %ymm12
  vinserti128 $1, %xmm12, %ymm6, %ymm4
  vpand %ymm4, %ymm14, %ymm2
  vperm2i128 $49, %ymm12, %ymm6, %ymm7
  vpsllq $3, %ymm4, %ymm1
  vpsllq $3, %ymm7, %ymm9
  andnq %rax, %r15, %r9
  imulq $7, %r9, %r9
  addq %rax, %r9
  leaq (%r9,%r9), %r8
  vpand %ymm7, %ymm14, %ymm3
  movq %r8, -40(%rbx)
  vpblendd $170, %ymm1, %ymm2, %ymm12
  vmovdqa %ymm12, -32(%rbx)
  vmovdqa %ymm12, 64(%rbx)
  vpblendd $170, %ymm9, %ymm3, %ymm0
  vmovdqa %ymm0, 96(%rbx)
  vmovdqa %ymm0, (%rbx)
  movq %r9, 32(%rbx)
  vpaddd %ymm0, %ymm0, %ymm2
  vmovdqu %ymm2, -72(%rbx)
  vmovdqa %ymm10, -96(%rbx)
  vmovdqa %ymm13, -128(%rbx)
  decq %r14
  jne Lp521_avx2_loop
  retq
FASTP_END p521_avx2_roots_squares

FASTP_RODATA p521_avx2
  .p2align 5, 0x0
Lp521_avx2_m29:
  .quad 0x1fffffff, 0x1fffffff, 0x1fffffff, 0x1fffffff
  .p2align 5, 0x0
Lp521_avx2_m58:
  .quad 0x3ffffffffffffff, 0x3ffffffffffffff, 0x3ffffffffffffff, 0x3ffffffffffffff
Lp521_avx2_m57:
  .quad 0x1ffffffffffffff

/* An element of magnitude 1 into a slot of the kernel, as even and odd limbs, and back. */
.macro SPLIT from, slot
  vmovdqu \from(%rsi), %ymm2
  vmovdqu \from+32(%rsi), %ymm3
  vmovq \from+64(%rsi), %xmm4
  vmovq %xmm4, %rax
  vpunpcklqdq %ymm3, %ymm2, %ymm0
  vpunpckhqdq %ymm3, %ymm2, %ymm1
  vpermq $0xd8, %ymm0, %ymm0
  vpermq $0xd8, %ymm1, %ymm1
  movq $0, \slot+40(%rsp)
  leaq \slot(%rsp), %rbp
  callq p521_avx2_roots_store
.endm
.macro MERGE slot, to
  vmovdqa \slot-128(%rsp), %ymm0
  vmovdqa \slot-96(%rsp), %ymm1
  vmovq \slot+48(%rsp), %xmm6
  vpunpcklqdq %ymm1, %ymm0, %ymm2
  vpunpckhqdq %ymm1, %ymm0, %ymm3
  vperm2i128 $0x20, %ymm3, %ymm2, %ymm4
  vperm2i128 $0x31, %ymm3, %ymm2, %ymm5
  vmovdqu %ymm4, \to(%rdi)
  vmovdqu %ymm5, \to+32(%rdi)
  vmovq %xmm6, \to+64(%rdi)
.endm

/* (r, a, n): r = a^(2^n) for two elements, one after the other in memory. */
FASTP_TEXT h2g521_sqrn2_x86
  .p2align 6
FASTP_LOCAL h2g521_sqrn2_x86
  SAVE
  movq %rsp, %r12
  .cfi_def_cfa_register %r12
  subq $520, %rsp
  andq $-512, %rsp
  movq %rdi, 512(%rsp)
  movq %rdx, %r14
  movl $0x1fffffff, %r15d
  vmovdqa Lp521_avx2_m29(%rip), %ymm14
  vmovdqa Lp521_avx2_m58(%rip), %ymm15
  SPLIT 0, 128
  SPLIT 72, 384
  movq %rsp, %rdi
  callq p521_avx2_roots_squares
  RELOAD 512, %rdi
  MERGE 128, 0
  MERGE 384, 72
  vzeroupper
  movq %r12, %rsp
  .cfi_def_cfa_register %rsp
  RESTORE
  retq
FASTP_END h2g521_sqrn2_x86

#else
/* ---- P-384, pairs in IFMA lanes of 256 bits ---- */
/* Two elements lie in four vectors, 128 bytes aligned to 32: vector k has limbs 2 k and 2 k + 1 (radix 2^48) of the
 * first element, then those of the second. All limbs, in and out, are at most 2^48 + 2^42.
 * The multiply-adds split a product at bit 52, so the sums of high halves enter the next column times 16. With x =
 * 2^48 and z = 2^32, x^8 = 1 + x^2 + z (x^2 - 1) mod p: limb j receives a sum c of whole columns and a sum d that
 * belongs 32 bits higher. With v = (c >> 32) + d, the new limb is the low four bytes of c, two bytes of v above
 * them, and the rest of v from the limb below. The kernels work in place, change rax, rdx, rsi, k1 to k4 and all
 * vector registers, and use no stack. */
#ifdef SCHEDULE_ICX
/* rdi = the pair, rsi = n >= 1: n squarings. The order of the instructions comes from a timed search on Ice Lake. */
FASTP_TEXT fastp384_ifma256_fe2_sqr
  .p2align 6, 0x90
FASTP_LOCAL fastp384_ifma256_fe2_sqr
  leaq Lp384_ifma256_fe2_sqr_pool(%rip), %rdx
  movl $5, %eax
  kmovd %eax, %k1
  movl $10, %eax
  kmovd %eax, %k2
  movl $522133279, %eax
  kmovd %eax, %k3
  movl $4042322160, %eax
  kmovd %eax, %k4
  vmovdqa64 (%rdi), %ymm0
  vmovdqa64 32(%rdi), %ymm1
  vmovdqa64 64(%rdi), %ymm2
  vmovdqa64 96(%rdi), %ymm3
  vmovdqa64 448(%rdx), %ymm31
  .p2align 6, 0x90
Lp384_ifma256_fe2_sqr_loop:
  vpaddq %ymm3, %ymm3, %ymm4
  vmovdqa64 128(%rdx), %ymm26
  vpaddq %ymm2, %ymm2, %ymm9
  vmovddup (%rdi), %ymm29
  vpunpckhqdq %ymm3, %ymm3, %ymm5
  vmovdqa64 192(%rdx), %ymm25
  vpblendmq %ymm3, %ymm4, %ymm28 {%k2}
  vpunpckhqdq %ymm2, %ymm2, %ymm7
  vpaddq %ymm0, %ymm0, %ymm6
  vmovddup 64(%rdi), %ymm17
  vpmadd52luq %ymm5, %ymm5, %ymm25 {%k1}
  vmovdqa64 416(%rdx), %ymm27
  vpmadd52huq %ymm9, %ymm5, %ymm27
  vpxorq %xmm24, %xmm24, %xmm24
  vpmadd52luq %ymm17, %ymm17, %ymm24 {%k1}
  vmovdqa64 416(%rdx), %ymm21
  vpmadd52luq %ymm7, %ymm7, %ymm26 {%k1}
  vshufpd $5, %ymm4, %ymm9, %ymm8
  vmovdqa64 416(%rdx), %ymm23
  vpmadd52huq %ymm6, %ymm5, %ymm23
  vpblendmq %ymm2, %ymm9, %ymm22 {%k2}
  vmovddup 96(%rdi), %ymm30
  vpmadd52huq %ymm22, %ymm7, %ymm21
  vpxorq %xmm22, %xmm22, %xmm22
  vpmadd52huq %ymm28, %ymm5, %ymm22
  vpmadd52luq %ymm31, %ymm22, %ymm25
  vmovddup 32(%rdi), %ymm28
  vmovdqa64 160(%rdx), %ymm15
  vpmadd52luq %ymm30, %ymm30, %ymm15 {%k1}
  vpmadd52luq %ymm9, %ymm30, %ymm26
  vpaddq %ymm1, %ymm1, %ymm10
  vpmadd52huq %ymm10, %ymm7, %ymm23
  vpmadd52huq %ymm10, %ymm5, %ymm21
  vpblendmq %ymm30, %ymm8, %ymm22 {%k2}
  vpmadd52luq %ymm8, %ymm5, %ymm15
  vpmadd52huq %ymm22, %ymm30, %ymm27
  vpunpckhqdq %ymm0, %ymm0, %ymm11
  vmovdqa64 320(%rdx), %ymm22
  vpmadd52huq %ymm9, %ymm11, %ymm22
  vmovdqa64 288(%rdx), %ymm16
  vpmadd52huq %ymm28, %ymm28, %ymm16 {%k2}
  vshufpd $5, %ymm9, %ymm10, %ymm12
  vpmadd52luq %ymm12, %ymm5, %ymm26
  vpmadd52huq %ymm10, %ymm11, %ymm16
  vpmadd52luq %ymm12, %ymm7, %ymm24
  vshufpd $5, %ymm10, %ymm6, %ymm7
  vpmadd52huq %ymm12, %ymm28, %ymm22
  vpmadd52huq %ymm12, %ymm29, %ymm16
  vpmadd52huq %ymm7, %ymm30, %ymm23
  vpmadd52luq %ymm7, %ymm5, %ymm24
  vpblendmq %ymm17, %ymm12, %ymm20 {%k2}
  vpmadd52huq %ymm20, %ymm17, %ymm23
  vpmadd52luq %ymm31, %ymm23, %ymm24
  vpmadd52luq %ymm31, %ymm27, %ymm15
  vpmadd52huq %ymm12, %ymm30, %ymm21
  vmovdqa64 416(%rdx), %ymm27
  vpmadd52huq %ymm8, %ymm29, %ymm22
  vmovdqa64 %ymm25, %ymm19
  vpmadd52luq %ymm4, %ymm29, %ymm27
  vpmadd52luq %ymm10, %ymm30, %ymm19
  vpshufb 64(%rdx), %ymm25, %ymm5
  vpaddq %ymm5, %ymm26, %ymm5
  vpshufb (%rdx), %ymm25, %ymm4
  vpmadd52luq %ymm31, %ymm21, %ymm5
  vpblendmq %ymm6, %ymm0, %ymm30 {%k2}
  vmovdqa64 416(%rdx), %ymm26
  vpmadd52luq %ymm12, %ymm11, %ymm26
  vmovdqa64 %ymm25, %ymm20
  vpmadd52luq %ymm9, %ymm28, %ymm20
  vmovdqa64 256(%rdx), %ymm23
  vpmadd52huq %ymm11, %ymm11, %ymm23 {%k2}
  vpmadd52luq %ymm8, %ymm11, %ymm27
  vpblendmq %ymm10, %ymm1, %ymm21 {%k2}
  vpunpckhqdq %ymm1, %ymm1, %ymm6
  vpaddq %ymm15, %ymm20, %ymm8
  vmovdqa64 %ymm15, %ymm20
  vpmadd52luq %ymm21, %ymm28, %ymm20
  vmovdqa64 416(%rdx), %ymm28
  vpmadd52luq %ymm30, %ymm29, %ymm28
  vmovdqa64 %ymm5, %ymm17
  vpmadd52huq %ymm6, %ymm6, %ymm22 {%k2}
  vpmadd52luq %ymm31, %ymm16, %ymm26
  vpblendmq %ymm7, %ymm11, %ymm30 {%k2}
  vmovdqa64 224(%rdx), %ymm21
  vpmadd52huq %ymm29, %ymm29, %ymm21 {%k2}
  vpmadd52huq %ymm7, %ymm29, %ymm23
  vpmadd52luq %ymm9, %ymm29, %ymm20
  vpmadd52luq %ymm31, %ymm22, %ymm8
  vpblendmq %ymm12, %ymm6, %ymm16 {%k2}
  vpmadd52luq %ymm10, %ymm29, %ymm17
  vpaddq %ymm4, %ymm19, %ymm1
  vpmadd52luq %ymm31, %ymm21, %ymm28
  vpmadd52luq %ymm31, %ymm23, %ymm17
  vpaddq %ymm24, %ymm1, %ymm4
  vpmadd52luq %ymm16, %ymm6, %ymm27
  vpsubq %ymm25, %ymm15, %ymm6
  vpalignr $10, %ymm6, %ymm25, %ymm29 {%k3} {z}
  vpaddq %ymm29, %ymm4, %ymm4
  vmovdqa64 %ymm4, %ymm29
  vpaddq %ymm27, %ymm8, %ymm7
  vpandq 384(%rdx), %ymm6, %ymm6
  vpaddq %ymm5, %ymm26, %ymm8
  vpaddq %ymm8, %ymm20, %ymm8
  vpsrlq $32, %ymm8, %ymm9
  vpmadd52luq %ymm30, %ymm11, %ymm29
  vpaddq %ymm29, %ymm17, %ymm25
  vpsrlq $32, %ymm7, %ymm10
  vpsrlq $32, %ymm25, %ymm11
  vpsubq %ymm5, %ymm4, %ymm12
  vpaddq %ymm12, %ymm11, %ymm11
  vpaddq %ymm6, %ymm10, %ymm6
  vpshufb (%rdx), %ymm6, %ymm7 {%k4}
  vpshufb 96(%rdx), %ymm6, %ymm10
  vpsubq %ymm15, %ymm5, %ymm5
  vpaddq %ymm5, %ymm9, %ymm5
  vpalignr $10, %ymm11, %ymm5, %ymm30 {%k3} {z}
  vpshufb (%rdx), %ymm5, %ymm8 {%k4}
  vshufpd $5, %ymm6, %ymm5, %ymm5
  vpsrlq $16, %ymm5, %ymm5
  vpaddq %ymm5, %ymm7, %ymm3
  vpaddq %ymm28, %ymm4, %ymm5
  vmovdqa %ymm3, 96(%rdi)
  vpshufb (%rdx), %ymm11, %ymm25 {%k4}
  vpaddq %ymm10, %ymm25, %ymm6
  vpsrlq $32, %ymm5, %ymm7
  vpsubq %ymm4, %ymm7, %ymm4
  vpalignr $10, %ymm4, %ymm11, %ymm29 {%k3} {z}
  vpaddq %ymm30, %ymm8, %ymm2
  vmovdqa %ymm2, 64(%rdi)
  vpshufb 32(%rdx), %ymm4, %ymm9
  vpshufb (%rdx), %ymm4, %ymm5 {%k4}
  vpaddq %ymm29, %ymm6, %ymm1
  vmovdqa %ymm1, 32(%rdi)
  vpternlogq $246, 352(%rdx), %ymm10, %ymm9
  vpaddq %ymm5, %ymm9, %ymm0
  vmovdqa %ymm0, (%rdi)
  decq %rsi
  jne Lp384_ifma256_fe2_sqr_loop
  vmovdqa64 %ymm0, (%rdi)
  vmovdqa64 %ymm1, 32(%rdi)
  vmovdqa64 %ymm2, 64(%rdi)
  vmovdqa64 %ymm3, 96(%rdi)
  vzeroupper
  retq
FASTP_END fastp384_ifma256_fe2_sqr

/* Constants of the kernel above, a vector a line. */
FASTP_RODATA p384_ifma256_fe2_sqr_pool
  .p2align 6, 0x0
Lp384_ifma256_fe2_sqr_pool:
  /* byte shuffles for the fold */
  .quad 0x8080010080808080, 0x8080090880808080, 0x8080010080808080, 0x8080090880808080
  .quad 0x8080808080808080, 0x8080800605040302, 0x8080808080808080, 0x8080800605040302
  .quad 0x80800f0e0d0c0b0a, 0x8080808080808080, 0x80800f0e0d0c0b0a, 0x8080808080808080
  .quad 0x8080800a8080800a, 0x8080808080808080, 0x8080800a8080800a, 0x8080808080808080
  /* first values of sums: together 0 mod p, they keep differences and limbs positive */
  .quad 0x5b8af2c1d3fcff, 0x398d7e7d2caf82, 0x5b8af2c1d3fcff, 0x398d7e7d2caf82
  .quad 0x1245476b0a18e8, 0x14257faecbd38, 0x1245476b0a18e8, 0x14257faecbd38
  .quad 0x5e00902c7, 0x5babced20, 0x5e00902c7, 0x5babced20
  .quad 0x23f32dda4bd0, 0x6df03480b553, 0x23f32dda4bd0, 0x6df03480b553
  .quad 0x7e5fb08f0c00, 0xc67105035227, 0x7e5fb08f0c00, 0xc67105035227
  .quad 0x8902b7374f18, 0x63d96423b3c0, 0x8902b7374f18, 0x63d96423b3c0
  .quad 0x4a45969c661d, 0x7ed780514ca9, 0x4a45969c661d, 0x7ed780514ca9
  /* masks */
  .quad 0xff00000000, 0x0, 0xff00000000, 0x0
  .quad 0xffffffffffffffff, 0xffff, 0xffffffffffffffff, 0xffff
  /* 0 and 2^52 / 2^48 */
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x10, 0x10, 0x10, 0x10
#else
/* rdi = the pair, rsi = n >= 1: n squarings. The order of the instructions comes from a timed search on Granite
 * Rapids. */
FASTP_TEXT fastp384_ifma256_fe2_sqr_gnr
  .p2align 6, 0x90
FASTP_LOCAL fastp384_ifma256_fe2_sqr_gnr
  leaq Lp384_ifma256_fe2_sqr_gnr_pool(%rip), %rdx
  movl $5, %eax
  kmovd %eax, %k1
  movl $10, %eax
  kmovd %eax, %k2
  movl $522133279, %eax
  kmovd %eax, %k3
  movl $4042322160, %eax
  kmovd %eax, %k4
  vmovdqa64 (%rdi), %ymm0
  vmovdqa64 32(%rdi), %ymm1
  vmovdqa64 64(%rdi), %ymm2
  vmovdqa64 96(%rdi), %ymm3
  vmovdqa64 416(%rdx), %ymm31
  .p2align 6, 0x90
Lp384_ifma256_fe2_sqr_gnr_loop:
  vpunpckhqdq %ymm2, %ymm2, %ymm4
  vpaddq %ymm3, %ymm3, %ymm5
  vpunpcklqdq %ymm3, %ymm3, %ymm13
  vpunpckhqdq %ymm3, %ymm3, %ymm27
  vpaddq %ymm2, %ymm2, %ymm9
  vpaddq %ymm1, %ymm1, %ymm6
  vpunpckhqdq %ymm0, %ymm0, %ymm7
  vpxorq %xmm16, %xmm16, %xmm16
  vpmadd52huq %ymm6, %ymm4, %ymm16
  vpxorq %xmm22, %xmm22, %xmm22
  vpmadd52huq %ymm9, %ymm27, %ymm22
  vmovdqa64 128(%rdx), %ymm26
  vpmadd52luq %ymm4, %ymm4, %ymm26 {%k1}
  vpblendmq %ymm3, %ymm5, %ymm30 {%k2}
  vmovdqa64 192(%rdx), %ymm29
  vpmadd52luq %ymm27, %ymm27, %ymm29 {%k1}
  vpxorq %xmm28, %xmm28, %xmm28
  vpmadd52huq %ymm30, %ymm27, %ymm28
  vpxorq %xmm30, %xmm30, %xmm30
  vpmadd52luq %ymm6, %ymm13, %ymm30
  vmovdqa64 160(%rdx), %ymm18
  vpmadd52luq %ymm13, %ymm13, %ymm18 {%k1}
  vpxorq %xmm25, %xmm25, %xmm25
  vpmadd52huq %ymm6, %ymm27, %ymm25
  vmovdqa64 320(%rdx), %ymm24
  vpmadd52huq %ymm9, %ymm7, %ymm24
  vpmadd52luq %ymm9, %ymm13, %ymm26
  vpmadd52luq %ymm31, %ymm28, %ymm29
  vshufpd $5, %ymm9, %ymm6, %ymm20
  vpmadd52luq %ymm20, %ymm27, %ymm26
  vpxor %xmm11, %xmm11, %xmm11
  vpmadd52luq %ymm20, %ymm7, %ymm11
  vmovdqa64 288(%rdx), %ymm28
  vpmadd52huq %ymm6, %ymm7, %ymm28
  vpmadd52huq %ymm20, %ymm13, %ymm25
  vpunpcklqdq %ymm0, %ymm0, %ymm8
  vmovdqa64 %ymm29, %ymm23
  vpmadd52luq %ymm5, %ymm8, %ymm23
  vshufpd $5, %ymm5, %ymm9, %ymm5
  vpmadd52luq %ymm5, %ymm27, %ymm18
  vpblendmq %ymm13, %ymm5, %ymm19 {%k2}
  vpmadd52huq %ymm19, %ymm13, %ymm22
  vpmadd52luq %ymm31, %ymm22, %ymm18
  vpmadd52huq %ymm5, %ymm8, %ymm24
  vpaddq %ymm0, %ymm0, %ymm10
  vshufpd $5, %ymm6, %ymm10, %ymm12
  vpmadd52huq %ymm10, %ymm27, %ymm16
  vmovdqa64 %ymm29, %ymm15
  vpmadd52luq %ymm12, %ymm27, %ymm15
  vpmadd52huq %ymm20, %ymm8, %ymm28
  vmovdqa64 256(%rdx), %ymm27
  vpmadd52huq %ymm7, %ymm7, %ymm27 {%k2}
  vpblendmq %ymm2, %ymm9, %ymm22 {%k2}
  vpmadd52huq %ymm22, %ymm4, %ymm25
  vpunpckhqdq %ymm1, %ymm1, %ymm22
  vpmadd52huq %ymm22, %ymm22, %ymm24 {%k2}
  vpmadd52huq %ymm12, %ymm13, %ymm16
  vpmadd52luq %ymm20, %ymm4, %ymm30
  vmovdqa64 224(%rdx), %ymm13
  vpmadd52huq %ymm8, %ymm8, %ymm13 {%k2}
  vpunpcklqdq %ymm1, %ymm1, %ymm17
  vpmadd52huq %ymm17, %ymm17, %ymm28 {%k2}
  vpmadd52luq %ymm9, %ymm8, %ymm11
  vmovdqa64 %ymm18, %ymm19
  vpmadd52luq %ymm5, %ymm7, %ymm19
  vpmadd52luq %ymm31, %ymm25, %ymm26
  vpmadd52luq %ymm9, %ymm17, %ymm23
  vpmadd52huq %ymm20, %ymm17, %ymm24
  vpblendmq %ymm6, %ymm1, %ymm25 {%k2}
  vpunpcklqdq %ymm2, %ymm2, %ymm4
  vpmadd52luq %ymm4, %ymm4, %ymm15 {%k1}
  vmovdqa64 %ymm18, %ymm21
  vpmadd52luq %ymm31, %ymm28, %ymm21
  vpblendmq %ymm4, %ymm20, %ymm28 {%k2}
  vpmadd52huq %ymm28, %ymm4, %ymm16
  vpmadd52luq %ymm25, %ymm17, %ymm11
  vpmadd52luq %ymm31, %ymm24, %ymm23
  vpmadd52luq %ymm31, %ymm16, %ymm15
  vpxorq %xmm28, %xmm28, %xmm28
  vpmadd52luq %ymm6, %ymm8, %ymm28
  vpmadd52huq %ymm12, %ymm8, %ymm27
  vpxor %xmm14, %xmm14, %xmm14
  vpmadd52luq %ymm31, %ymm13, %ymm14
  vpmadd52luq %ymm31, %ymm27, %ymm28
  vpblendmq %ymm20, %ymm22, %ymm2 {%k2}
  vpblendmq %ymm10, %ymm0, %ymm27 {%k2}
  vpmadd52luq %ymm2, %ymm22, %ymm19
  vpaddq %ymm19, %ymm23, %ymm4
  vpsrlq $32, %ymm4, %ymm5
  vpsubq %ymm29, %ymm18, %ymm6
  vpshufb 64(%rdx), %ymm29, %ymm17
  vpaddq %ymm17, %ymm26, %ymm9
  vpblendmq %ymm12, %ymm7, %ymm26 {%k2}
  vpaddq %ymm9, %ymm21, %ymm20
  vpshufb (%rdx), %ymm29, %ymm10
  vpaddq %ymm10, %ymm30, %ymm10
  vpaddq %ymm11, %ymm20, %ymm11
  vpsrlq $32, %ymm11, %ymm12
  vpalignr $10, %ymm6, %ymm29, %ymm24 {%k3} {z}
  vpmadd52luq %ymm27, %ymm8, %ymm14
  vpaddq %ymm24, %ymm10, %ymm8
  vpsubq %ymm18, %ymm9, %ymm13
  vpandq 384(%rdx), %ymm6, %ymm6
  vpaddq %ymm8, %ymm15, %ymm8
  vpaddq %ymm6, %ymm5, %ymm18
  vpaddq %ymm14, %ymm8, %ymm24
  vpshufb (%rdx), %ymm18, %ymm4 {%k4}
  vpaddq %ymm8, %ymm28, %ymm5
  vpsubq %ymm9, %ymm8, %ymm6
  vpmadd52luq %ymm26, %ymm7, %ymm9
  vpaddq %ymm13, %ymm12, %ymm7
  vpalignr $10, %ymm7, %ymm18, %ymm30 {%k3} {z}
  vpaddq %ymm5, %ymm9, %ymm14
  vpaddq %ymm30, %ymm4, %ymm3
  vpsrlq $32, %ymm14, %ymm4
  vpaddq %ymm6, %ymm4, %ymm4
  vpalignr $10, %ymm4, %ymm7, %ymm1 {%k3} {z}
  vpshufb (%rdx), %ymm4, %ymm14 {%k4}
  vpshufb (%rdx), %ymm7, %ymm11 {%k4}
  vpaddq %ymm1, %ymm11, %ymm2
  vpsrlq $32, %ymm24, %ymm5
  vpsubq %ymm8, %ymm5, %ymm5
  vpshufb (%rdx), %ymm5, %ymm24 {%k4}
  vpalignr $10, %ymm5, %ymm4, %ymm30 {%k3} {z}
  vpshufb 32(%rdx), %ymm5, %ymm5
  vpshufb 96(%rdx), %ymm18, %ymm7
  vpaddq %ymm7, %ymm14, %ymm4
  vpaddq %ymm30, %ymm4, %ymm1
  vpternlogq $246, 352(%rdx), %ymm7, %ymm5
  vpaddq %ymm5, %ymm24, %ymm0
  decq %rsi
  jne Lp384_ifma256_fe2_sqr_gnr_loop
  vmovdqa64 %ymm0, (%rdi)
  vmovdqa64 %ymm1, 32(%rdi)
  vmovdqa64 %ymm2, 64(%rdi)
  vmovdqa64 %ymm3, 96(%rdi)
  vzeroupper
  retq
FASTP_END fastp384_ifma256_fe2_sqr_gnr

/* Constants of the kernel above, a vector a line. */
FASTP_RODATA p384_ifma256_fe2_sqr_gnr_pool
  .p2align 6, 0x0
Lp384_ifma256_fe2_sqr_gnr_pool:
  /* byte shuffles for the fold */
  .quad 0x8080010080808080, 0x8080090880808080, 0x8080010080808080, 0x8080090880808080
  .quad 0x8080808080808080, 0x8080800605040302, 0x8080808080808080, 0x8080800605040302
  .quad 0x80800f0e0d0c0b0a, 0x8080808080808080, 0x80800f0e0d0c0b0a, 0x8080808080808080
  .quad 0x8080800a8080800a, 0x8080808080808080, 0x8080800a8080800a, 0x8080808080808080
  /* first values of sums: together 0 mod p, they keep differences and limbs positive */
  .quad 0x5b8af2c1d3fcff, 0x398d7e7d2caf82, 0x5b8af2c1d3fcff, 0x398d7e7d2caf82
  .quad 0x1245476b0a18e8, 0x14257faecbd38, 0x1245476b0a18e8, 0x14257faecbd38
  .quad 0x5e00902c7, 0x5babced20, 0x5e00902c7, 0x5babced20
  .quad 0x23f32dda4bd0, 0x6df03480b553, 0x23f32dda4bd0, 0x6df03480b553
  .quad 0x7e5fb08f0c00, 0xc67105035227, 0x7e5fb08f0c00, 0xc67105035227
  .quad 0x8902b7374f18, 0x63d96423b3c0, 0x8902b7374f18, 0x63d96423b3c0
  .quad 0x4a45969c661d, 0x7ed780514ca9, 0x4a45969c661d, 0x7ed780514ca9
  /* masks */
  .quad 0xff00000000, 0x0, 0xff00000000, 0x0
  .quad 0xffffffffffffffff, 0xffff, 0xffffffffffffffff, 0xffff
  /* 2^52 / 2^48 */
  .quad 0x10, 0x10, 0x10, 0x10
#endif

/* The pair at rdi times the pair at rsi, element by element. The order of the instructions comes from a timed search
 * on Ice Lake. */
FASTP_TEXT fastp384_ifma256_fe2_mul
  .p2align 6, 0x90
FASTP_LOCAL fastp384_ifma256_fe2_mul
  leaq Lp384_ifma256_fe2_mul_pool(%rip), %rdx
  movl $5, %eax
  kmovd %eax, %k1
  movl $10, %eax
  kmovd %eax, %k2
  movl $1061109567, %eax
  kmovd %eax, %k3
  movl $4042322160, %eax
  kmovd %eax, %k4
  vmovdqa64 (%rdi), %ymm0
  vmovdqa64 32(%rdi), %ymm1
  vmovdqa64 64(%rdi), %ymm2
  vmovdqa64 96(%rdi), %ymm3
  vmovdqa64 512(%rdx), %ymm31
  vmovddup (%rsi), %ymm30
  vmovddup 96(%rsi), %ymm13
  vmovddup 32(%rsi), %ymm29
  vmovddup 64(%rsi), %ymm28
  vmovdqa64 192(%rdx), %ymm21
  vpmadd52luq %ymm3, %ymm13, %ymm21
  vmovdqa64 128(%rdx), %ymm27
  vpmadd52luq %ymm2, %ymm28, %ymm27
  vshufpd $5, %ymm0, %ymm3, %ymm4
  vpxorq %xmm26, %xmm26, %xmm26
  vpmadd52luq %ymm0, %ymm30, %ymm26
  vshufpd $5, %ymm2, %ymm1, %ymm5
  vpxorq %xmm17, %xmm17, %xmm17
  vpmadd52huq %ymm5, %ymm13, %ymm17
  vmovdqa64 160(%rdx), %ymm7
  vpmadd52luq %ymm2, %ymm13, %ymm7
  vpxorq %xmm23, %xmm23, %xmm23
  vpmadd52huq %ymm4, %ymm28, %ymm23 {%k1}
  vpmadd52huq %ymm4, %ymm29, %ymm17 {%k1}
  vshufpd $5, %ymm1, %ymm0, %ymm11
  vmovdqa64 352(%rdx), %ymm25
  vpmadd52huq %ymm11, %ymm28, %ymm25
  vpmadd52luq %ymm3, %ymm28, %ymm7
  vmovdqa64 288(%rdx), %ymm24
  vpmadd52huq %ymm11, %ymm30, %ymm24
  vmovdqa64 448(%rdx), %ymm22
  vpmadd52huq %ymm4, %ymm13, %ymm22 {%k1}
  vpxorq %xmm20, %xmm20, %xmm20
  vpmadd52huq %ymm11, %ymm13, %ymm20
  vmovdqa64 256(%rdx), %ymm19
  vpmadd52huq %ymm4, %ymm30, %ymm19 {%k2}
  vmovdqa64 320(%rdx), %ymm18
  vpmadd52huq %ymm11, %ymm29, %ymm18
  vpmadd52huq %ymm5, %ymm29, %ymm25
  vmovdqa 96(%rsi), %ymm10
  vpunpckhqdq %ymm10, %ymm10, %ymm10
  vmovdqa64 224(%rdx), %ymm16
  vpmadd52luq %ymm4, %ymm10, %ymm16 {%k1}
  vpmadd52huq %ymm2, %ymm10, %ymm23
  vmovddup 8(%rsi), %ymm15
  vmovddup 40(%rsi), %ymm14
  vpmadd52huq %ymm3, %ymm14, %ymm17
  vpmadd52huq %ymm2, %ymm14, %ymm20
  vpmadd52luq %ymm4, %ymm15, %ymm27 {%k1}
  vpmadd52huq %ymm3, %ymm10, %ymm22
  vpmadd52huq %ymm2, %ymm15, %ymm25
  vpmadd52huq %ymm0, %ymm15, %ymm24
  vpxor %xmm6, %xmm6, %xmm6
  vpmadd52luq %ymm11, %ymm15, %ymm6
  vmovddup 72(%rsi), %ymm12
  vpmadd52huq %ymm0, %ymm12, %ymm25
  vpmadd52luq %ymm5, %ymm12, %ymm27
  vpmadd52huq %ymm4, %ymm13, %ymm25 {%k2}
  vshufpd $5, %ymm3, %ymm2, %ymm8
  vpmadd52luq %ymm8, %ymm10, %ymm21
  vpmadd52huq %ymm8, %ymm28, %ymm17
  vpmadd52luq %ymm8, %ymm12, %ymm7
  vpmadd52luq %ymm4, %ymm12, %ymm21 {%k1}
  vpmadd52huq %ymm8, %ymm29, %ymm20
  vpmadd52huq %ymm8, %ymm13, %ymm23
  vpmadd52huq %ymm4, %ymm29, %ymm24 {%k2}
  vpmadd52luq %ymm11, %ymm10, %ymm27
  vpmadd52luq %ymm0, %ymm29, %ymm6
  vpmadd52luq %ymm31, %ymm24, %ymm6
  vpmadd52luq %ymm4, %ymm14, %ymm6 {%k2}
  vpmadd52luq %ymm1, %ymm30, %ymm6
  vpmadd52luq %ymm3, %ymm29, %ymm27
  vpmadd52huq %ymm1, %ymm15, %ymm18
  vpmadd52luq %ymm1, %ymm13, %ymm27
  vpmadd52huq %ymm1, %ymm12, %ymm20
  vpmadd52luq %ymm31, %ymm19, %ymm26
  vpmadd52luq %ymm4, %ymm15, %ymm26 {%k2}
  vpmadd52luq %ymm5, %ymm10, %ymm7
  vpmadd52huq %ymm2, %ymm12, %ymm17
  vpmadd52huq %ymm3, %ymm15, %ymm20
  vpmadd52luq %ymm8, %ymm14, %ymm27
  vpmadd52huq %ymm5, %ymm30, %ymm18
  vpmadd52luq %ymm31, %ymm22, %ymm16
  vmovdqa64 %ymm16, %ymm24
  vpmadd52luq %ymm3, %ymm30, %ymm24
  vpmadd52huq %ymm1, %ymm10, %ymm17
  vpshufb 64(%rdx), %ymm16, %ymm9
  vpaddq %ymm7, %ymm9, %ymm7
  vpmadd52huq %ymm3, %ymm12, %ymm23
  vpmadd52luq %ymm31, %ymm23, %ymm21
  vmovdqa64 %ymm21, %ymm23
  vpmadd52luq %ymm0, %ymm28, %ymm23
  vmovdqa64 %ymm21, %ymm22
  vpmadd52luq %ymm8, %ymm15, %ymm22
  vpmadd52huq %ymm8, %ymm30, %ymm25
  vpmadd52huq %ymm4, %ymm30, %ymm20 {%k1}
  vpaddq %ymm16, %ymm27, %ymm9
  vpmadd52huq %ymm1, %ymm14, %ymm25
  vpmadd52luq %ymm0, %ymm13, %ymm24
  vpmadd52luq %ymm5, %ymm14, %ymm24
  vpmadd52huq %ymm0, %ymm10, %ymm20
  vpmadd52luq %ymm11, %ymm14, %ymm23
  vpmadd52huq %ymm4, %ymm28, %ymm18 {%k2}
  vpmadd52luq %ymm5, %ymm15, %ymm23
  vpmadd52luq %ymm2, %ymm30, %ymm23
  vpsubq %ymm16, %ymm21, %ymm15
  vpandq 416(%rdx), %ymm15, %ymm8
  vpmadd52luq %ymm2, %ymm29, %ymm24
  vpmadd52luq %ymm4, %ymm12, %ymm23 {%k2}
  vpalignr $10, %ymm15, %ymm16, %ymm2 {%k3} {z}
  vpaddq %ymm2, %ymm9, %ymm9
  vpmadd52luq %ymm4, %ymm10, %ymm22 {%k2}
  vpmadd52luq %ymm31, %ymm25, %ymm22
  vpmadd52huq %ymm0, %ymm14, %ymm18
  vpmadd52luq %ymm1, %ymm29, %ymm23
  vpmadd52luq %ymm1, %ymm28, %ymm22
  vpaddq %ymm22, %ymm24, %ymm15
  vpmadd52luq %ymm11, %ymm12, %ymm15
  vpshufb (%rdx), %ymm16, %ymm10
  vpaddq %ymm10, %ymm9, %ymm10
  vpmadd52huq %ymm5, %ymm28, %ymm20
  vpmadd52luq %ymm31, %ymm20, %ymm10
  vpmadd52luq %ymm31, %ymm17, %ymm7
  vpmadd52luq %ymm4, %ymm14, %ymm7 {%k1}
  vpaddq %ymm6, %ymm7, %ymm1
  vpaddq %ymm26, %ymm10, %ymm4
  vpsubq %ymm21, %ymm7, %ymm5
  vpsrlq $32, %ymm4, %ymm12
  vpaddq %ymm1, %ymm10, %ymm6
  vmovdqa64 480(%rdx), %ymm13
  vpsubq %ymm10, %ymm13, %ymm13
  vpaddq %ymm13, %ymm12, %ymm9
  vpsubq %ymm7, %ymm10, %ymm10
  vpshufb 32(%rdx), %ymm9, %ymm11
  vpshufb (%rdx), %ymm9, %ymm4 {%k4}
  vpsrlq $32, %ymm6, %ymm12
  vpaddq %ymm10, %ymm12, %ymm19
  vpshufb (%rdx), %ymm19, %ymm6 {%k4}
  vpalignr $10, %ymm9, %ymm19, %ymm3 {%k3} {z}
  vpsrlq $32, %ymm15, %ymm9
  vpaddq %ymm8, %ymm9, %ymm10
  vpshufb (%rdx), %ymm10, %ymm15 {%k4}
  vpshufb 96(%rdx), %ymm10, %ymm8
  vpaddq %ymm3, %ymm6, %ymm6
  vpaddq %ymm6, %ymm8, %ymm1
  vpmadd52luq %ymm31, %ymm18, %ymm7
  vpternlogq $246, 384(%rdx), %ymm8, %ymm11
  vpaddq %ymm4, %ymm11, %ymm4
  vpaddq %ymm7, %ymm23, %ymm6
  vpsrlq $32, %ymm6, %ymm7
  vpaddq %ymm5, %ymm7, %ymm5
  vpalignr $10, %ymm19, %ymm5, %ymm30 {%k3} {z}
  vpalignr $10, %ymm5, %ymm10, %ymm11 {%k3} {z}
  vpaddq %ymm11, %ymm15, %ymm3
  vpshufb (%rdx), %ymm5, %ymm6 {%k4}
  vpaddq %ymm30, %ymm6, %ymm2
  vmovdqa %ymm4, %ymm0
  vmovdqa64 %ymm0, (%rdi)
  vmovdqa64 %ymm1, 32(%rdi)
  vmovdqa64 %ymm2, 64(%rdi)
  vmovdqa64 %ymm3, 96(%rdi)
  vzeroupper
  retq
FASTP_END fastp384_ifma256_fe2_mul

/* Constants of the kernel above, a vector a line. */
FASTP_RODATA p384_ifma256_fe2_mul_pool
  .p2align 6, 0x0
Lp384_ifma256_fe2_mul_pool:
  /* byte shuffles for the fold */
  .quad 0x8080010080808080, 0x8080090880808080, 0x8080010080808080, 0x8080090880808080
  .quad 0x8080808080808080, 0x8080070605040302, 0x8080808080808080, 0x8080070605040302
  .quad 0x80800f0e0d0c0b0a, 0x8080808080808080, 0x80800f0e0d0c0b0a, 0x8080808080808080
  .quad 0x8080800a8080800a, 0x8080808080808080, 0x8080800a8080800a, 0x8080808080808080
  /* first values of sums: together 0 mod p, they keep differences and limbs positive */
  .quad 0x9ccee6506bf2ef, 0x69cfe234b9b5df, 0x9ccee6506bf2ef, 0x69cfe234b9b5df
  .quad 0x46831e5f557203, 0x248603a38fd547, 0x46831e5f557203, 0x248603a38fd547
  .quad 0x12434c2e44158b, 0x14d694a23d596, 0x12434c2e44158b, 0x14d694a23d596
  .quad 0x4f9ebdacc, 0x4dbc496cb, 0x4f9ebdacc, 0x4dbc496cb
  .quad 0x5ad386843c3e, 0x457ab4da2dc8, 0x5ad386843c3e, 0x457ab4da2dc8
  .quad 0xde46727a8397, 0xba1a52552aad, 0xde46727a8397, 0xba1a52552aad
  .quad 0x4011391b32f2, 0x72cadd27a23b, 0x4011391b32f2, 0x72cadd27a23b
  .quad 0x481cc9f35b61, 0x473b496d05f3, 0x481cc9f35b61, 0x473b496d05f3
  /* masks */
  .quad 0xff00000000, 0x0, 0xff00000000, 0x0
  .quad 0xffffffffffffffff, 0xffff, 0xffffffffffffffff, 0xffff
  /* 0, one more first value, and 2^52 / 2^48 */
  .quad 0x0, 0x0, 0x0, 0x0
  .quad 0x1284b927403e430, 0xd347f34cbd87ad, 0x1284b927403e430, 0xd347f34cbd87ad
  .quad 0x10, 0x10, 0x10, 0x10

/* (r, a, n) and (r, a, b); r is not b. */
FASTP_TEXT h2g384_sqrn2_ifma
  .p2align 6
FASTP_LOCAL h2g384_sqrn2_ifma
  COPY %ymm0, 32, 128
  movq %rdx, %rsi
  jmp TUNED(fastp384_ifma256_fe2_sqr)
FASTP_END h2g384_sqrn2_ifma

FASTP_TEXT h2g384_mul2_ifma
  .p2align 6
FASTP_LOCAL h2g384_mul2_ifma
  COPY %ymm0, 32, 128
  movq %rdx, %rsi
  jmp fastp384_ifma256_fe2_mul
FASTP_END h2g384_mul2_ifma

/* ---- P-521, pairs in IFMA lanes of 512 bits ---- */
/* An element has eleven limbs; limb i begins at bit ceil(521 i / 11) and is 47 or 48 bits wide. A pair lies in three
 * vectors, 192 bytes aligned to 64: limb 3 l + v + 3 mod 11 of element e is word 2 l + e of vector v, and the last
 * two words of vector 2 are padding. In the order f = 10 - 4 v - l the limbs are, up to their widths, the
 * coefficients of a polynomial in t with t^11 = 2, so a product is a cyclic convolution with doubling where it
 * wraps. A window is four consecutive coefficients of both elements. Sums of high halves move up by 52 less the
 * width, and a carry goes to the same lane of the next vector, or of the first vector after a rotation. */

/* (zmm0, zmm1, zmm2) times the pair at rsi, element by element, to the same registers; rdx = 128 bytes of room.
 * Limbs in the registers below 2^52 (register 0: 2^51) with padding 0; in memory below 2^51, padding not read. The
 * limbs of the result are at most 2^width - 1 + 2^14, its padding 0. Changes zmm3 to zmm28, k5 and eax.
 * Eleven windows of one factor, each times three broadcast limbs of the other: 66 multiply-adds, in the order of the
 * formula. */
FASTP_TEXT fastp521z_product
  .p2align 6
FASTP_LOCAL fastp521z_product
  movl $63, %eax
  kmovw %eax, %k5
  vmovdqa64 (%rsi), %zmm3
  vpaddq %zmm3, %zmm3, %zmm3
  vmovdqa64 %zmm3, (%rdx)
  vmovdqa64 64(%rsi), %zmm3
  vpaddq %zmm3, %zmm3, %zmm3
  vmovdqa64 %zmm3, 64(%rdx)
  vpaddq %zmm0, %zmm0, %zmm3
  valignq $2, %zmm0, %zmm1, %zmm6
  valignq $4, %zmm0, %zmm1, %zmm5
  valignq $6, %zmm0, %zmm1, %zmm4
  valignq $2, %zmm1, %zmm2, %zmm9
  valignq $4, %zmm1, %zmm2, %zmm8
  valignq $6, %zmm1, %zmm2, %zmm7
  valignq $2, %zmm7, %zmm3, %zmm12
  valignq $4, %zmm7, %zmm3, %zmm11
  valignq $6, %zmm7, %zmm3, %zmm10
  vpxorq %xmm13, %xmm13, %xmm13
  vpxorq %xmm14, %xmm14, %xmm14
  vpxorq %xmm15, %xmm15, %xmm15
  vpxorq %xmm16, %xmm16, %xmm16
  vpxorq %xmm17, %xmm17, %xmm17
  vpxorq %xmm18, %xmm18, %xmm18
  vpxorq %xmm19, %xmm19, %xmm19
  vpxorq %xmm20, %xmm20, %xmm20
  vpxorq %xmm21, %xmm21, %xmm21
  vpxorq %xmm22, %xmm22, %xmm22
  vpxorq %xmm23, %xmm23, %xmm23
  vpxorq %xmm24, %xmm24, %xmm24
  vbroadcasti64x2 160(%rsi), %zmm25
  vpmadd52luq %zmm25, %zmm0, %zmm13
  vpmadd52huq %zmm25, %zmm0, %zmm19
  vpmadd52luq %zmm25, %zmm1, %zmm14
  vpmadd52huq %zmm25, %zmm1, %zmm20
  vpmadd52luq %zmm25, %zmm12, %zmm15
  vpmadd52huq %zmm25, %zmm12, %zmm21
  vbroadcasti64x2 144(%rsi), %zmm26
  vpmadd52luq %zmm26, %zmm6, %zmm16
  vpmadd52huq %zmm26, %zmm6, %zmm22
  vpmadd52luq %zmm26, %zmm9, %zmm17
  vpmadd52huq %zmm26, %zmm9, %zmm23
  vpmadd52luq %zmm26, %zmm11, %zmm18
  vpmadd52huq %zmm26, %zmm11, %zmm24
  vbroadcasti64x2 128(%rsi), %zmm25
  vpmadd52luq %zmm25, %zmm5, %zmm13
  vpmadd52huq %zmm25, %zmm5, %zmm19
  vpmadd52luq %zmm25, %zmm8, %zmm14
  vpmadd52huq %zmm25, %zmm8, %zmm20
  vpmadd52luq %zmm25, %zmm10, %zmm15
  vpmadd52huq %zmm25, %zmm10, %zmm21
  vbroadcasti64x2 112(%rsi), %zmm26
  vbroadcasti64x2 112(%rdx), %zmm28
  vpmadd52luq %zmm26, %zmm4, %zmm16
  vpmadd52huq %zmm26, %zmm4, %zmm22
  vpmadd52luq %zmm26, %zmm7, %zmm17
  vpmadd52huq %zmm26, %zmm7, %zmm23
  vpmadd52luq %zmm28, %zmm0, %zmm18
  vpmadd52huq %zmm28, %zmm0, %zmm24
  vbroadcasti64x2 96(%rsi), %zmm25
  vbroadcasti64x2 96(%rdx), %zmm27
  vpmadd52luq %zmm25, %zmm1, %zmm13
  vpmadd52huq %zmm25, %zmm1, %zmm19
  vpmadd52luq %zmm25, %zmm12, %zmm14
  vpmadd52huq %zmm25, %zmm12, %zmm20
  vpmadd52luq %zmm27, %zmm6, %zmm15
  vpmadd52huq %zmm27, %zmm6, %zmm21
  vbroadcasti64x2 80(%rsi), %zmm26
  vbroadcasti64x2 80(%rdx), %zmm28
  vpmadd52luq %zmm26, %zmm9, %zmm16
  vpmadd52huq %zmm26, %zmm9, %zmm22
  vpmadd52luq %zmm26, %zmm11, %zmm17
  vpmadd52huq %zmm26, %zmm11, %zmm23
  vpmadd52luq %zmm28, %zmm5, %zmm18
  vpmadd52huq %zmm28, %zmm5, %zmm24
  vbroadcasti64x2 64(%rsi), %zmm25
  vbroadcasti64x2 64(%rdx), %zmm27
  vpmadd52luq %zmm25, %zmm8, %zmm13
  vpmadd52huq %zmm25, %zmm8, %zmm19
  vpmadd52luq %zmm25, %zmm10, %zmm14
  vpmadd52huq %zmm25, %zmm10, %zmm20
  vpmadd52luq %zmm27, %zmm4, %zmm15
  vpmadd52huq %zmm27, %zmm4, %zmm21
  vbroadcasti64x2 48(%rsi), %zmm26
  vbroadcasti64x2 48(%rdx), %zmm28
  vpmadd52luq %zmm26, %zmm7, %zmm16
  vpmadd52huq %zmm26, %zmm7, %zmm22
  vpmadd52luq %zmm28, %zmm0, %zmm17
  vpmadd52huq %zmm28, %zmm0, %zmm23
  vpmadd52luq %zmm28, %zmm1, %zmm18
  vpmadd52huq %zmm28, %zmm1, %zmm24
  vbroadcasti64x2 32(%rsi), %zmm25
  vbroadcasti64x2 32(%rdx), %zmm27
  vpmadd52luq %zmm25, %zmm12, %zmm13
  vpmadd52huq %zmm25, %zmm12, %zmm19
  vpmadd52luq %zmm27, %zmm6, %zmm14
  vpmadd52huq %zmm27, %zmm6, %zmm20
  vpmadd52luq %zmm27, %zmm9, %zmm15
  vpmadd52huq %zmm27, %zmm9, %zmm21
  vbroadcasti64x2 16(%rsi), %zmm26
  vbroadcasti64x2 16(%rdx), %zmm28
  vpmadd52luq %zmm26, %zmm11, %zmm16
  vpmadd52huq %zmm26, %zmm11, %zmm22
  vpmadd52luq %zmm28, %zmm5, %zmm17
  vpmadd52huq %zmm28, %zmm5, %zmm23
  vpmadd52luq %zmm28, %zmm8, %zmm18
  vpmadd52huq %zmm28, %zmm8, %zmm24
  vbroadcasti64x2 (%rsi), %zmm25
  vbroadcasti64x2 (%rdx), %zmm27
  vpmadd52luq %zmm25, %zmm10, %zmm13
  vpmadd52huq %zmm25, %zmm10, %zmm19
  vpmadd52luq %zmm27, %zmm4, %zmm14
  vpmadd52huq %zmm27, %zmm4, %zmm20
  vpmadd52luq %zmm27, %zmm7, %zmm15
  vpmadd52huq %zmm27, %zmm7, %zmm21
  vpaddq %zmm16, %zmm13, %zmm13
  vpaddq %zmm22, %zmm19, %zmm19
  vpaddq %zmm17, %zmm14, %zmm14
  vpaddq %zmm23, %zmm20, %zmm20
  vpaddq %zmm18, %zmm15, %zmm15
  vpaddq %zmm24, %zmm21, %zmm21
  vpsllq $5, %zmm19, %zmm19
  vpaddq %zmm19, %zmm14, %zmm14
  vpsrlvq Lp521z_widths1(%rip), %zmm14, %zmm3
  vpsllvq Lp521z_gaps1(%rip), %zmm20, %zmm20
  vpaddq %zmm20, %zmm3, %zmm3
  vpaddq %zmm3, %zmm15, %zmm15
  vpsrlq $48, %zmm15, %zmm3 {%k5}
  vpsllq $4, %zmm21, %zmm21 {%k5} {z}
  vpaddq %zmm21, %zmm3, %zmm3
  vshufi64x2 $147, %zmm3, %zmm3, %zmm3
  vpaddq %zmm3, %zmm13, %zmm13
  vpandq Lp521z_mask0(%rip), %zmm13, %zmm0
  vpsrlq $47, %zmm13, %zmm3
  vpandq Lp521z_mask1(%rip), %zmm14, %zmm1
  vpaddq %zmm3, %zmm1, %zmm1
  vpandq Lp521z_mask2(%rip), %zmm15, %zmm2
  retq
FASTP_END fastp521z_product

/* Masks of the limbs of the three vectors; the widths in vector 1, and 52 less these. */
FASTP_RODATA p521z_product
  .p2align 6, 0x0
Lp521z_mask0:
  .quad 0x7fffffffffff, 0x7fffffffffff, 0x7fffffffffff, 0x7fffffffffff
  .quad 0x7fffffffffff, 0x7fffffffffff, 0x7fffffffffff, 0x7fffffffffff
  .p2align 6, 0x0
Lp521z_mask1:
  .quad 0x7fffffffffff, 0x7fffffffffff, 0x7fffffffffff, 0x7fffffffffff
  .quad 0x7fffffffffff, 0x7fffffffffff, 0xffffffffffff, 0xffffffffffff
  .p2align 6, 0x0
Lp521z_mask2:
  .quad 0xffffffffffff, 0xffffffffffff, 0xffffffffffff, 0xffffffffffff
  .quad 0xffffffffffff, 0xffffffffffff, 0x0, 0x0
  .p2align 6, 0x0
Lp521z_widths1:
  .quad 0x2f, 0x2f, 0x2f, 0x2f
  .quad 0x2f, 0x2f, 0x30, 0x30
  .p2align 6, 0x0
Lp521z_gaps1:
  .quad 0x5, 0x5, 0x5, 0x5
  .quad 0x5, 0x5, 0x4, 0x4

#ifdef SCHEDULE_ICX
/* rdi = a pair and 256 bytes of room behind it, rsi = n >= 1: n squarings in place. Limbs at most 2^(width + 1) +
 * 2^30 in and 2^width - 1 + 2^12 out, padding 0. Changes all vector registers, k5, rcx, rdx and rsi; uses no stack.
 * Each product of two different limbs is taken once, with one factor doubled: 36 multiply-adds, on windows from
 * permutations and limbs broadcast from the room. The order of the instructions comes from a timed search on Ice
 * Lake. */
FASTP_TEXT p521z_squarings
  .p2align 6
FASTP_STATIC p521z_squarings
  prefetcht1 p521z_squarings+768(%rip)
  leaq 960(%rdi), %rdx
  leaq Lp521z_squarings_pool-64(%rip), %rcx
  kmovb 1152(%rcx), %k5
  vmovdqa64 (%rdi), %zmm0
  vmovdqa64 64(%rdi), %zmm1
  vmovdqa64 128(%rdi), %zmm2
  .p2align 6
Lp521z_squarings_loop:
  vpaddq %zmm1, %zmm1, %zmm31
  vpaddq %zmm0, %zmm0, %zmm30
  vmovdqa64 %zmm1, -768(%rdx)
  vmovdqa64 320(%rcx), %zmm29
  vpermi2q %zmm1, %zmm0, %zmm29
  vmovdqa64 448(%rcx), %zmm28
  vpermi2q %zmm31, %zmm2, %zmm28
  vmovdqa64 576(%rcx), %zmm27
  vpermi2q %zmm30, %zmm2, %zmm27
  vpsllvq 64(%rcx), %zmm2, %zmm22
  vmovdqa64 384(%rcx), %zmm26
  vmovdqa64 640(%rcx), %zmm25
  vpermi2q %zmm30, %zmm1, %zmm26
  vmovdqa64 %zmm30, -704(%rdx)
  vpermi2q %zmm26, %zmm0, %zmm25
  vmovdqa64 %zmm2, -640(%rdx)
  vpxorq %zmm23, %zmm23, %zmm23
  vbroadcasti64x2 -608(%rdx), %zmm24
  vpmadd52luq %zmm24, %zmm30, %zmm23
  vmovdqa64 192(%rcx), %zmm21
  vpermi2q %zmm22, %zmm2, %zmm21
  vshufi64x2 $6, %zmm30, %zmm31, %zmm20
  vshufi64x2 $152, %zmm30, %zmm1, %zmm19
  vmovdqa64 %zmm31, -576(%rdx)
  vpxorq %zmm17, %zmm17, %zmm17
  valignq $2, %zmm31, %zmm22, %zmm18
  vmovdqa64 256(%rcx), %zmm16
  vpermi2q %zmm30, %zmm2, %zmm16
  vpmadd52huq %zmm26, %zmm25, %zmm17
  vbroadcasti64x2 -528(%rdx), %zmm15
  vpxor %xmm0, %xmm0, %xmm14
  vpmadd52luq %zmm15, %zmm30, %zmm14
  vshufi64x2 $0, %zmm22, %zmm31, %zmm13
  valignq $6, %zmm30, %zmm31, %zmm12
  vmovdqa64 128(%rcx), %zmm2
  vpermi2q %zmm30, %zmm1, %zmm2
  vpxor %xmm0, %xmm0, %xmm9
  vpxor %xmm7, %xmm7, %xmm7
  vpxor %xmm0, %xmm0, %xmm10
  vpmadd52huq %zmm24, %zmm22, %zmm10
  vpmadd52luq %zmm24, %zmm22, %zmm9
  vpxorq %zmm22, %zmm22, %zmm22
  vshufi64x2 $78, %zmm31, %zmm30, %zmm8
  vpmadd52luq %zmm27, %zmm28, %zmm7
  valignq $2, %zmm30, %zmm31, %zmm6
  vpmadd52huq %zmm15, %zmm30, %zmm10
  vpmadd52huq %zmm24, %zmm30, %zmm22
  vpxorq %zmm30, %zmm30, %zmm30
  vpmadd52huq %zmm31, %zmm24, %zmm30
  vpmadd52huq %zmm16, %zmm21, %zmm10
  vpxor %xmm0, %xmm0, %xmm15
  vpmadd52huq %zmm20, %zmm19, %zmm15
  vpsllvq 512(%rcx), %zmm29, %zmm5
  vpmadd52luq %zmm29, %zmm5, %zmm23
  vpmadd52huq %zmm27, %zmm28, %zmm17
  vpxorq %zmm28, %zmm28, %zmm28
  vpmadd52luq %zmm31, %zmm24, %zmm28
  vbroadcasti64x2 -624(%rdx), %zmm31
  vpmadd52huq %zmm31, %zmm6, %zmm22
  vpmadd52huq %zmm31, %zmm18, %zmm30
  vpmadd52luq %zmm16, %zmm21, %zmm9
  vpmadd52luq %zmm26, %zmm25, %zmm28
  vpmadd52huq %zmm2, %zmm13, %zmm10
  vbroadcasti64x2 -640(%rdx), %zmm27
  vpmadd52huq %zmm27, %zmm8, %zmm15
  vpmadd52luq %zmm31, %zmm18, %zmm7
  vbroadcasti64x2 -560(%rdx), %zmm26
  vpmadd52luq %zmm26, %zmm8, %zmm9
  vpmadd52luq %zmm20, %zmm19, %zmm23
  vbroadcasti64x2 -704(%rdx), %zmm25
  vpmadd52huq %zmm12, %zmm25, %zmm17
  vbroadcasti64x2 -688(%rdx), %zmm24
  vpmadd52huq %zmm24, %zmm8, %zmm30
  vpmadd52luq %zmm2, %zmm13, %zmm14
  vpmadd52huq %zmm26, %zmm8, %zmm10
  vbroadcasti64x2 -720(%rdx), %zmm26
  vpmadd52huq %zmm12, %zmm26, %zmm15
  vpmadd52huq %zmm29, %zmm5, %zmm22
  vpmadd52luq %zmm27, %zmm8, %zmm23
  vbroadcasti64x2 -544(%rdx), %zmm29
  vpmadd52luq %zmm6, %zmm29, %zmm14
  vpmadd52luq %zmm12, %zmm25, %zmm7
  vpmadd52luq %zmm24, %zmm8, %zmm28
  vpaddq %zmm17, %zmm30, %zmm30
  vpmadd52luq %zmm12, %zmm26, %zmm23
  vpmadd52huq %zmm6, %zmm29, %zmm10
  vpsllvq 704(%rcx), %zmm30, %zmm30
  vmovdqa64 %zmm30, %zmm29
  vpsllvq 768(%rcx), %zmm10, %zmm29 {%k5}
  vshufi64x2 $147, %zmm29, %zmm29, %zmm29
  vpaddq %zmm7, %zmm28, %zmm28
  vpmadd52luq %zmm31, %zmm6, %zmm23
  vpaddq %zmm22, %zmm15, %zmm15
  vpaddq %zmm14, %zmm9, %zmm9
  vpsllq $5, %zmm15, %zmm15
  vpaddq %zmm15, %zmm28, %zmm26
  vpsrlvq 832(%rcx), %zmm26, %zmm31
  vpaddq %zmm30, %zmm9, %zmm9
  vpandq 1024(%rcx), %zmm9, %zmm11
  vpaddq %zmm23, %zmm29, %zmm23
  vpsrlq $47, %zmm23, %zmm29
  vpandq 960(%rcx), %zmm26, %zmm26
  vpaddq %zmm31, %zmm11, %zmm11 {%k5}
  vpsrlvq 896(%rcx), %zmm9, %zmm31 {%k5}
  vshufi64x2 $147, %zmm31, %zmm31, %zmm31
  vpaddq %zmm29, %zmm26, %zmm1
  vpandq 1088(%rcx), %zmm23, %zmm23
  vpaddq %zmm31, %zmm23, %zmm0
  vmovdqa64 %zmm11, %zmm2
  decq %rsi
  jne Lp521z_squarings_loop
  vmovdqa64 %zmm0, (%rdi)
  vmovdqa64 %zmm1, 64(%rdi)
  vmovdqa64 %zmm2, 128(%rdi)
  retq
FASTP_END p521z_squarings

/* Constants of the kernel above, a vector a line. */
FASTP_RODATA p521z_squarings_pool
  .p2align 6, 0x0
Lp521z_squarings_pool:
  /* shifts that double some lanes, and indices of permutations */
  .quad 1, 1, 1, 1, 0, 0, 0, 0
  .quad 14, 15, 0, 1, 10, 11, 0, 1
  .quad 2, 3, 8, 9, 10, 11, 0, 1
  .quad 2, 3, 8, 9, 8, 9, 0, 1
  .quad 10, 11, 0, 1, 12, 13, 2, 3
  .quad 6, 7, 12, 13, 14, 15, 14, 15
  .quad 12, 13, 14, 15, 0, 1, 8, 9
  .quad 0, 0, 1, 1, 0, 0, 1, 1
  .quad 0, 1, 0, 1, 0, 1, 12, 13
  .quad 8, 9, 4, 5, 10, 11, 6, 7
  /* 52 less the widths, and the widths, of vectors 1 and 2 */
  .quad 5, 5, 5, 5, 5, 5, 4, 4
  .quad 4, 4, 4, 4, 4, 4, 0, 0
  .quad 47, 47, 47, 47, 47, 47, 48, 48
  .quad 48, 48, 48, 48, 48, 48, 0, 0
  /* masks of vectors 1, 2 and 0, and the lanes of vector 2 without padding */
  .quad 0x7fffffffffff, 0x7fffffffffff, 0x7fffffffffff, 0x7fffffffffff, 0x7fffffffffff, 0x7fffffffffff, 0xffffffffffff, 0xffffffffffff
  .quad 0xffffffffffff, 0xffffffffffff, 0xffffffffffff, 0xffffffffffff, 0xffffffffffff, 0xffffffffffff, 0, 0
  .quad 0x7fffffffffff, 0x7fffffffffff, 0x7fffffffffff, 0x7fffffffffff, 0x7fffffffffff, 0x7fffffffffff, 0x7fffffffffff, 0x7fffffffffff
  .quad 63
#else
/* rdi = a pair and 256 bytes of room behind it, rsi = n >= 1: n squarings in place. Limbs at most 2^(width + 1) +
 * 2^30 in and 2^width - 1 + 2^12 out, padding 0. Changes all vector registers, k5, rcx, rdx and rsi; uses no stack.
 * Each product of two different limbs is taken once, with one factor doubled: 36 multiply-adds, on windows from
 * permutations and limbs broadcast from the room. The order of the instructions comes from a timed search on Granite
 * Rapids. */
FASTP_TEXT p521z_squarings_gnr
  .p2align 6
FASTP_STATIC p521z_squarings_gnr
  leaq 960(%rdi), %rdx
  leaq Lp521z_squarings_gnr_pool-64(%rip), %rcx
  kmovb 1152(%rcx), %k5
  vmovdqa64 (%rdi), %zmm0
  vmovdqa64 64(%rdi), %zmm1
  vmovdqa64 128(%rdi), %zmm2
  vmovdqa64 640(%rcx), %zmm31
  vmovdqa64 704(%rcx), %zmm30
  vmovdqa64 768(%rcx), %zmm29
  vmovdqa64 832(%rcx), %zmm28
  vmovdqa64 896(%rcx), %zmm27
  vmovdqa64 960(%rcx), %zmm26
  .p2align 6
Lp521z_squarings_gnr_loop:
  vmovdqa64 320(%rcx), %zmm25
  vpermi2q %zmm1, %zmm0, %zmm25
  vpaddq %zmm1, %zmm1, %zmm24
  vmovdqa64 128(%rcx), %zmm23
  vpermi2q %zmm24, %zmm2, %zmm23
  vpaddq %zmm0, %zmm0, %zmm22
  vpsllvq 64(%rcx), %zmm2, %zmm21
  vmovdqa64 %zmm2, -768(%rdx)
  vmovdqa64 %zmm24, -704(%rdx)
  vmovdqa64 256(%rcx), %zmm20
  vpermi2q %zmm22, %zmm1, %zmm20
  vbroadcasti64x2 -736(%rdx), %zmm19
  vpxorq %zmm18, %zmm18, %zmm18
  vpmadd52luq %zmm24, %zmm19, %zmm18
  vmovdqa64 192(%rcx), %zmm17
  vpermi2q %zmm22, %zmm2, %zmm17
  vmovdqa64 %zmm1, -640(%rdx)
  vmovdqa64 %zmm22, -576(%rdx)
  vshufi64x2 $78, %zmm24, %zmm22, %zmm16
  vpsllvq 448(%rcx), %zmm25, %zmm15
  vpxor %xmm0, %xmm0, %xmm14
  vpmadd52huq %zmm17, %zmm23, %zmm14
  vmovdqa64 512(%rcx), %zmm13
  vpermi2q %zmm21, %zmm2, %zmm13
  valignq $2, %zmm22, %zmm24, %zmm12
  vmovdqa64 384(%rcx), %zmm11
  vpermi2q %zmm20, %zmm0, %zmm11
  vbroadcasti64x2 -768(%rdx), %zmm10
  vpxor %xmm0, %xmm0, %xmm9
  vpmadd52huq %zmm10, %zmm16, %zmm9
  vmovdqa64 %zmm31, %zmm8
  vpermi2q %zmm22, %zmm2, %zmm8
  valignq $6, %zmm22, %zmm24, %zmm7
  vshufi64x2 $6, %zmm22, %zmm24, %zmm6
  vpmadd52luq %zmm17, %zmm23, %zmm18
  vpxorq %zmm23, %zmm23, %zmm23
  vpmadd52huq %zmm25, %zmm15, %zmm23
  vpxorq %zmm17, %zmm17, %zmm17
  vpmadd52huq %zmm19, %zmm21, %zmm17
  vshufi64x2 $0, %zmm21, %zmm24, %zmm5
  valignq $2, %zmm24, %zmm21, %zmm4
  vbroadcasti64x2 -752(%rdx), %zmm3
  vpmadd52huq %zmm3, %zmm4, %zmm14
  vpmadd52luq %zmm20, %zmm11, %zmm18
  vpxor %xmm0, %xmm0, %xmm0
  vpmadd52huq %zmm24, %zmm19, %zmm0
  vpxorq %zmm24, %zmm24, %zmm24
  vpmadd52luq %zmm19, %zmm21, %zmm24
  vpmadd52huq %zmm20, %zmm11, %zmm0
  vbroadcasti64x2 -688(%rdx), %zmm21
  vpxorq %zmm20, %zmm20, %zmm20
  vpmadd52huq %zmm21, %zmm16, %zmm20
  vshufi64x2 $152, %zmm22, %zmm1, %zmm11
  vpxor %xmm2, %xmm2, %xmm2
  vpmadd52luq %zmm25, %zmm15, %zmm2
  vpmadd52huq %zmm6, %zmm11, %zmm9
  vpxorq %zmm25, %zmm25, %zmm25
  vpmadd52luq %zmm21, %zmm16, %zmm25
  vpmadd52huq %zmm3, %zmm12, %zmm23
  vbroadcasti64x2 -576(%rdx), %zmm21
  vpmadd52huq %zmm7, %zmm21, %zmm14
  vpmadd52luq %zmm7, %zmm21, %zmm18
  vmovdqa64 576(%rcx), %zmm21
  vpermi2q %zmm22, %zmm1, %zmm21
  vpxor %xmm0, %xmm0, %xmm15
  vpmadd52luq %zmm19, %zmm22, %zmm15
  vbroadcasti64x2 -656(%rdx), %zmm1
  vpmadd52luq %zmm1, %zmm22, %zmm24
  vpmadd52huq %zmm8, %zmm13, %zmm17
  vpmadd52huq %zmm1, %zmm22, %zmm20
  vpmadd52luq %zmm8, %zmm13, %zmm25
  vbroadcasti64x2 -560(%rdx), %zmm13
  vpmadd52huq %zmm13, %zmm16, %zmm0
  vbroadcasti64x2 -592(%rdx), %zmm8
  vpmadd52huq %zmm7, %zmm8, %zmm23
  vpmadd52luq %zmm13, %zmm16, %zmm18
  vpmadd52luq %zmm3, %zmm12, %zmm15
  vpmadd52huq %zmm19, %zmm22, %zmm9
  vpmadd52luq %zmm7, %zmm8, %zmm2
  vpmadd52luq %zmm21, %zmm5, %zmm24
  vpmadd52huq %zmm21, %zmm5, %zmm17
  vbroadcasti64x2 -672(%rdx), %zmm22
  vpmadd52luq %zmm12, %zmm22, %zmm25
  vpmadd52huq %zmm12, %zmm22, %zmm20
  vpaddq %zmm9, %zmm23, %zmm23
  vpaddq %zmm17, %zmm20, %zmm20
  vpmadd52luq %zmm3, %zmm4, %zmm18
  vpaddq %zmm0, %zmm14, %zmm14
  vpsllq $5, %zmm23, %zmm23
  vpsllvq %zmm30, %zmm14, %zmm14
  vpaddq %zmm23, %zmm18, %zmm18
  vmovdqa64 %zmm14, %zmm23
  vpsllvq %zmm29, %zmm20, %zmm23 {%k5}
  vpmadd52luq %zmm6, %zmm11, %zmm15
  vpsrlvq %zmm28, %zmm18, %zmm22
  vpaddq %zmm25, %zmm24, %zmm24
  vpaddq %zmm14, %zmm24, %zmm24
  vpandq 1024(%rcx), %zmm24, %zmm25
  vshufi64x2 $147, %zmm23, %zmm23, %zmm23
  vmovdqa64 %zmm22, %zmm21
  vpsrlvq %zmm27, %zmm24, %zmm21 {%k5}
  vpmadd52luq %zmm10, %zmm16, %zmm2
  vshufi64x2 $147, %zmm21, %zmm21, %zmm21
  vpaddq %zmm15, %zmm2, %zmm2
  vpaddq %zmm23, %zmm2, %zmm2
  vpsrlq $47, %zmm2, %zmm24
  vpaddq %zmm22, %zmm25, %zmm25 {%k5}
  vpandq 1088(%rcx), %zmm2, %zmm2
  vpandq %zmm26, %zmm18, %zmm18
  vpaddq %zmm21, %zmm2, %zmm0
  vpaddq %zmm24, %zmm18, %zmm1
  vmovdqa64 %zmm25, %zmm2
  decq %rsi
  jne Lp521z_squarings_gnr_loop
  vmovdqa64 %zmm0, (%rdi)
  vmovdqa64 %zmm1, 64(%rdi)
  vmovdqa64 %zmm2, 128(%rdi)
  retq
FASTP_END p521z_squarings_gnr

/* Constants of the kernel above, a vector a line. */
FASTP_RODATA p521z_squarings_gnr_pool
  .p2align 6, 0x0
Lp521z_squarings_gnr_pool:
  /* shifts that double some lanes, and indices of permutations */
  .quad 1, 1, 1, 1, 0, 0, 0, 0
  .quad 12, 13, 14, 15, 0, 1, 8, 9
  .quad 0, 1, 0, 1, 0, 1, 12, 13
  .quad 6, 7, 12, 13, 14, 15, 14, 15
  .quad 10, 11, 0, 1, 12, 13, 2, 3
  .quad 8, 9, 4, 5, 10, 11, 6, 7
  .quad 0, 0, 1, 1, 0, 0, 1, 1
  .quad 2, 3, 8, 9, 10, 11, 0, 1
  .quad 14, 15, 0, 1, 10, 11, 0, 1
  .quad 2, 3, 8, 9, 8, 9, 0, 1
  /* 52 less the widths, and the widths, of vectors 1 and 2 */
  .quad 5, 5, 5, 5, 5, 5, 4, 4
  .quad 4, 4, 4, 4, 4, 4, 0, 0
  .quad 47, 47, 47, 47, 47, 47, 48, 48
  .quad 48, 48, 48, 48, 48, 48, 0, 0
  /* masks of vectors 1, 2 and 0, and the lanes of vector 2 without padding */
  .quad 0x7fffffffffff, 0x7fffffffffff, 0x7fffffffffff, 0x7fffffffffff, 0x7fffffffffff, 0x7fffffffffff, 0xffffffffffff, 0xffffffffffff
  .quad 0xffffffffffff, 0xffffffffffff, 0xffffffffffff, 0xffffffffffff, 0xffffffffffff, 0xffffffffffff, 0, 0
  .quad 0x7fffffffffff, 0x7fffffffffff, 0x7fffffffffff, 0x7fffffffffff, 0x7fffffffffff, 0x7fffffffffff, 0x7fffffffffff, 0x7fffffffffff
  .quad 63
#endif

/* (r, a, n) and (r, a, b): r has the room behind it. */
FASTP_TEXT h2g521_sqrn2_ifma
  .p2align 6
FASTP_LOCAL h2g521_sqrn2_ifma
  COPY %zmm0, 64, 192
  movq %rdx, %rsi
  jmp TUNED(p521z_squarings)
FASTP_END h2g521_sqrn2_ifma

FASTP_TEXT h2g521_mul2_ifma
  .p2align 6
FASTP_LOCAL h2g521_mul2_ifma
  vmovdqa64 (%rsi), %zmm0
  vmovdqa64 64(%rsi), %zmm1
  vmovdqa64 128(%rsi), %zmm2
  movq %rdx, %rsi
  leaq 192(%rdi), %rdx
  callq fastp521z_product
  vmovdqa64 %zmm0, (%rdi)
  vmovdqa64 %zmm1, 64(%rdi)
  vmovdqa64 %zmm2, 128(%rdi)
  retq
FASTP_END h2g521_mul2_ifma
#endif
