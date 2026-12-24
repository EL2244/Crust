/* The field routines of the backend a64, for ELF and Mach-O.  Contracts that are not given here are those of routines.h;
 * the entry named h2g serves runs.c.  Every function begins with a landing pad (hint #34 is bti c). */
#ifdef __APPLE__
.macro FASTP_TEXT name
  .section __TEXT,__text,regular,pure_instructions
.endm
/* C sees the name with an underscore; this file calls it without. */
.macro FASTP_LOCAL name
  .globl _\name
  .private_extern _\name
  .globl \name
  .private_extern \name
_\name:
  .alt_entry \name
\name:
  .cfi_startproc
  hint #34
.endm
.macro FASTP_END name
  .cfi_endproc
.endm
/* The section does not begin with a further entry. */
FASTP_TEXT first
l_fastp_text:
#else
.macro FASTP_TEXT name
  .section .text.\name,"ax",%progbits
.endm
.macro FASTP_LOCAL name
  .globl \name
  .hidden \name
  .type \name,%function
\name:
  .cfi_startproc
  hint #34
.endm
.macro FASTP_END name
  .cfi_endproc
  .size \name,.-\name
.endm
/* The stack need not be executable, and the code is fit for branch target identification. */
.pushsection .note.GNU-stack,"",%progbits
.popsection
.pushsection .note.gnu.property,"a",%note
.p2align 3
.long 4, 16, 5
.asciz "GNU"
.long 0xc0000000, 4, 1, 0
.popsection
#endif

/* ---- P-384, six words ---- */

/* Six rows of MUL and UMULH give twelve words, which are folded twice by 2^384 = 2^128 + 2^96 - 2^32 + 1, with 2^384
 * - p added once on the way; the last carry tells whether p has to be added back. */
FASTP_TEXT fastp384_fe_mul_a64
  .p2align 6
FASTP_LOCAL fastp384_fe_mul_a64
  stp x19, x20, [sp, #-80]!
  .cfi_def_cfa 31, 80
  .cfi_offset 19, -80
  .cfi_offset 20, -72
  stp x21, x22, [sp, #16]
  .cfi_offset 21, -64
  .cfi_offset 22, -56
  stp x23, x24, [sp, #32]
  .cfi_offset 23, -48
  .cfi_offset 24, -40
  stp x25, x26, [sp, #48]
  .cfi_offset 25, -32
  .cfi_offset 26, -24
  str x27, [sp, #64]
  .cfi_offset 27, -16
  ldp x9, x10, [x2]
  ldp x11, x12, [x1]
  mul x13, x9, x11
  umulh x14, x9, x11
  ldp x15, x8, [x1, #16]
  mul x16, x9, x15
  umulh x17, x9, x15
  ldp x7, x6, [x1, #32]
  mul x5, x9, x7
  umulh x4, x9, x7
  mul x3, x9, x12
  umulh x19, x9, x12
  mul x20, x9, x8
  umulh x21, x9, x8
  mul x22, x9, x6
  umulh x9, x9, x6
  adds x14, x14, x3
  adcs x16, x16, x19
  adcs x17, x17, x20
  adcs x5, x5, x21
  adcs x4, x4, x22
  adc x9, x9, xzr
  mul x3, x10, x12
  umulh x19, x10, x12
  mul x20, x10, x8
  umulh x21, x10, x8
  mul x22, x10, x6
  umulh x23, x10, x6
  adds x16, x16, x3
  adcs x17, x17, x19
  adcs x5, x5, x20
  adcs x4, x4, x21
  adcs x9, x9, x22
  adc x3, x23, xzr
  mul x19, x10, x11
  umulh x20, x10, x11
  mul x21, x10, x15
  umulh x22, x10, x15
  mul x23, x10, x7
  umulh x10, x10, x7
  adds x14, x14, x19
  adcs x16, x16, x20
  adcs x17, x17, x21
  adcs x5, x5, x22
  adcs x4, x4, x23
  adcs x9, x9, x10
  adc x10, x3, xzr
  ldp x3, x19, [x2, #16]
  mul x20, x3, x12
  umulh x21, x3, x12
  mul x22, x3, x8
  umulh x23, x3, x8
  mul x24, x3, x6
  umulh x25, x3, x6
  adds x17, x17, x20
  adcs x5, x5, x21
  adcs x4, x4, x22
  adcs x9, x9, x23
  adcs x10, x10, x24
  adc x20, x25, xzr
  mul x21, x3, x11
  umulh x22, x3, x11
  mul x23, x3, x15
  umulh x24, x3, x15
  mul x25, x3, x7
  umulh x3, x3, x7
  adds x16, x16, x21
  adcs x17, x17, x22
  adcs x5, x5, x23
  adcs x4, x4, x24
  adcs x9, x9, x25
  adcs x10, x10, x3
  adc x3, x20, xzr
  mul x20, x19, x12
  umulh x21, x19, x12
  mul x22, x19, x8
  umulh x23, x19, x8
  mul x24, x19, x6
  umulh x25, x19, x6
  adds x5, x5, x20
  adcs x4, x4, x21
  adcs x9, x9, x22
  adcs x10, x10, x23
  adcs x3, x3, x24
  adc x20, x25, xzr
  mul x21, x19, x11
  umulh x22, x19, x11
  mul x23, x19, x15
  umulh x24, x19, x15
  mul x25, x19, x7
  umulh x19, x19, x7
  adds x17, x17, x21
  adcs x5, x5, x22
  adcs x4, x4, x23
  adcs x9, x9, x24
  adcs x10, x10, x25
  adcs x3, x3, x19
  adc x19, x20, xzr
  ldp x20, x21, [x2, #32]
  mul x22, x20, x12
  umulh x23, x20, x12
  mul x24, x20, x8
  umulh x25, x20, x8
  mul x26, x20, x6
  umulh x27, x20, x6
  adds x4, x4, x22
  adcs x9, x9, x23
  adcs x10, x10, x24
  adcs x3, x3, x25
  adcs x19, x19, x26
  adc x22, x27, xzr
  mul x23, x20, x11
  umulh x24, x20, x11
  mul x25, x20, x15
  umulh x26, x20, x15
  mul x27, x20, x7
  umulh x20, x20, x7
  adds x5, x5, x23
  adcs x4, x4, x24
  adcs x9, x9, x25
  adcs x10, x10, x26
  adcs x3, x3, x27
  adcs x19, x19, x20
  adc x20, x22, xzr
  mul x22, x21, x12
  umulh x12, x21, x12
  mul x23, x21, x8
  umulh x8, x21, x8
  mul x24, x21, x6
  umulh x6, x21, x6
  adds x9, x9, x22
  adcs x10, x10, x12
  adcs x12, x3, x23
  adcs x8, x19, x8
  adcs x3, x20, x24
  adc x6, x6, xzr
  mul x19, x21, x11
  umulh x11, x21, x11
  mul x20, x21, x15
  umulh x15, x21, x15
  mul x22, x21, x7
  umulh x7, x21, x7
  adds x4, x4, x19
  adcs x9, x9, x11
  adcs x10, x10, x20
  adcs x11, x12, x15
  adcs x12, x8, x22
  adcs x15, x3, x7
  adc x8, x6, xzr
  adds x17, x17, x12
  adcs x7, x5, x15
  adcs x6, x4, x8
  adcs x9, x9, x15
  adcs x10, x10, x8
  adc x5, xzr, xzr
  lsl x4, x12, #32
  extr x3, x15, x12, #32
  extr x15, x8, x15, #32
  lsr x8, x8, #32
  subs x17, x17, x4
  sbcs x4, x4, x3
  sbcs x3, x3, x15
  sbcs x15, x15, x8
  sbc x8, x8, xzr
  adds x12, x3, x12
  movz x3, #0x1
  adcs x15, x15, x3
  adc x8, x8, xzr
  adds x7, x7, x4
  adcs x12, x6, x12
  adcs x9, x9, x15
  adcs x10, x10, x8
  adcs x11, x11, x5
  cset x15, cs
  adds x13, x13, x9
  adcs x14, x14, x10
  adcs x8, x16, x11
  adcs x16, x17, x10
  adcs x17, x7, x11
  adc x7, x15, xzr
  lsl x6, x9, #32
  extr x5, x10, x9, #32
  extr x10, x11, x10, #32
  extr x11, x15, x11, #32
  subs x13, x13, x6
  sbcs x6, x6, x5
  sbcs x5, x5, x10
  sbcs x10, x10, x11
  sbc x11, x11, xzr
  adds x9, x5, x9
  adcs x10, x10, x15
  adc x11, x11, xzr
  adds x14, x14, x6
  adcs x9, x8, x9
  adcs x10, x16, x10
  adcs x11, x17, x11
  adcs x12, x12, x7
  csetm x15, cs
  mvn x8, x15
  csetm w16, cc
  lsl x17, x8, #32
  add x8, x8, x8
  adds x13, x13, x16
  adcs x14, x14, x17
  adcs x9, x9, x8
  sbcs x10, x10, x15
  sbcs x11, x11, x15
  sbc x12, x12, x15
  stp x13, x14, [x0]
  stp x9, x10, [x0, #16]
  stp x11, x12, [x0, #32]
  ldr x27, [sp, #64]
  ldp x25, x26, [sp, #48]
  ldp x23, x24, [sp, #32]
  ldp x21, x22, [sp, #16]
  ldp x19, x20, [sp], #80
  .cfi_def_cfa 31, 0
  .cfi_restore 19
  .cfi_restore 20
  .cfi_restore 21
  .cfi_restore 22
  .cfi_restore 23
  .cfi_restore 24
  .cfi_restore 25
  .cfi_restore 26
  .cfi_restore 27
  ret
FASTP_END fastp384_fe_mul_a64

/* 15 cross products, doubled, and 6 squares; the same folds. */
FASTP_TEXT fastp384_fe_sqr_a64
  .p2align 6
FASTP_LOCAL fastp384_fe_sqr_a64
  stp x19, x20, [sp, #-64]!
  .cfi_def_cfa 31, 64
  .cfi_offset 19, -64
  .cfi_offset 20, -56
  stp x21, x22, [sp, #16]
  .cfi_offset 21, -48
  .cfi_offset 22, -40
  stp x23, x24, [sp, #32]
  .cfi_offset 23, -32
  .cfi_offset 24, -24
  stp x25, x26, [sp, #48]
  .cfi_offset 25, -16
  .cfi_offset 26, -8
  ldp x9, x10, [x1]
  mul x11, x9, x10
  umulh x12, x9, x10
  ldp x14, x13, [x1, #16]
  mul x15, x9, x13
  umulh x8, x9, x13
  ldp x17, x16, [x1, #32]
  mul x7, x9, x16
  umulh x6, x9, x16
  mul x5, x9, x14
  umulh x4, x9, x14
  mul x3, x9, x17
  umulh x2, x9, x17
  adds x12, x12, x5
  adcs x15, x15, x4
  adcs x8, x8, x3
  adcs x7, x7, x2
  adc x6, x6, xzr
  mul x5, x10, x16
  umulh x4, x10, x16
  mul x3, x10, x14
  umulh x2, x10, x14
  mul x19, x10, x17
  umulh x20, x10, x17
  adds x15, x15, x3
  adcs x8, x8, x2
  adcs x7, x7, x19
  adcs x6, x6, x20
  adc x4, x4, xzr
  mul x3, x10, x13
  umulh x2, x10, x13
  adds x8, x8, x3
  adcs x7, x7, x2
  adcs x6, x6, x5
  adc x5, x4, xzr
  mul x4, x14, x16
  umulh x3, x14, x16
  mul x2, x14, x13
  umulh x19, x14, x13
  adds x7, x7, x2
  adcs x6, x6, x19
  adcs x5, x5, x4
  adc x4, x3, xzr
  mul x3, x14, x17
  umulh x2, x14, x17
  adds x6, x6, x3
  adcs x5, x5, x2
  adc x4, x4, xzr
  mul x3, x13, x16
  umulh x2, x13, x16
  mul x19, x13, x17
  umulh x20, x13, x17
  adds x5, x5, x19
  adcs x4, x4, x20
  adc x2, x2, xzr
  adds x4, x4, x3
  adc x3, x2, xzr
  mul x2, x17, x16
  umulh x19, x17, x16
  adds x3, x3, x2
  adc x2, x19, xzr
  adds x19, xzr, xzr
  adcs x11, x11, x11
  adcs x12, x12, x12
  adcs x15, x15, x15
  adcs x8, x8, x8
  adcs x7, x7, x7
  adcs x6, x6, x6
  adcs x5, x5, x5
  adcs x4, x4, x4
  adcs x3, x3, x3
  adcs x2, x2, x2
  cset x20, cs
  mul x21, x9, x9
  umulh x9, x9, x9
  mul x22, x10, x10
  umulh x10, x10, x10
  mul x23, x14, x14
  umulh x14, x14, x14
  mul x24, x13, x13
  umulh x13, x13, x13
  mul x25, x17, x17
  umulh x17, x17, x17
  mul x26, x16, x16
  umulh x16, x16, x16
  adds x1, x19, x21
  adcs x9, x11, x9
  adcs x11, x12, x22
  adcs x10, x15, x10
  adcs x12, x8, x23
  adcs x14, x7, x14
  adcs x15, x6, x24
  adcs x13, x5, x13
  adcs x8, x4, x25
  adcs x17, x3, x17
  adcs x7, x2, x26
  adc x16, x20, x16
  adds x10, x10, x17
  adcs x12, x12, x7
  adcs x14, x14, x16
  adcs x15, x15, x7
  adcs x13, x13, x16
  adc x6, xzr, xzr
  lsl x5, x17, #32
  extr x4, x7, x17, #32
  extr x7, x16, x7, #32
  lsr x16, x16, #32
  subs x10, x10, x5
  sbcs x5, x5, x4
  sbcs x4, x4, x7
  sbcs x7, x7, x16
  sbc x16, x16, xzr
  adds x17, x4, x17
  movz x4, #0x1
  adcs x7, x7, x4
  adc x16, x16, xzr
  adds x12, x12, x5
  adcs x14, x14, x17
  adcs x15, x15, x7
  adcs x13, x13, x16
  adcs x8, x8, x6
  cset x16, cs
  adds x17, x1, x15
  adcs x9, x9, x13
  adcs x11, x11, x8
  adcs x10, x10, x13
  adcs x12, x12, x8
  adc x7, x16, xzr
  lsl x6, x15, #32
  extr x5, x13, x15, #32
  extr x13, x8, x13, #32
  extr x8, x16, x8, #32
  subs x17, x17, x6
  sbcs x6, x6, x5
  sbcs x5, x5, x13
  sbcs x13, x13, x8
  sbc x8, x8, xzr
  adds x15, x5, x15
  adcs x13, x13, x16
  adc x8, x8, xzr
  adds x9, x9, x6
  adcs x11, x11, x15
  adcs x10, x10, x13
  adcs x12, x12, x8
  adcs x13, x14, x7
  csetm x14, cs
  mvn x15, x14
  csetm w8, cc
  lsl x16, x15, #32
  add x15, x15, x15
  adds x8, x17, x8
  adcs x9, x9, x16
  adcs x11, x11, x15
  sbcs x10, x10, x14
  sbcs x12, x12, x14
  sbc x13, x13, x14
  stp x8, x9, [x0]
  stp x11, x10, [x0, #16]
  stp x12, x13, [x0, #32]
  ldp x25, x26, [sp, #48]
  ldp x23, x24, [sp, #32]
  ldp x21, x22, [sp, #16]
  ldp x19, x20, [sp], #64
  .cfi_def_cfa 31, 0
  .cfi_restore 19
  .cfi_restore 20
  .cfi_restore 21
  .cfi_restore 22
  .cfi_restore 23
  .cfi_restore 24
  .cfi_restore 25
  .cfi_restore 26
  ret
FASTP_END fastp384_fe_sqr_a64

/* (x9, …, x14) = (x3, …, x8) + 2^384 - p, with the carry in the flag; 2^384 - p has three words. */
.macro PLUS_GAP
  mov x9, #0xffffffff00000001
  mov x10, #0xffffffff
  mov x11, #1
  adds x9, x9, x3
  adcs x10, x10, x4
  adcs x11, x11, x5
  adcs x12, xzr, x6
  adcs x13, xzr, x7
  adcs x14, xzr, x8
.endm
/* To x0: x9 to x14 if the carry flag is set, else x3 to x8. */
.macro PICK
  csel x3, x9, x3, cs
  csel x4, x10, x4, cs
  stp x3, x4, [x0]
  csel x5, x11, x5, cs
  csel x6, x12, x6, cs
  stp x5, x6, [x0, #16]
  csel x7, x13, x7, cs
  csel x8, x14, x8, cs
  stp x7, x8, [x0, #32]
.endm

/* a + b, and that plus 2^384 - p. One of the two additions carries if and only if a + b >= p, and then the second
 * leaves a + b - p in six words. */
FASTP_TEXT fastp384_fe_add_a64
  .p2align 6
FASTP_LOCAL fastp384_fe_add_a64
  ldp x3, x4, [x1]
  ldp x5, x6, [x1, #16]
  ldp x7, x8, [x1, #32]
  ldp x9, x10, [x2]
  ldp x11, x12, [x2, #16]
  ldp x13, x14, [x2, #32]
  adds x3, x3, x9
  adcs x4, x4, x10
  adcs x5, x5, x11
  adcs x6, x6, x12
  adcs x7, x7, x13
  adcs x8, x8, x14
  adc x2, xzr, xzr
  PLUS_GAP
  sbcs xzr, x2, xzr /* carries unless x2 and the flag are both 0 */
  PICK
  ret
FASTP_END fastp384_fe_add_a64

/* a - b, plus the words of p under the mask of the borrow. */
FASTP_TEXT fastp384_fe_sub_a64
  .p2align 6
FASTP_LOCAL fastp384_fe_sub_a64
  ldp x9, x10, [x1]
  ldp x11, x12, [x2]
  subs x9, x9, x11
  sbcs x10, x10, x12
  ldp x11, x12, [x1, #16]
  ldp x13, x14, [x2, #16]
  sbcs x11, x11, x13
  sbcs x12, x12, x14
  ldp x13, x14, [x1, #32]
  ldp x15, x8, [x2, #32]
  sbcs x13, x13, x15
  sbcs x14, x14, x8
  csetm x15, cc
  csetm w8, cc
  and x16, x15, #0xffffffff00000000
  and x17, x15, #0xfffffffffffffffe
  adds x9, x9, x8
  adcs x10, x10, x16
  adcs x11, x11, x17
  adcs x12, x12, x15
  adcs x13, x13, x15
  adc x14, x14, x15
  stp x9, x10, [x0]
  stp x11, x12, [x0, #16]
  stp x13, x14, [x0, #32]
  ret
FASTP_END fastp384_fe_sub_a64

/* a + 2^384 - p carries if and only if a >= p, and then leaves a - p; six words are below 2 p. */
FASTP_TEXT fastp384_fe_tighten_a64
  .p2align 6
FASTP_LOCAL fastp384_fe_tighten_a64
  ldp x3, x4, [x1]
  ldp x5, x6, [x1, #16]
  ldp x7, x8, [x1, #32]
  PLUS_GAP
  PICK
  ret
FASTP_END fastp384_fe_tighten_a64

/* A copy. */
FASTP_TEXT fastp384_fe_from_words_a64
  .p2align 6
FASTP_LOCAL fastp384_fe_from_words_a64
  ldp q16, q17, [x1]
  ldr q18, [x1, #32]
  stp q16, q17, [x0]
  str q18, [x0, #32]
  ret
FASTP_END fastp384_fe_from_words_a64

/* The reduced words, joined by OR. */
FASTP_TEXT fastp384_fe_is_zero_a64
  .p2align 6
FASTP_LOCAL fastp384_fe_is_zero_a64
  sub sp, sp, #64
  .cfi_def_cfa 31, 64
  str x30, [sp, #48]
  .cfi_offset 30, -16
  mov x5, x0
  mov x1, x5
  mov x0, sp
  bl fastp384_fe_tighten_a64
  ldp x9, x10, [sp]
  orr x9, x9, x10
  ldp x10, x11, [sp, #16]
  orr x9, x9, x10
  orr x9, x9, x11
  ldp x10, x11, [sp, #32]
  orr x9, x9, x10
  orr x9, x9, x11
  cmp x9, xzr
  csetm x0, eq
  ldr x30, [sp, #48]
  add sp, sp, #64
  .cfi_def_cfa 31, 0
  .cfi_restore 30
  ret
FASTP_END fastp384_fe_is_zero_a64

/* Six loads, byte-swapped. */
FASTP_TEXT fastp384_words_from_bytes_a64
  .p2align 6
FASTP_LOCAL fastp384_words_from_bytes_a64
  ldp x10, x9, [x1, #32]
  rev x9, x9
  rev x10, x10
  ldp x12, x11, [x1, #16]
  rev x11, x11
  rev x12, x12
  ldp x14, x13, [x1]
  rev x13, x13
  rev x14, x14
  stp x9, x10, [x0]
  stp x11, x12, [x0, #16]
  stp x13, x14, [x0, #32]
  ret
FASTP_END fastp384_words_from_bytes_a64

/* Six masked words, byte-swapped. */
FASTP_TEXT fastp384_words_to_bytes_a64
  .p2align 6
FASTP_LOCAL fastp384_words_to_bytes_a64
  ldp x9, x10, [x1]
  and x9, x9, x2
  and x10, x10, x2
  ldp x11, x12, [x1, #16]
  and x11, x11, x2
  and x12, x12, x2
  ldp x13, x14, [x1, #32]
  and x13, x13, x2
  and x14, x14, x2
  rev x9, x9
  str x9, [x0, #40]
  rev x9, x10
  str x9, [x0, #32]
  rev x9, x11
  str x9, [x0, #24]
  rev x9, x12
  str x9, [x0, #16]
  rev x9, x13
  str x9, [x0, #8]
  rev x9, x14
  str x9, [x0]
  ret
FASTP_END fastp384_words_to_bytes_a64

/* ---- P-521, nine limbs of 58 bits ---- */

/* x0 = x1 x2; the factors loose, the result tight and apart from them.
 * As 2^(58 9) = 2 mod p, the columns are a Toeplitz matrix of the limbs of one factor times the vector of the other.
 * Cut into 3 by 3 blocks, it takes six block products in place of nine, 54 products of words: three of blocks by
 * differences of pieces (signed, SMULH) and three of sums of blocks by pieces (UMULH). One chain of carries follows.
 * The order of the instructions comes from a timed search. */
FASTP_TEXT fastp521_a64_mul
  .p2align 6
FASTP_LOCAL fastp521_a64_mul
  sub sp, sp, #224
  .cfi_def_cfa 31, 224
  stp x19, x20, [sp, #128]
  .cfi_offset 19, -96
  .cfi_offset 20, -88
  ldr x12, [x1, #64]
  ldp x15, x10, [x1, #32]
  ldp x20, x5, [x1, #16]
  ldp x7, x3, [x1]
  str x30, [sp, #208]
  .cfi_offset 30, -16
  ldp x9, x6, [x1, #48]
  stp x23, x24, [sp, #160]
  .cfi_offset 23, -64
  .cfi_offset 24, -56
  stp x21, x22, [sp, #144]
  .cfi_offset 21, -80
  .cfi_offset 22, -72
  stp x25, x26, [sp, #176]
  .cfi_offset 25, -48
  .cfi_offset 26, -40
  stp x27, x28, [sp, #192]
  .cfi_offset 27, -32
  .cfi_offset 28, -24
  add x14, x20, x10
  add x19, x3, x15
  add x8, x6, x6
  add x4, x19, x6
  add x27, x4, x6
  add x28, x27, x15
  add x13, x28, x3
  add x23, x7, x5
  add x11, x15, x15
  str x4, [sp, #8]
  add x25, x14, x12
  add x15, x9, x9
  str x27, [sp, #16]
  ldp x19, x6, [x2, #40]
  ldp x14, x26, [x2, #24]
  str x25, [sp]
  add x16, x25, x12
  add x17, x12, x12
  ldp x25, x27, [x2]
  str x16, [sp, #120]
  add x3, x23, x9
  ldr x23, [x2, #16]
  add x12, x10, x10
  sub x22, x14, x6
  str x13, [sp, #32]
  add x13, x3, x9
  add x21, x16, x10
  str x17, [sp, #64]
  str x15, [sp, #40]
  sub x10, x25, x14
  add x24, x21, x20
  str x12, [sp, #72]
  str x28, [sp, #24]
  ldp x28, x4, [x2, #56]
  str x10, [sp, #56]
  sub x14, x23, x19
  sub x20, x27, x26
  sub x30, x19, x4
  sub x19, x6, x25
  sub x25, x26, x28
  sub x26, x28, x27
  mul x9, x15, x22
  sub x27, x4, x23
  smulh x4, x15, x22
  mul x28, x7, x19
  smulh x15, x7, x19
  mul x7, x5, x10
  str x19, [sp, #48]
  smulh x19, x5, x10
  str x3, [sp, #80]
  mul x23, x12, x25
  adds x9, x9, x23
  add x23, x13, x5
  smulh x5, x12, x25
  mul x12, x17, x26
  adc x10, x4, x5
  nop
  smulh x4, x17, x26
  adds x5, x28, x12
  adc x15, x15, x4
  ldp x28, x4, [x1, #8]
  mul x17, x4, x20
  smulh x12, x4, x20
  adds x17, x7, x17
  adc x7, x19, x12
  mul x12, x11, x30
  smulh x19, x11, x30
  adds x9, x9, x12
  adc x10, x10, x19
  mul x19, x8, x27
  adds x4, x5, x19
  smulh x11, x8, x27
  adc x15, x15, x11
  mul x11, x28, x14
  adds x17, x17, x11
  smulh x19, x28, x14
  adc x5, x7, x19
  subs x7, x9, x4
  sbc x19, x10, x15
  subs x9, x17, x9
  sbc x10, x5, x10
  subs x11, x4, x17
  mul x17, x23, x6
  sbc x12, x15, x5
  str x22, [sp, #112]
  umulh x4, x23, x6
  adds x15, x7, x17
  ldp x7, x5, [x2, #24]
  adc x17, x19, x4
  mul x4, x13, x7
  nop
  ldp x6, x19, [x2]
  adds x9, x9, x4
  umulh x4, x13, x7
  adc x10, x10, x4
  mul x7, x3, x6
  adds x11, x11, x7
  umulh x7, x3, x6
  mul x6, x21, x5
  adc x12, x12, x7
  adds x9, x9, x6
  umulh x3, x21, x5
  ldp x7, x4, [x2, #56]
  mul x5, x24, x7
  adc x10, x10, x3
  adds x6, x15, x5
  umulh x5, x24, x7
  adc x7, x17, x5
  umulh x15, x16, x19
  mul x17, x16, x19
  adds x11, x11, x17
  str x8, [sp, #104]
  ldp x3, x5, [sp, #24]
  mul x16, x5, x4
  adc x12, x12, x15
  adds x15, x6, x16
  umulh x19, x5, x4
  adc x17, x7, x19
  ldr x7, [x2, #16]
  ldr x16, [x2, #40]
  umulh x19, x3, x16
  mul x4, x3, x16
  ldr x6, [sp, #16]
  adds x9, x9, x4
  adc x10, x10, x19
  umulh x3, x6, x7
  mul x5, x6, x7
  ldp x19, x7, [sp, #48]
  smulh x4, x28, x19
  adds x11, x11, x5
  smulh x6, x8, x22
  and x5, x9, #0x3ffffffffffffff
  and x16, x15, #0x3ffffffffffffff
  str x5, [sp, #32]
  adc x12, x12, x3
  str x16, [sp, #96]
  and x16, x11, #0x3ffffffffffffff
  str x16, [sp, #88]
  extr x15, x17, x15, #58
  mul x16, x8, x22
  mul x8, x28, x19
  ldp x19, x28, [x1, #24]
  mul x22, x28, x7
  smulh x3, x28, x7
  extr x9, x10, x9, #58
  ldr x28, [sp, #40]
  mul x5, x28, x25
  adds x7, x16, x5
  smulh x5, x28, x25
  lsr x10, x10, #58
  adc x16, x6, x5
  nop
  ldr x5, [x1]
  mul x28, x5, x26
  smulh x6, x5, x26
  adds x8, x8, x28
  adc x5, x4, x6
  smulh x6, x19, x20
  mul x28, x19, x20
  adds x4, x22, x28
  adc x3, x3, x6
  ldp x28, x22, [sp, #64]
  mul x6, x22, x30
  adds x7, x7, x6
  smulh x6, x28, x27
  smulh x19, x22, x30
  adc x16, x16, x19
  mul x22, x28, x27
  adds x8, x8, x22
  adc x5, x5, x6
  ldr x19, [x1, #16]
  mul x6, x19, x14
  adds x4, x4, x6
  smulh x22, x19, x14
  adc x6, x3, x22
  subs x3, x7, x8
  sbc x22, x16, x5
  subs x7, x4, x7
  sbc x16, x6, x16
  subs x8, x8, x4
  sbc x4, x5, x6
  adds x9, x7, x9
  lsr x6, x17, #58
  adc x5, x16, x10
  nop
  extr x16, x12, x11, #58
  nop
  adds x10, x3, x15
  adc x3, x22, x6
  adds x11, x8, x16
  lsr x15, x12, #58
  ldp x22, x16, [sp, #16]
  adc x12, x4, x15
  ldp x7, x6, [x2, #48]
  mul x17, x16, x7
  adds x15, x10, x17
  umulh x10, x16, x7
  adc x17, x3, x10
  nop
  ldp x3, x4, [x2, #24]
  mul x16, x22, x3
  umulh x8, x22, x3
  adds x9, x9, x16
  nop
  ldp x22, x16, [x2]
  adc x10, x5, x8
  ldr x3, [sp, #8]
  nop
  umulh x5, x3, x22
  mul x8, x3, x22
  nop
  adds x11, x11, x8
  adc x12, x12, x5
  mul x8, x23, x6
  adds x15, x15, x8
  ldr x22, [sp, #80]
  umulh x3, x23, x6
  mul x6, x22, x16
  mul x8, x13, x4
  adc x5, x17, x3
  umulh x17, x13, x4
  adds x3, x9, x8
  umulh x9, x22, x16
  ldr x4, [x2, #64]
  adc x10, x10, x17
  mul x8, x24, x4
  adds x22, x11, x6
  adc x12, x12, x9
  adds x6, x15, x8
  ldr x8, [x2, #40]
  umulh x11, x24, x4
  umulh x24, x21, x8
  adc x16, x5, x11
  mul x5, x21, x8
  adds x8, x3, x5
  ldp x11, x17, [sp, #112]
  adc x10, x10, x24
  extr x9, x10, x8, #58
  mul x4, x28, x11
  ldr x5, [x2, #16]
  smulh x24, x28, x11
  mul x28, x17, x5
  adds x11, x22, x28
  umulh x3, x17, x5
  and x22, x8, #0x3ffffffffffffff
  adc x12, x12, x3
  extr x15, x16, x6, #58
  lsr x8, x16, #58
  and x16, x6, #0x3ffffffffffffff
  and x5, x11, #0x3ffffffffffffff
  ldp x28, x6, [sp, #48]
  mul x3, x19, x28
  smulh x19, x19, x28
  ldr x28, [sp, #104]
  str x22, [sp, #48]
  str x16, [sp, #56]
  str x5, [sp, #64]
  ldp x22, x16, [x1, #32]
  mul x5, x16, x6
  smulh x6, x16, x6
  mul x16, x28, x25
  adds x16, x4, x16
  smulh x25, x28, x25
  adc x4, x24, x25
  ldp x25, x24, [x1]
  extr x11, x12, x11, #58
  nop
  mul x28, x24, x26
  adds x3, x3, x28
  smulh x28, x24, x26
  adc x19, x19, x28
  mul x28, x22, x20
  smulh x20, x22, x20
  ldr x24, [sp, #40]
  mul x22, x24, x30
  adds x26, x5, x28
  lsr x12, x12, #58
  adc x6, x6, x20
  ldr x20, [x1, #24]
  adds x5, x16, x22
  smulh x28, x24, x30
  adc x24, x4, x28
  nop
  lsr x30, x10, #58
  mul x1, x20, x14
  mul x16, x25, x27
  adds x10, x26, x1
  smulh x22, x20, x14
  smulh x4, x25, x27
  adc x26, x6, x22
  subs x22, x10, x5
  sbc x25, x26, x24
  adds x20, x3, x16
  adc x28, x19, x4
  subs x14, x5, x20
  sbc x1, x24, x28
  adds x4, x14, x15
  adc x14, x1, x8
  nop
  umulh x5, x21, x7
  subs x16, x20, x10
  sbc x8, x28, x26
  mul x20, x21, x7
  adds x28, x4, x20
  adc x19, x14, x5
  adds x24, x16, x11
  adc x21, x8, x12
  ldp x3, x27, [x2]
  adds x10, x22, x9
  ldp x11, x6, [sp, #16]
  adc x9, x25, x30
  ldp x25, x7, [x2, #24]
  ldp x14, x30, [sp]
  mul x26, x30, x27
  mul x22, x14, x3
  mul x15, x11, x7
  mul x16, x17, x25
  umulh x12, x17, x25
  ldp x5, x4, [x2, #56]
  adds x20, x10, x16
  adc x10, x9, x12
  adds x17, x24, x22
  umulh x24, x14, x3
  umulh x8, x23, x4
  adc x22, x21, x24
  mul x3, x6, x5
  umulh x9, x11, x7
  mul x11, x23, x4
  adds x7, x28, x3
  ldr x14, [x2, #40]
  umulh x24, x6, x5
  umulh x16, x30, x27
  adc x30, x19, x24
  adds x27, x20, x15
  adc x21, x10, x9
  umulh x20, x13, x14
  adds x15, x17, x26
  adc x12, x22, x16
  ldr x10, [sp, #32]
  mul x26, x13, x14
  adds x22, x7, x11
  adc x7, x30, x8
  ldr x19, [x2, #16]
  ldp x6, x8, [sp, #80]
  adds x17, x27, x26
  mul x13, x6, x19
  adc x24, x21, x20
  adds x30, x15, x13
  nop
  umulh x21, x6, x19
  adc x14, x12, x21
  extr x25, x14, x30, #57
  extr x28, x7, x22, #58
  lsr x15, x14, #57
  nop
  and x13, x22, #0x3ffffffffffffff
  ldr x6, [sp, #96]
  and x16, x17, #0x3ffffffffffffff
  adds x12, x25, x6
  adc x21, x15, xzr
  extr x26, x21, x12, #58
  ldp x6, x15, [sp, #48]
  adds x19, x28, x10
  ldp x27, x28, [sp, #192]
  add x11, x15, x26
  and x15, x19, #0x3ffffffffffffff
  ldp x21, x22, [sp, #144]
  extr x14, x24, x17, #58
  lsr x25, x24, #58
  lsr x10, x7, #58
  adc x23, x10, xzr
  extr x24, x23, x19, #58
  ldr x10, [sp, #64]
  and x7, x12, #0x3ffffffffffffff
  adds x19, x14, x8
  adc x9, x25, xzr
  and x17, x30, #0x1ffffffffffffff
  add x12, x6, x24
  ldp x25, x26, [sp, #176]
  and x14, x19, #0x3ffffffffffffff
  ldp x23, x24, [sp, #160]
  str x17, [x0, #64]
  stp x7, x11, [x0]
  nop
  stp x12, x16, [x0, #32]
  nop
  ldr x30, [sp, #208]
  extr x20, x9, x19, #58
  add x9, x10, x20
  stp x13, x15, [x0, #16]
  stp x14, x9, [x0, #48]
  ldp x19, x20, [sp, #128]
  add sp, sp, #224
  .cfi_def_cfa 31, 0
  .cfi_restore 19
  .cfi_restore 20
  .cfi_restore 21
  .cfi_restore 22
  .cfi_restore 23
  .cfi_restore 24
  .cfi_restore 25
  .cfi_restore 26
  .cfi_restore 27
  .cfi_restore 28
  .cfi_restore 30
  ret
FASTP_END fastp521_a64_mul

/* x0 = x1^2, likewise: 45 products in nine columns, doubled where they wrap. The order of the instructions comes
 * from a timed search. */
FASTP_TEXT fastp521_a64_sqr
  .p2align 6
FASTP_LOCAL fastp521_a64_sqr
  stp x19, x20, [sp, #-80]!
  .cfi_def_cfa 31, 80
  .cfi_offset 19, -80
  .cfi_offset 20, -72
  stp x21, x22, [sp, #16]
  .cfi_offset 21, -64
  .cfi_offset 22, -56
  ldp x5, x4, [x1, #56]
  stp x25, x26, [sp, #48]
  .cfi_offset 25, -32
  .cfi_offset 26, -24
  stp x27, x28, [sp, #64]
  .cfi_offset 27, -16
  .cfi_offset 28, -8
  add x2, x4, x4
  ldr x19, [x1]
  ldp x9, x10, [x1, #8]
  add x11, x9, x9
  umulh x26, x19, x19
  mul x7, x19, x19
  umulh x22, x11, x2
  add x12, x10, x10
  mul x21, x11, x2
  adds x20, x7, x21
  ldp x16, x17, [x1, #40]
  ldp x13, x14, [x1, #24]
  add x15, x13, x13
  adc x21, x26, x22
  add x7, x16, x16
  mul x8, x9, x7
  mul x22, x9, x12
  add x6, x17, x17
  umulh x26, x9, x12
  mul x25, x19, x15
  adds x28, x25, x22
  umulh x22, x19, x15
  mul x25, x19, x6
  stp x23, x24, [sp, #32]
  .cfi_offset 23, -48
  .cfi_offset 24, -40
  adc x23, x22, x26
  adds x3, x25, x8
  umulh x27, x9, x7
  umulh x24, x19, x6
  add x8, x14, x14
  mul x25, x10, x8
  adc x26, x24, x27
  adds x24, x3, x25
  mul x3, x8, x2
  umulh x27, x10, x8
  umulh x22, x8, x2
  adc x25, x26, x27
  adds x27, x28, x3
  add x3, x5, x5
  adc x28, x23, x22
  mul x26, x12, x3
  adds x20, x20, x26
  mul x26, x7, x3
  umulh x22, x12, x3
  adc x21, x21, x22
  adds x22, x27, x26
  umulh x27, x7, x3
  adc x23, x28, x27
  nop
  umulh x26, x15, x6
  mul x28, x15, x6
  adds x27, x20, x28
  adc x28, x21, x26
  mul x21, x13, x13
  adds x24, x24, x21
  umulh x26, x13, x13
  adc x25, x25, x26
  umulh x26, x8, x7
  mul x21, x8, x7
  adds x20, x27, x21
  adc x21, x28, x26
  mul x26, x6, x17
  adds x27, x22, x26
  nop
  umulh x22, x6, x17
  adc x17, x23, x22
  umulh x26, x3, x2
  mul x22, x3, x2
  mul x28, x19, x11
  adds x23, x24, x22
  extr x22, x21, x20, #58
  adc x24, x25, x26
  and x25, x20, #0x3ffffffffffffff
  umulh x26, x19, x11
  adds x20, x22, x28
  lsr x28, x21, #58
  adc x11, x28, x26
  mul x28, x19, x8
  extr x22, x17, x27, #58
  and x26, x27, #0x3ffffffffffffff
  and x27, x23, #0x3ffffffffffffff
  adds x21, x22, x28
  umulh x22, x19, x8
  lsr x28, x17, #58
  adc x17, x28, x22
  extr x23, x24, x23, #58
  nop
  mul x28, x19, x3
  lsr x24, x24, #58
  adds x22, x23, x28
  umulh x28, x19, x3
  adc x23, x24, x28
  mul x24, x9, x6
  adds x22, x22, x24
  umulh x24, x9, x6
  adc x23, x23, x24
  mul x24, x12, x2
  mul x28, x9, x15
  adds x20, x20, x24
  umulh x24, x12, x2
  adc x11, x11, x24
  adds x21, x21, x28
  umulh x28, x15, x3
  nop
  umulh x24, x9, x15
  adc x17, x17, x24
  mul x24, x15, x3
  adds x20, x20, x24
  adc x11, x11, x28
  mul x24, x10, x7
  adds x22, x22, x24
  mul x28, x10, x10
  umulh x24, x10, x7
  adc x23, x23, x24
  umulh x24, x10, x10
  adds x21, x21, x28
  umulh x28, x8, x6
  adc x17, x17, x24
  mul x24, x8, x6
  adds x20, x20, x24
  adc x11, x11, x28
  umulh x28, x13, x8
  mul x24, x13, x8
  adds x22, x22, x24
  adc x23, x23, x28
  mul x24, x7, x2
  adds x28, x21, x24
  umulh x24, x7, x2
  adc x21, x17, x24
  mul x24, x7, x16
  adds x20, x20, x24
  umulh x24, x7, x16
  mul x16, x6, x3
  adc x11, x11, x24
  adds x24, x28, x16
  umulh x16, x2, x4
  mul x28, x2, x4
  umulh x4, x6, x3
  nop
  adc x17, x21, x4
  adds x21, x22, x28
  adc x4, x23, x16
  extr x16, x17, x24, #58
  and x23, x24, #0x3ffffffffffffff
  mul x28, x19, x12
  lsr x24, x17, #58
  extr x17, x11, x20, #58
  and x22, x20, #0x3ffffffffffffff
  adds x20, x17, x28
  umulh x28, x19, x12
  lsr x12, x11, #58
  adc x11, x12, x28
  umulh x28, x19, x7
  mul x17, x19, x7
  nop
  adds x12, x16, x17
  mul x17, x19, x2
  adc x16, x24, x28
  umulh x19, x19, x2
  nop
  extr x28, x4, x21, #58
  and x24, x21, #0x3ffffffffffffff
  adds x17, x28, x17
  lsr x28, x4, #58
  mul x21, x9, x9
  adc x4, x28, x19
  umulh x28, x9, x9
  adds x19, x20, x21
  mul x20, x9, x8
  adc x21, x11, x28
  umulh x11, x9, x8
  adds x12, x12, x20
  mul x20, x9, x3
  adc x28, x16, x11
  umulh x11, x9, x3
  adds x17, x17, x20
  umulh x20, x15, x2
  mul x16, x15, x2
  adc x9, x4, x11
  adds x4, x19, x16
  mul x19, x10, x15
  adc x11, x21, x20
  adds x12, x12, x19
  nop
  mul x16, x10, x6
  umulh x21, x10, x15
  adc x15, x28, x21
  adds x16, x17, x16
  mul x28, x8, x3
  mul x17, x6, x2
  umulh x21, x10, x6
  adc x9, x9, x21
  adds x10, x4, x28
  mul x21, x14, x14
  umulh x14, x14, x14
  nop
  umulh x28, x8, x3
  umulh x8, x6, x2
  adc x11, x11, x28
  adds x12, x12, x17
  adc x28, x15, x8
  mul x15, x13, x7
  umulh x17, x13, x7
  adds x8, x16, x15
  adc x16, x9, x17
  nop
  mul x9, x7, x6
  adds x17, x10, x9
  nop
  nop
  umulh x10, x7, x6
  mul x9, x3, x5
  adc x15, x11, x10
  adds x11, x12, x9
  umulh x13, x3, x5
  adc x9, x28, x13
  adds x13, x8, x21
  adc x28, x16, x14
  lsr x10, x15, #58
  and x14, x17, #0x3ffffffffffffff
  extr x12, x15, x17, #58
  adds x21, x12, x26
  adc x12, x10, xzr
  lsr x8, x28, #57
  extr x17, x28, x13, #57
  extr x26, x12, x21, #58
  add x10, x23, x26
  lsr x28, x9, #58
  adds x15, x17, x25
  adc x25, x8, xzr
  extr x8, x25, x15, #58
  extr x25, x9, x11, #58
  and x17, x15, #0x3ffffffffffffff
  adds x26, x25, x27
  adc x12, x28, xzr
  ldp x27, x28, [sp, #64]
  add x9, x22, x8
  and x16, x13, #0x1ffffffffffffff
  extr x25, x12, x26, #58
  and x15, x21, #0x3ffffffffffffff
  and x8, x11, #0x3ffffffffffffff
  ldp x21, x22, [sp, #16]
  stp x10, x8, [x0, #32]
  and x13, x26, #0x3ffffffffffffff
  add x11, x24, x25
  nop
  ldp x23, x24, [sp, #32]
  str x16, [x0, #64]
  stp x14, x15, [x0, #16]
  stp x17, x9, [x0]
  stp x13, x11, [x0, #48]
  ldp x25, x26, [sp, #48]
  ldp x19, x20, [sp], #80
  .cfi_def_cfa 31, 0
  .cfi_restore 19
  .cfi_restore 20
  .cfi_restore 21
  .cfi_restore 22
  .cfi_restore 23
  .cfi_restore 24
  .cfi_restore 25
  .cfi_restore 26
  .cfi_restore 27
  .cfi_restore 28
  ret
FASTP_END fastp521_a64_sqr

/* The product. */
FASTP_TEXT fastp521_fe_mul_a64
  .p2align 6
FASTP_LOCAL fastp521_fe_mul_a64
  str x30, [sp, #-16]!
  .cfi_def_cfa 31, 16
  .cfi_offset 30, -16
  bl fastp521_a64_mul
  ldr x30, [sp], #16
  .cfi_def_cfa 31, 0
  .cfi_restore 30
  ret
FASTP_END fastp521_fe_mul_a64

/* The square. */
FASTP_TEXT fastp521_fe_sqr_a64
  .p2align 6
FASTP_LOCAL fastp521_fe_sqr_a64
  str x30, [sp, #-16]!
  .cfi_def_cfa 31, 16
  .cfi_offset 30, -16
  bl fastp521_a64_sqr
  ldr x30, [sp], #16
  .cfi_def_cfa 31, 0
  .cfi_restore 30
  ret
FASTP_END fastp521_fe_sqr_a64

/* Limb by limb, without carries. */
FASTP_TEXT fastp521_fe_add_a64
  .p2align 6
FASTP_LOCAL fastp521_fe_add_a64
  ldp x9, x10, [x1]
  ldp x11, x12, [x2]
  add x9, x9, x11
  str x9, [x0]
  add x9, x10, x12
  str x9, [x0, #8]
  ldp x9, x10, [x1, #16]
  ldp x11, x12, [x2, #16]
  add x9, x9, x11
  str x9, [x0, #16]
  add x9, x10, x12
  str x9, [x0, #24]
  ldp x9, x10, [x1, #32]
  ldp x11, x12, [x2, #32]
  add x9, x9, x11
  str x9, [x0, #32]
  add x9, x10, x12
  str x9, [x0, #40]
  ldp x9, x10, [x1, #48]
  ldp x11, x12, [x2, #48]
  add x9, x9, x11
  str x9, [x0, #48]
  add x9, x10, x12
  str x9, [x0, #56]
  ldr x9, [x1, #64]
  ldr x10, [x2, #64]
  add x9, x9, x10
  str x9, [x0, #64]
  ret
FASTP_END fastp521_fe_add_a64

/* a + 2 p - b limb by limb; each limb of 2 p is above that of a tight b. */
FASTP_TEXT fastp521_fe_sub_a64
  .p2align 6
FASTP_LOCAL fastp521_fe_sub_a64
  ldp x9, x10, [x1]
  orr x11, xzr, #0x7fffffffffffffe
  add x9, x9, x11
  ldp x12, x13, [x2]
  sub x9, x9, x12
  str x9, [x0]
  add x9, x10, x11
  sub x9, x9, x13
  str x9, [x0, #8]
  ldp x9, x10, [x1, #16]
  add x9, x9, x11
  ldp x12, x13, [x2, #16]
  sub x9, x9, x12
  str x9, [x0, #16]
  add x9, x10, x11
  sub x9, x9, x13
  str x9, [x0, #24]
  ldp x9, x10, [x1, #32]
  add x9, x9, x11
  ldp x12, x13, [x2, #32]
  sub x9, x9, x12
  str x9, [x0, #32]
  add x9, x10, x11
  sub x9, x9, x13
  str x9, [x0, #40]
  ldp x9, x10, [x1, #48]
  add x9, x9, x11
  ldp x12, x13, [x2, #48]
  sub x9, x9, x12
  str x9, [x0, #48]
  add x9, x10, x11
  sub x9, x9, x13
  str x9, [x0, #56]
  ldr x9, [x1, #64]
  orr x10, xzr, #0x3fffffffffffffe
  add x9, x9, x10
  ldr x10, [x2, #64]
  sub x9, x9, x10
  str x9, [x0, #64]
  ret
FASTP_END fastp521_fe_sub_a64

/* Each limb passes its excess to the next, and limb 8 to limb 0, all at once. */
FASTP_TEXT fastp521_fe_tighten_a64
  .p2align 6
FASTP_LOCAL fastp521_fe_tighten_a64
  ldp x9, x10, [x1]
  and x11, x9, #0x3ffffffffffffff
  ldp x13, x12, [x1, #56]
  lsr x14, x12, #57
  add x11, x11, x14
  and x14, x10, #0x3ffffffffffffff
  lsr x9, x9, #58
  add x9, x14, x9
  ldp x14, x15, [x1, #16]
  and x8, x14, #0x3ffffffffffffff
  lsr x10, x10, #58
  add x10, x8, x10
  and x8, x15, #0x3ffffffffffffff
  lsr x14, x14, #58
  add x14, x8, x14
  ldp x8, x16, [x1, #32]
  and x17, x8, #0x3ffffffffffffff
  lsr x15, x15, #58
  add x15, x17, x15
  and x17, x16, #0x3ffffffffffffff
  lsr x8, x8, #58
  add x8, x17, x8
  ldr x17, [x1, #48]
  and x7, x17, #0x3ffffffffffffff
  lsr x16, x16, #58
  add x16, x7, x16
  and x7, x13, #0x3ffffffffffffff
  lsr x17, x17, #58
  add x17, x7, x17
  and x12, x12, #0x1ffffffffffffff
  lsr x13, x13, #58
  add x12, x12, x13
  stp x11, x9, [x0]
  stp x10, x14, [x0, #16]
  stp x15, x8, [x0, #32]
  stp x16, x17, [x0, #48]
  str x12, [x0, #64]
  ret
FASTP_END fastp521_fe_tighten_a64

/* One chain of carries, then the limbs packed into words v; v + 1 has bit 521 set exactly if v >= p, and is then v -
 * p without that bit. */
FASTP_TEXT fastp521_fe_to_words_a64
  .p2align 6
FASTP_LOCAL fastp521_fe_to_words_a64
  stp x19, x20, [sp, #-16]!
  .cfi_def_cfa 31, 16
  .cfi_offset 19, -16
  .cfi_offset 20, -8
  ldp x10, x9, [x1, #56]
  lsr x11, x9, #57
  ldp x12, x13, [x1]
  add x11, x12, x11
  and x9, x9, #0x1ffffffffffffff
  and x12, x11, #0x3ffffffffffffff
  lsr x11, x11, #58
  add x11, x13, x11
  and x13, x11, #0x3ffffffffffffff
  lsr x11, x11, #58
  ldp x14, x15, [x1, #16]
  add x11, x14, x11
  and x14, x11, #0x3ffffffffffffff
  lsr x11, x11, #58
  add x11, x15, x11
  and x15, x11, #0x3ffffffffffffff
  lsr x11, x11, #58
  ldp x8, x16, [x1, #32]
  add x11, x8, x11
  and x8, x11, #0x3ffffffffffffff
  lsr x11, x11, #58
  add x11, x16, x11
  and x16, x11, #0x3ffffffffffffff
  lsr x11, x11, #58
  ldr x17, [x1, #48]
  add x11, x17, x11
  and x17, x11, #0x3ffffffffffffff
  lsr x11, x11, #58
  add x10, x10, x11
  and x11, x10, #0x3ffffffffffffff
  lsr x10, x10, #58
  add x9, x9, x10
/* the limbs no longer overlap, and their value v is below 2 p */
  orr x10, x12, x13, lsl #58
  lsr x12, x13, #6
  orr x12, x12, x14, lsl #52
  lsr x13, x14, #12
  orr x13, x13, x15, lsl #46
  lsr x14, x15, #18
  orr x14, x14, x8, lsl #40
  lsr x15, x8, #24
  orr x15, x15, x16, lsl #34
  lsr x8, x16, #30
  orr x8, x8, x17, lsl #28
  lsr x16, x17, #36
  orr x16, x16, x11, lsl #22
  lsr x11, x11, #42
  orr x11, x11, x9, lsl #16
  lsr x9, x9, #48
  adds x17, x10, #1
  adcs x7, x12, xzr
  adcs x6, x13, xzr
  adcs x5, x14, xzr
  adcs x4, x15, xzr
  adcs x3, x8, xzr
  adcs x2, x16, xzr
  adcs x1, x11, xzr
  adc x19, x9, xzr
  sbfx x20, x19, #9, #1
  and x19, x19, #511
  cmp x20, xzr
  csel x10, x17, x10, ne
  csel x12, x7, x12, ne
  csel x13, x6, x13, ne
  csel x14, x5, x14, ne
  csel x15, x4, x15, ne
  csel x8, x3, x8, ne
  csel x16, x2, x16, ne
  csel x11, x1, x11, ne
  csel x9, x19, x9, ne
  stp x10, x12, [x0]
  stp x13, x14, [x0, #16]
  stp x15, x8, [x0, #32]
  stp x16, x11, [x0, #48]
  str x9, [x0, #64]
  ldp x19, x20, [sp], #16
  .cfi_def_cfa 31, 0
  .cfi_restore 19
  .cfi_restore 20
  ret
FASTP_END fastp521_fe_to_words_a64

/* Limb i is bits 58 i to 58 i + 57. */
FASTP_TEXT fastp521_fe_from_words_a64
  .p2align 6
FASTP_LOCAL fastp521_fe_from_words_a64
  ldp x9, x10, [x1]
  and x11, x9, #0x3ffffffffffffff
  extr x9, x10, x9, #58
  and x9, x9, #0x3ffffffffffffff
  ldp x12, x13, [x1, #16]
  extr x10, x12, x10, #52
  and x10, x10, #0x3ffffffffffffff
  extr x12, x13, x12, #46
  and x12, x12, #0x3ffffffffffffff
  ldp x14, x15, [x1, #32]
  extr x13, x14, x13, #40
  and x13, x13, #0x3ffffffffffffff
  extr x14, x15, x14, #34
  and x14, x14, #0x3ffffffffffffff
  ldp x8, x16, [x1, #48]
  extr x15, x8, x15, #28
  and x15, x15, #0x3ffffffffffffff
  extr x8, x16, x8, #22
  and x8, x8, #0x3ffffffffffffff
  ldr x17, [x1, #64]
  extr x16, x17, x16, #16
  and x16, x16, #0x1ffffffffffffff
  stp x11, x9, [x0]
  stp x10, x12, [x0, #16]
  stp x13, x14, [x0, #32]
  stp x15, x8, [x0, #48]
  str x16, [x0, #64]
  ret
FASTP_END fastp521_fe_from_words_a64

/* The reduced words, joined by OR. */
FASTP_TEXT fastp521_fe_is_zero_a64
  .p2align 6
FASTP_LOCAL fastp521_fe_is_zero_a64
  sub sp, sp, #96
  .cfi_def_cfa 31, 96
  stp x19, x30, [sp, #80]
  .cfi_offset 19, -16
  .cfi_offset 30, -8
  mov x19, x0
  mov x1, x19
  mov x0, sp
  bl fastp521_fe_to_words_a64
  ldp x9, x10, [sp]
  orr x9, x9, x10
  ldp x10, x11, [sp, #16]
  orr x9, x9, x10
  orr x9, x9, x11
  ldp x10, x11, [sp, #32]
  orr x9, x9, x10
  orr x9, x9, x11
  ldp x10, x11, [sp, #48]
  orr x9, x9, x10
  orr x9, x9, x11
  ldr x10, [sp, #64]
  orr x9, x9, x10
  cmp x9, xzr
  csetm x0, eq
  ldp x19, x30, [sp, #80]
  add sp, sp, #96
  .cfi_def_cfa 31, 0
  .cfi_restore 19
  .cfi_restore 30
  ret
FASTP_END fastp521_fe_is_zero_a64

/* Eight loads, byte-swapped, and the two leading bytes. */
FASTP_TEXT fastp521_words_from_bytes_a64
  .p2align 6
FASTP_LOCAL fastp521_words_from_bytes_a64
  ldur x10, [x1, #50]
  ldur x9, [x1, #58]
  rev x9, x9
  rev x10, x10
  ldur x12, [x1, #34]
  ldur x11, [x1, #42]
  rev x11, x11
  rev x12, x12
  ldur x14, [x1, #18]
  ldur x13, [x1, #26]
  rev x13, x13
  rev x14, x14
  ldur x8, [x1, #2]
  ldur x15, [x1, #10]
  rev x15, x15
  rev x8, x8
  ldrb w16, [x1]
  ldrb w17, [x1, #1]
  orr x16, x17, x16, lsl #8
  stp x9, x10, [x0]
  stp x11, x12, [x0, #16]
  stp x13, x14, [x0, #32]
  stp x15, x8, [x0, #48]
  str x16, [x0, #64]
  ret
FASTP_END fastp521_words_from_bytes_a64

/* The reverse, of the masked words. */
FASTP_TEXT fastp521_words_to_bytes_a64
  .p2align 6
FASTP_LOCAL fastp521_words_to_bytes_a64
  ldp x9, x10, [x1]
  and x9, x9, x2
  and x10, x10, x2
  ldp x11, x12, [x1, #16]
  and x11, x11, x2
  and x12, x12, x2
  ldp x13, x14, [x1, #32]
  and x13, x13, x2
  and x14, x14, x2
  ldp x15, x8, [x1, #48]
  and x15, x15, x2
  and x8, x8, x2
  ldr x16, [x1, #64]
  and x16, x16, x2
  rev x9, x9
  stur x9, [x0, #58]
  rev x9, x10
  stur x9, [x0, #50]
  rev x9, x11
  stur x9, [x0, #42]
  rev x9, x12
  stur x9, [x0, #34]
  rev x9, x13
  stur x9, [x0, #26]
  rev x9, x14
  stur x9, [x0, #18]
  rev x9, x15
  stur x9, [x0, #10]
  rev x9, x8
  stur x9, [x0, #2]
  ubfx x9, x16, #8, #8
  strb w9, [x0]
  and x9, x16, #255
  strb w9, [x0, #1]
  ret
FASTP_END fastp521_words_to_bytes_a64

/* (r, a, n): r = a^(2^n), n >= 1; a and r tight.
 * The limbs stay in registers, times 8: the high word of a column is then its carry, and the low word, shifted down
 * by 6, its limb. Limbs below 2^58 + 2^16 give columns below 17 2^116 and sums below 2^63, which one pass carries.
 * The order of the instructions comes from a timed search. */
FASTP_TEXT h2g521_sqrn_a64
  .p2align 6
FASTP_LOCAL h2g521_sqrn_a64
  sub sp, sp, #128
  .cfi_def_cfa_offset 128
  stp x0, x2, [sp, #8]
  stp x19, x20, [sp, #32]
  stp x21, x22, [sp, #48]
  stp x23, x24, [sp, #64]
  stp x25, x26, [sp, #80]
  stp x27, x28, [sp, #96]
  str x30, [sp, #112]
  .irp r, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28
  .cfi_offset \r, 8 * \r - 248
  .endr
  .cfi_offset 30, -16
  ldp x9, x10, [x1]
  ldp x11, x12, [x1, #16]
  ldp x13, x14, [x1, #32]
  ldp x15, x8, [x1, #48]
  ldr x16, [x1, #64]
  .irp r, x8, x9, x10, x11, x12, x13, x14, x15, x16
  lsl \r, \r, #3
  .endr
  b Lp521_a64_loop
  .p2align 6
Lp521_a64_loop:
  nop
  add x17, x14, x14
  add x7, x15, x15
  add x5, x16, x16
  add x6, x8, x8
  mul x28, x7, x15
  add x20, x13, x13
  umulh x27, x7, x5
  mul x21, x7, x6
  umulh x25, x6, x8
  mul x3, x17, x6
  umulh x22, x17, x5
  mul x1, x6, x8
  umulh x26, x17, x6
  adds x24, x28, x3
  mul x23, x17, x5
  umulh x8, x7, x15
  mul x28, x7, x5
  adc x15, x8, x26
  umulh x19, x7, x6
  adds x26, x21, x23
  mul x0, x20, x5
  adc x4, x19, x22
  add x21, x12, x12
  umulh x23, x20, x5
  add x22, x11, x11
  adds x3, x1, x28
  adc x28, x25, x27
  adds x30, x24, x0
  adc x27, x15, x23
  mul x19, x11, x21
  umulh x8, x11, x21
  nop
  mul x25, x11, x11
  umulh x23, x11, x11
  adds x0, x3, x19
  adc x3, x28, x8
  adds x24, x26, x25
  mul x8, x10, x20
  adc x19, x4, x23
  umulh x25, x5, x16
  mul x2, x10, x22
  umulh x26, x10, x20
  mul x4, x10, x21
  umulh x15, x10, x21
  mul x1, x9, x17
  adds x23, x0, x8
  adc x0, x3, x26
  umulh x28, x10, x22
  mul x8, x5, x16
  adds x16, x30, x2
  adc x3, x27, x28
  adds x2, x24, x4
  adc x28, x19, x15
  umulh x27, x9, x17
  adds x30, x23, x1
  adc x19, x0, x27
  mul x0, x9, x20
  umulh x4, x9, x20
  mul x24, x9, x21
  adds x15, x2, x0
  adc x0, x28, x4
  umulh x23, x12, x12
  mul x1, x6, x5
  add x2, x0, x30, lsr #6
  mul x30, x13, x13
  umulh x26, x9, x21
  adds x4, x16, x24
  adc x27, x3, x26
  add x3, x27, x15, lsr #6
  umulh x0, x6, x5
  mul x24, x12, x12
  nop
  adds x26, x1, x24
  adc x28, x0, x23
  umulh x15, x12, x20
  mul x1, x12, x20
  adds x23, x8, x1
  adc x27, x25, x15
  umulh x15, x12, x17
  mul x8, x12, x17
  umulh x1, x13, x13
  mul x24, x11, x7
  umulh x0, x11, x20
  mul x12, x11, x20
  adds x13, x26, x12
  adc x16, x28, x0
  adds x25, x30, x8
  adc x26, x1, x15
  umulh x1, x10, x17
  adds x30, x25, x24
  mul x0, x10, x6
  umulh x24, x10, x6
  mul x15, x10, x17
  umulh x28, x11, x7
  adc x8, x26, x28
  adds x12, x30, x0
  adc x25, x8, x24
  adds x8, x13, x15
  mul x24, x11, x17
  adc x26, x16, x1
  adds x28, x23, x24
  umulh x15, x11, x17
  mul x30, x10, x7
  adc x11, x27, x15
  umulh x1, x10, x7
  adds x27, x28, x30
  mul x13, x9, x5
  umulh x23, x9, x7
  adc x0, x11, x1
  mul x15, x9, x7
  adds x30, x8, x15
  add x1, x19, x30, lsr #6
  umulh x19, x17, x14
  mul x16, x20, x7
  umulh x11, x9, x6
  adc x28, x26, x23
  mul x26, x9, x6
  umulh x8, x9, x5
  adds x24, x27, x26
  adc x23, x0, x11
  adds x27, x12, x13
  nop
  adc x26, x25, x8
  add x12, x23, x27, lsr #6
  umulh x11, x21, x7
  mul x0, x17, x14
  adds x25, x0, x16
  umulh x27, x20, x7
  mul x30, x21, x7
  adc x15, x19, x27
  add x0, x28, x24, lsr #6
  mul x19, x20, x17
  umulh x23, x17, x7
  mul x28, x17, x7
  umulh x13, x21, x6
  mul x24, x21, x6
  umulh x27, x20, x17
  umulh x16, x10, x10
  adds x17, x19, x30
  adc x8, x27, x11
  umulh x19, x21, x5
  str x12, [sp]
  mul x12, x20, x6
  umulh x27, x20, x6
  adds x20, x28, x12
  adc x7, x23, x27
  adds x14, x25, x24
  mul x11, x22, x6
  nop
  umulh x27, x22, x6
  mul x25, x22, x5
  nop
  adc x6, x15, x13
  adds x24, x17, x11
  adc x17, x8, x27
  adds x23, x14, x25
  umulh x12, x22, x5
  adc x15, x6, x12
  mul x13, x21, x5
  nop
  mul x12, x10, x10
  add x21, x10, x10
  adds x6, x20, x13
  mul x8, x9, x21
  adc x10, x7, x19
  umulh x19, x9, x21
  adds x20, x23, x8
  adc x14, x15, x19
  mul x8, x21, x5
  mul x11, x9, x9
  umulh x25, x21, x5
  adds x5, x24, x8
  adc x8, x17, x25
  adds x7, x6, x12
  adc x12, x10, x16
  adds x16, x5, x11
  umulh x24, x9, x9
  adc x15, x8, x24
  lsr x17, x1, #58
  mul x5, x9, x22
  umulh x22, x9, x22
  add x21, x26, x26
  ubfiz x11, x0, #3, #58
  add x6, x21, x16, lsr #6
  add x8, x11, x17, lsl #3
  adds x19, x7, x5
  ldr x9, [sp]
  add x10, x14, x19, lsr #6
  ubfiz x17, x9, #3, #57
  ubfiz x5, x1, #3, #58
  lsr x16, x2, #58
  add x19, x15, x20, lsr #6
  adc x13, x12, x22
  add x7, x13, x4, lsr #6
  add x15, x5, x16, lsl #3
  lsr x16, x3, #58
  ubfiz x12, x2, #3, #58
  add x14, x12, x16, lsl #3
  lsr x2, x0, #58
  lsr x5, x6, #58
  add x16, x17, x2, lsl #3
  ubfiz x12, x10, #3, #58
  ubfiz x4, x6, #3, #58
  lsr x17, x7, #58
  ubfiz x11, x19, #3, #58
  ubfiz x6, x7, #3, #58
  lsr x13, x10, #58
  add x10, x11, x5, lsl #3
  lsr x5, x19, #58
  ubfiz x7, x3, #3, #58
  lsr x11, x9, #57
  add x9, x4, x11, lsl #3
  nop
  add x11, x12, x5, lsl #3
  add x12, x6, x13, lsl #3
  add x13, x7, x17, lsl #3
  ldr x17, [sp, #16]
  sub x17, x17, #1
  str x17, [sp, #16]
  cbnz x17, Lp521_a64_loop
  lsr x24, x9, #3
  lsr x25, x12, #3
  ldr x17, [sp, #8]
  lsr x30, x10, #3
  lsr x7, x13, #3
  str x7, [x17, #32]
  str x24, [x17]
  lsr x26, x8, #3
  lsr x22, x11, #3
  str x25, [x17, #24]
  ldp x23, x24, [sp, #64]
  lsr x19, x15, #3
  lsr x20, x14, #3
  str x19, [x17, #48]
  nop
  ldp x27, x28, [sp, #96]
  str x26, [x17, #56]
  str x22, [x17, #16]
  ldp x21, x22, [sp, #48]
  str x30, [x17, #8]
  ldr x30, [sp, #112]
  str x20, [x17, #40]
  ldp x19, x20, [sp, #32]
  lsr x7, x16, #3
  str x7, [x17, #64]
  ldp x25, x26, [sp, #80]
  add sp, sp, #128
  .cfi_def_cfa 31, 0
  .cfi_restore 19
  .cfi_restore 20
  .cfi_restore 21
  .cfi_restore 22
  .cfi_restore 23
  .cfi_restore 24
  .cfi_restore 25
  .cfi_restore 26
  .cfi_restore 27
  .cfi_restore 28
  .cfi_restore 30
  ret
FASTP_END h2g521_sqrn_a64
