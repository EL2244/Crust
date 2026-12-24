/* Assembler macros for the ELF object format on AArch64. The assembly files use no others.
 * GNU as and LLVM both read this file; it needs no C preprocessor. */
.ifndef fastp_prelude_seen
.set fastp_prelude_seen, 1

.macro FASTP_TEXT name=fastp
.ifdef fastp_one_section
  .text
.else
  .section .text.\name,"ax",%progbits
.endif
.endm
.macro FASTP_RODATA name=fastp
.ifdef fastp_one_section
.ifdef fastp_tables_in_text
  .text
.else
  .section .rodata
.endif
.else
.ifdef fastp_tables_in_text
  .section .text.\name\().tables,"ax",%progbits
.else
  .section .rodata.\name,"a",%progbits
.endif
.endif
.endm
/* A function of the public interface. */
.macro FASTP_FUNC name
  .globl \name
.ifdef fastp_hide
  .hidden \name
.endif
  .type \name,%function
  .globl \name\().here
  .hidden \name\().here
  .type \name\().here,%function
\name:
\name\().here:
  .cfi_startproc
  hint #34
.endm
/* A call of such a function, under a name that no other object replaces. */
.macro FASTP_CALL name
  bl \name\().here
.endm
/* A function that other files of the library, and C code linked with it, may call. */
.macro FASTP_LOCAL name
  .globl \name
  .hidden \name
  .type \name,%function
\name:
  .cfi_startproc
  hint #34
.endm
/* A function that only this file calls. A linker may reach it through x16, hence the landing pad;
 * the nops after it take most of its cost on Neoverse V1. */
.macro FASTP_STATIC name
  .type \name,%function
\name:
  .cfi_startproc
  hint #34
  .rept 7
  nop
  .endr
.endm
/* A function that the files of one unit call. */
.macro FASTP_LIFTED name
  .type \name,%function
\name:
  .cfi_startproc
  hint #34
.endm
.macro FASTP_END name
  .cfi_endproc
  .size \name,.-\name
.endm
/* Constants that other files of the library may read. */
.macro FASTP_DATA name
  .globl \name
  .hidden \name
  .type \name,%object
\name:
.endm
/* The address of a symbol. */
.macro FASTP_ADR reg, name
  adrp \reg, \name
  add \reg, \reg, :lo12:\name
.endm

/* The stack need not be executable. */
.pushsection .note.GNU-stack,"",%progbits
.popsection
.endif
