/* The macros that the parser of files takes as markers, for ELF. */
#include "fastp_elf.inc"
.ifndef fastp_note_seen
.set fastp_note_seen, 1
.pushsection .note.gnu.property,"a",@note
.p2align 3
.long 4, 16, 5
.asciz "GNU"
.long 0xc0000002, 4, 3, 0
.popsection
.endif
