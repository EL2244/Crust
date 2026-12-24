import Isa.Sem
import Isa.Text
/-! # Texts that the parser has to refuse, because a preprocessor, an assembler or a linker reads them otherwise -/
namespace Isa.X86
open Core

def wrap (body : String) : String := "#include \"fastp_asm.h\"\nFASTP_TEXT t_x\nFASTP_FUNC f_x\n" ++ body ++ "\n  retq\nFASTP_END f_x\n"

def accepted (text : String) : Bool := (parseFiles [(true, text)]).toBool

#guard accepted (wrap "  xorl %eax, %eax # public\n/* a # comment\n   of two lines */\n#@ cut a\n  jmp Lb_x\nLa_x:\n  .p2align 4, 0x90\nLb_x:\n  jne La_x\n  {evex} vpaddq %xmm1, %xmm2, %xmm3\n  .cfi_offset %rbx, -16")

#guard !["/* */#define xorl addl", "/*\n*/ #define retq ud2", "/* */ # /*", "#define f g", "# 7 \"x\"", "#if 0", "#@ /*",
  "  nop # \\", "  nop // x", "  nop; nop", "  nop\r  nop", "  .type f,@gnu_indirect_function", "  .text 1",
  "  .section .init", "  .ident \"#\"", "  movl $1+1<<2, %eax", "  movl $010, %eax", "  movl $0x1ffffffffffffffff-1, %eax", "linux:", "1:",
  "  nop = 5", "  jmp *%rax", "  callq f_x", "  leaq f_x(%rip), %rax", "  .byte 0x90", "  .p2align 13", "  .att_syntax noprefix",
  "  /* a */ nop", "fastp_hide:", "fastp_tables_in_text: nop", "  {evex} addq %rax, %rbx", "  {vex} vpmadd52luq %xmm0, %xmm1, %xmm2{%k1}",
  "  {vex3} vpmadd52luq %xmm0, %xmm1, %xmm2", "  nop # __INT8_C((\n  nop\n  nop # ))", "  nop # _Pragma(", "/*",
  -- trigraphs, names that a preprocessor defines, two prefixes, a label before padding, a character beyond ASCII
  "  nop # a ??/\n  movl $1, %eax", "/* ??/ */", "  jmp linux", "unix:", "sun:", "WIN64:", "TARGET_OS_MAC:", "Lx:", "  leaq Ly_x(%rip), %rax\nLy_x:\n  .p2align 4, 0x90\n  nop",
  "  {evex} {load} adcxq %rax, %rbx", "  {disp32} {evex} vpaddq %xmm1, %xmm2, %xmm3", "  nop # \u00e9", "  .cfi_escape unix", "  .skip linux, 0x90",
  -- a mask or {z} off the destination, a lone {z}, large padding, operands where none belong, a broadcast on vgf2p8affineqb
  "  vpaddq %zmm0{z}, %zmm1, %zmm2{%k1}", "  vpaddq %zmm0, %zmm1, %zmm2{z}", "  vpaddq %zmm0{%k1}, %zmm1, %zmm2", "  .skip 5000, 0x90", "  .skip -0xffffffffffffffff, 0x90", "  {vex3} vpdpwssd %ymm9, %ymm1, %ymm9",
  "  vzeroupper %ymm0", "  cltq %rax", "  vgf2p8affineqb $0, 8(%rsi){1to4}, %ymm2, %ymm2"].any fun b => accepted (wrap b)
-- a statement before the first section, and code that falls into a function
#guard !accepted "#include \"fastp_asm.h\"\nFASTP_FUNC f_x\n  retq\nFASTP_END f_x\n"
#guard accepted "#include \"fastp_asm.h\"\nFASTP_TEXT t_x\nFASTP_FUNC f_x\n  retq\nFASTP_END f_x\nFASTP_FUNC g_x\n  retq\nFASTP_END g_x\n"
#guard (parseFiles [(true, "#include \"fastp_asm.h\"\nFASTP_TEXT t_x\nFASTP_FUNC f_x\n  nop\nFASTP_END f_x\nFASTP_FUNC g_x\n  retq\nFASTP_END g_x\n")]).toOption.map (·.prog.code.map (·.mn)) ==
  some [.s .nop, .s .nop, .s .ud, .s .nop, .s .ret]

#guard !accepted "#include \"fastp_asm.h\"\nFASTP_RODATA d_x\n  .byte 1\n  .p2align 3, 0x90\n  .quad 1\n"
#guard !accepted "#@ /*\nFASTP_TEXT t_x\n"
#guard !(parseFiles [(true, wrap ""), (true, wrap "")]).toBool

-- a plain label begins with L, a name that a macro defines does not
#guard !["p_x:", "  jmp q_x\nq_x:\n  nop"].any fun b => accepted (wrap b)
#guard !accepted "#include \"fastp_asm.h\"\nFASTP_TEXT t_x\nFASTP_FUNC Lf_x\n  retq\nFASTP_END Lf_x\n"
-- AVX-IFMA: {vex} before vpmadd52 on xmm and ymm registers below 16, without a mask
#guard accepted (wrap "  {vex} vpmadd52luq %ymm1, %ymm2, %ymm3\n  fwait")
#guard !["  {vex} vpmadd52luq %zmm1, %zmm2, %zmm3", "  {vex} vpmadd52luq %ymm1, %ymm2, %ymm3{%k1}", "  {vex} vpmadd52luq %ymm17, %ymm2, %ymm3",
  "  {vex} vpaddq %ymm1, %ymm2, %ymm3", "  {vex3} vpmadd52luq %ymm1, %ymm2, %ymm3", "  fwait %rax"].any fun b => accepted (wrap b)
-- lfence is an instruction of its own, without effect
#guard ((parseFiles [(true, wrap "  lfence")]).toOption.map fun r => r.prog.code.any (·.mn == .s .lfence)) == some true
-- AArch64: two words by .inst, three barriers, and FASTP_CALL for an exported function
def armCode (body : String) :=
  (parseFiles [(true, "#include \"fastp_asm_a64.h\"\nFASTP_TEXT t_x\nFASTP_FUNC f_x\n" ++ body ++ "\n  ret\nFASTP_END f_x\nFASTP_LOCAL g_x\n  ret\nFASTP_END g_x\n")]
    (a64 := true)).toOption.map (·.prog.code)
def arm (body : String) : Option (List Mn) := (armCode body).map fun c => (c.map (·.mn)).take 2
def means (body : String) : Bool := (armCode body).any (·.all fun i => (sem i).isSome)
#guard ["  .inst 0xd503415f", "  .inst 0xd50330ff", "  dsb nsh", "  isb", "FASTP_CALL f_x", "  bl g_x"].map arm ==
  [A64.Ins.msrImm .dit 1, .barrier .sb, .barrier .dsb, .barrier .isb, .bl, .bl].map fun i => some [.a .nop, .a i]
#guard ["  .inst 0xd503405f", "  .inst 0xd503415f, 0xd503405f", "  dsb sy", "  bl f_x", "  bl here.f_x", "FASTP_CALL g_x", "FASTP_CALL here.f_x"].all (arm · == none)
#guard ["  .p2align 4, 0x90", "  .skip 4, 0x90", "  .nops 4"].all (arm · == none) && (arm "  .p2align 4").isSome
#guard (arm "#@ vl any\n  mul z0.d, z1.d, z2.d").isSome && arm "  mul z0.d, z1.d, z2.d" == none
#guard ["  mov x18, x1", "  ldr x1, [x2, #0xfffffff8]", "  mov x1, #-0xffffffffffffffff"].all (arm · == none)
#guard ["  ldp xzr, xzr, [x1]", "#@ vl any\n  ptrue p0.d", "#@ vl any\n  ptrue p0.d, vl4", "#@ vl any\n  add z0.d, z1.d, z2.d"].all (!means ·)
#guard ["  mov x17, x1", "  ldr x1, [x2, #0x7ff8]", "  mov x1, #-1", "  ldp xzr, x2, [x1]", "#@ vl any\n  ptrue p0.d, vl2", "#@ vl 128\n  add z0.d, z1.d, z2.d"].all means
#guard !accepted (wrap "  .inst 0xd503415f") && !accepted (wrap "FASTP_CALL f_x")

end Isa.X86
