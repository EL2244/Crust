import Isa.Sym.Rel
import Isa.Text
/-!
# Controls for what the observer sees on x86-64

Each line of code runs on eight words at `rdi`, with `rsi` at a table of 512 bytes and MXCSR as given.  `rax`, `k1` and `zmm1`
hold words of the input, read by forms that show nothing.  The executor has to refuse the line if the words are secret, and to
accept it if they are public.
-/
namespace Isa.Sym.LeakTest
open Isa Core X86

def text (line : String) : String := "#include \"fastp_asm.h\"\nFASTP_TEXT t_x\nFASTP_FUNC f_x\n  movq (,%rdi,1), %rax\n  kmovw %eax, %k1\n" ++
  "  vmovdqu64 (%rdi), %zmm1\n" ++ line ++ "\n  retq\nFASTP_END f_x\n"

def accepted (line : String) (pub : Bool) (mx : W := 0x1f80) : Bool :=
  let p := Program.ofText [text line]
  !p.code.isEmpty && (check p
    { entry := 0, regions := [⟨0, 0, 256, true⟩, ⟨0, 256, 264, false⟩, ⟨1, 0, 64, false⟩, ⟨2, 0, 512, true⟩], aligns := [(0, 16, 8), (2, 64, 0)],
      pre := [(.reg 4, .ptr 0 256), (.reg 7, .ptr 1 0), (.reg 6, .ptr 2 0), (.reg 20, .c mx), (.cell 0 32, .inp 16)] ++
        (List.range 8).map (fun k => (.cell 1 k, .inp k)) ++ (List.range 8).map (fun k => (.cell 2 k, .inp (8 + k))),
      nArg := 16, pub := if pub then List.range 16 else [], outs := [], steps := p.code.length, uses := [] }).isSome

def shown : List String := ["  movq 8(%rdi), %rcx", "  movl 8(%rdi), %ecx", "  movzbl 8(%rdi), %ecx",
  "  movq %rax, -8(%rsp)\n  leaq -8(%rsp), %rsp\n  popq %rcx", "  pdepq %rax, %rdi, %rcx", "  pextq 8(%rdi), %rax, %rcx",
  "  vmovdqu64 (%rsi), %zmm2 {%k1}{z}", "  vpaddq (%rsi), %zmm1, %zmm1 {%k1}", "  vpblendmq (%rsi), %zmm1, %zmm2 {%k1}",
  "  vpbroadcastq (%rsi), %zmm1 {%k1}", "  vmovdqu64 %zmm1, (%rsi) {%k1}", "  vpcmpeqq (%rsi), %zmm1, %k2 {%k1}",
  "  vpexpandq %zmm1, %zmm2 {%k1}{z}", "  vpmuludq %zmm1, %zmm1, %zmm2", "  vpmuldq (%rsi), %zmm1, %zmm2", "  vpmulld %zmm1, %zmm1, %zmm2",
  "  vpmullq %zmm1, %zmm1, %zmm2", "  vpxorq %zmm2, %zmm2, %zmm2\n  vpmadd52luq %zmm2, %zmm2, %zmm1",
  "  vpxorq %zmm2, %zmm2, %zmm2\n  vpmadd52huq %zmm1, %zmm1, %zmm2", "  prefetcht0 (%rax)",
  "  movl $1, %ecx\n  movq %rsi, %rdi\n  rep stosq"]

/-- Forms that the observer is assumed not to see. -/
def hidden : List String := ["  movq 8(,%rdi,1), %rcx", "  addq 8(%rdi), %rax", "  movbeq 8(%rdi), %rcx", "  movslq 8(%rdi), %rcx",
  "  movsbq 8(%rdi), %rcx", "  movzwl 8(%rdi), %ecx", "  movb 8(%rdi), %al", "  movw 8(%rdi), %ax", "  kmovb 8(%rdi), %k2", "  pdepq %rdi, %rax, %rcx",
  "  vpermt2q (%rsi), %zmm1, %zmm1 {%k1}", "  vpshufb (%rsi), %zmm1, %zmm1 {%k1}", "  vpsllq (%rsi), %zmm1, %zmm1 {%k1}",
  "  vinserti64x2 $1, (%rsi), %zmm1, %zmm1 {%k1}", "  vmovddup (%rsi), %zmm1 {%k1}", "  vpackusdw (%rsi), %zmm1, %zmm1 {%k1}",
  "  vgf2p8affineqb $0, (%rsi), %zmm1, %zmm1 {%k1}", "  tzcntq %rax, %rcx", "  movq %rax, %rcx\n  shlq %cl, %rax"]

#guard shown.all fun l => !accepted l false && accepted l true
#guard hidden.all (accepted · false)
-- a product of vectors is not shown at MXCSR 0x1fbf, nor is floating point, which faults at any other value
#guard ["  vpmuludq %zmm1, %zmm1, %zmm2", "  vcvtqq2pd %zmm1, %zmm2"].all fun l => accepted l false 0x1fbf && !accepted l false
-- branches and addresses
#guard ["  testq %rax, %rax\n  je Lx_y\n  nop\nLx_y:", "  andl $7, %eax\n  movq (%rsi,%rax,8), %rcx"].all (!accepted · false)

end Isa.Sym.LeakTest
