import Verifier.BinaryFieldArithmetic
/-! Rabin's test for X^128 + X^7 + X^2 + X + 1, in the kernel. -/
namespace CommitFirst.ByteVerifier
open TerminalVerifier
def gf : GF := ⟨128, 0, 0x87, #[], #[]⟩
theorem irr1 : Nat.repeat (fun a : F => gf.mul a a) 128 2 = 2 := by decide +kernel
def x64 : F := Nat.repeat (fun a : F => gf.mul a a) 64 2 + 2
theorem irr2 : gf.mul x64 (gf.inv x64) = 1 := by decide +kernel
end CommitFirst.ByteVerifier
