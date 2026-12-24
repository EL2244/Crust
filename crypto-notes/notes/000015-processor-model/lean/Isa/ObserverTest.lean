import Isa.Run
/-! # Tests of the rules: for each, the words that it shows of some instructions, and instructions of which it shows nothing -/
namespace Isa.ObserverTest
open Core X86

/-- Location l holds 0x0101010101010101 (l + 1), loaded words are 7. -/
def words (o : Observer) (i : Instr) : Option (List W) :=
  (sem (i.seenBy o)).map (·.leaks.map (E.eval (fun _ => 0) 0 (fun l => 0x0101010101010101 * BitVec.ofNat 64 (l + 1)) fun _ => 7))

def at' (n size : Nat) : Operand := .mem { base := some n, disp := 8, size }
def s (m : SMn) (ops : List Operand) : Instr := { mn := .s m, ops }
def v (m : VMn) (ops : List Operand) (mask := 0) : Instr := { mn := .v m, ops, mask }
def a (x : A64.Ins) (ops : List Operand := []) : Instr := { mn := .a x, ops }
def r (l : Nat) : W := 0x0101010101010101 * BitVec.ofNat 64 (l + 1)
def x (n : Nat) : W := r (A64.xLoc n)

def standard : List (LeakRule × Instr × List W) := [
  (.reload, s .mov [.r 0 64, at' 1 8], [7]), (.reload, s .pop [.r 0 64], [7]), (.reload, s .movzx [.r 0 32, at' 1 1], [7]),
  (.reload, s .mov [.r 0 64, .mem { base := some 1, index := some (2, 1), size := 8 }], []), (.reload, s .add [.r 0 64, at' 1 8], []), (.reload, { s .mov [.r 0 64, at' 1 8] with forPublic := true }, []),
  (.reload, s .mov [.r 0 64, .mem { index := some (1, 1), size := 8 }], []),
  (.prefetch, v .prefetcht0 [at' 1 0], [r 1 + 8]), (.prefetch, a (.prfm (.off 2 16)), [x 2 + 16]), (.prefetch, s .lea [.r 0 64, at' 1 0], []),
  (.bitMask, s .pdep [.r 0 64, .r 1 64, .r 2 64], [r 2]), (.bitMask, s .pext [.r 0 64, .r 1 64, at' 2 8], [7]),
  (.bitMask, v .vpcompressb [.v 0 128, .v 1 128] 3, [r 27]), (.bitMask, v .vpexpandq [.v 0 128, .v 1 128] 3, [r 27]),
  (.bitMask, s .bzhi [.r 0 64, .r 1 64, .r 2 64], []),
  (.accessMask, v .vpaddq [.v 0 128, .v 1 128, at' 1 0] 2, [r 26]), (.accessMask, v .vmovdqu64 [at' 1 0, .v 1 128] 2, [r 26]),
  (.accessMask, v .vpsllq [.v 0 128, at' 1 0, .imm 1] 2, [r 26]), (.accessMask, v .vpsllq [.v 0 128, .v 1 128, at' 1 0] 2, []),
  (.accessMask, v .vpaddq [.v 0 128, .v 1 128, .v 2 128] 2, []), (.accessMask, v .vpshufb [.v 0 128, .v 1 128, at' 1 0] 2, []),
  (.predicate, a (.zp 128 .mla 64 0 3 1 2), [r (Loc.v 3 4)]), (.predicate, a (.zsel 128 64 0 3 1 2), [r (Loc.v 3 4)]),
  (.predicate, a (.zload 128 .ld1d 0 3 (.off 1 0)), [r (Loc.v 3 4)]), (.predicate, a (.plogic .and 0 3 1 2), []),
  (.vectorMul, v .vpmuludq [.v 0 128, .v 1 128, .v 2 128], [r 40, r 41, r 48, r 49]),
  (.vectorMul, v .vpmadd52luq [.v 0 128, .v 1 128, at' 1 0], [r 32, r 33, r 40, r 41, 7, 7]),
  (.vectorMul, v .pmullw [.v 0 128, .v 1 128], [r 32, r 33, r 40, r 41]), (.vectorMul, v .vpaddq [.v 0 128, .v 1 128, .v 2 128], []),
  (.stringStore, s .repStosq [.rel (-3)], [r 0, r 1]), (.stringStore, s .mov [at' 7 8, .r 0 64], []),
  (.division, s .div [.r 3 64], [r 2, r 0, r 3]), (.division, s .div [at' 3 4], [0x03030303, 0x01010101, 7]),
  (.division, a (.udiv true 0 1 2), [x 1, x 2]), (.division, s .mul [.r 3 64], []),
  (.urshr, a (.vshift .urshr false ⟨16, 8⟩ 0 1 1), [r 40, r 41]), (.urshr, a (.vshift .ushr false ⟨16, 8⟩ 0 1 1), []),
  (.dot, a (.dot true true 0 1 2 none), [r 40, r 41, r 48, r 49]), (.dot, a (.pmull false 0 1 2), [])]

def further : List (LeakRule × Instr × List W) := [
  (.fmov, a (.fmovGen true 0 1), [x 1]), (.fmov, a (.fmovGen false 0 1), [r 40]), (.fmov, a (.fmovW false 0 1), [0x29292929]),
  (.fmov, a (.umov 64 0 1 0), []),
  (.shiftCount, s .shl [.r 0 64, .r 1 8], [2]), (.shiftCount, s .shrx [.r 0 32, .r 1 32, .r 6 32], [7]),
  (.shiftCount, s .shld [.r 0 64, .r 2 64, .r 1 8], [2]), (.shiftCount, a (.shiftv .lsl true 0 1 2), [x 2 &&& 63]),
  (.shiftCount, a (.shiftv .lsl false 0 1 2), [x 2 &&& 31]), (.shiftCount, s .shl [.r 0 64, .imm 3], []), (.shiftCount, s .shl [.r 0 64], []),
  (.highHalves, s .mul [.r 3 64], [0x01010101, 0x04040404]), (.highHalves, s .mulx [.r 0 64, .r 1 64, at' 3 8], [0x03030303, 0]),
  (.highHalves, s .imul [.r 1 64, .r 3 64], [0x02020202, 0x04040404]), (.highHalves, s .imul [.r 1 64, .r 3 64, .imm (-1)], [0x04040404, 0xffffffff]),
  (.highHalves, a (.madd false true 0 1 2 3), [(x 1).ext 32 32, (x 2).ext 32 32]), (.highHalves, a (.mulh false 0 1 2), [(x 1).ext 32 32, (x 2).ext 32 32]),
  (.highHalves, s .imul [.r 1 32, .r 3 32], []), (.highHalves, a (.madd false false 0 1 2 3), []),
  (.pushed, s .push [.r 3 64], [r 3]), (.pushed, s .call [.rel 0], [0]), (.pushed, a (.stp 8 1 2 (.pre 32 (-16))), [x 1, x 2]),
  (.pushed, a (.stp 8 1 2 (.off 32 0)), []), (.pushed, s .mov [at' 4 8, .r 3 64], []), (.pushed, s .pop [.r 3 64], []),
  (.branch, s (.jcc .e) [.rel 0], [0]), (.branch, s (.jcc .ne) [.rel 0], [1]), (.branch, a (.cbz false true 1) [.rel 0], [1]),
  (.branch, s .jmp [.rel 0], [])]

def cases := standard ++ further

example : cases.all (fun c => words [c.1] c.2.1 == some c.2.2) := by decide +kernel
/-- An observer without rules is shown no word, and every rule is tested both ways. -/
example : cases.all (fun c => words [] c.2.1 == some []) := by decide +kernel
example : LeakRule.all.all (fun r => cases.any (fun c => c.1 == r && c.2.2.isEmpty) && cases.any (fun c => c.1 == r && !c.2.2.isEmpty)) := by decide +kernel
theorem all_rules (r : LeakRule) : r ∈ LeakRule.all := by cases r <;> decide
/-- At MXCSR 0x1fbf a multiplication shows zeros. -/
example : (sem (v .vpmuludq [.v 0 128, .v 1 128, .v 2 128])).map (·.leaks.map (E.eval (fun _ => 0) 0 (fun _ => 0x1fbf) fun _ => 0)) = some [0, 0, 0, 0] := by
  decide +kernel
/-- The standard observer, and an instruction given by its meaning, which keeps its own words. -/
example : LeakRule.all.filter (!Observer.standard.contains ·) = [.fmov, .shiftCount, .highHalves, .pushed, .branch] := by decide
example : words [] { mn := .micro { leaks := [.reg 0] } } = some [r 0] := by decide +kernel
/-- Code for secrets may not reach an instruction that shows less, or a jump that cannot be followed. -/
example : [{ s .nop [] with forPublic := true }, (s .nop []).seenBy [], s .jmp [.rel 0], s .call [.r 0 64], a (.br true 1), { mn := .micro {} }].all (·.exempt) ∧
    ![s .ret [], s .jmp [.label (.code 0)], (s .nop []).seenBy LeakRule.all].any (·.exempt) := by decide +kernel
/-- The S-box is a permutation with the stated inverse, and has the values of FIPS 197 (section 5.1.1, figure 7) at three places. -/
example : (List.range 256).all (fun b => GF8.sboxInv (GF8.sbox b) == b) ∧ [0, 0x53, 0xff].map GF8.sbox = [0x63, 0xed, 0x16] := by decide +kernel

end Isa.ObserverTest
