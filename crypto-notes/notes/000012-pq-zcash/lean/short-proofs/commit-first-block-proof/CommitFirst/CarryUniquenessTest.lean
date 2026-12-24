import CommitFirst.AdmissionCheck
import LayoutCheckers.CompletenessChecker
/-! Test that each adder row defines one new carry, and each carry has one place. -/
set_option autoImplicit false
namespace CommitFirst
open CompiledCircuits LayoutChecks
def adders : List Nat := (List.range 10752).filter (· % 32 ≠ 31)
def carOk (b : ByteArray) (d : Dp) : Bool := let n := min (wd b d.DG[0]!) 100000; let a := masksF b d n
  let iv := invT 10752 ((List.range 10432).map fun i => wd b (d.o + i)); let inv := (iv.getD · 0); let D := 2 ^ 6400 - 1; let S := adders.foldl (fun s p => s ||| 2 ^ (22785 + p)) D
  tri (adders.map fun p => (factF b d a p, 22785 + p)) D && (List.range 10432).all (fun i => wd b (d.o + i) < 10752 → inv (wd b (d.o + i)) = i) &&
  (List.range 40000).all (fun j => S.testBit j → j < 6400 ∨ 22784 ≤ j ∧ j < 33536 ∧ inv (j - 22784) < 10432 ∧ wd b (d.o + inv (j - 22784)) = j - 22784) &&
  (List.range 10752).all fun p => let f := factF b d a p; (p % 32 = 31 → f = (0, 0, 0)) ∧ ∀ m ∈ [f.1, f.2.1, f.2.2], m &&& S = m ∧ m >>> 40000 = 0
end CommitFirst
