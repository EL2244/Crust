import Spec.Baselines
import Spec.InPower
import Standards.Field.Lemmas
import Witness.Cases

/-! # Values of the maps for comparison, evaluated by the kernel -/
namespace HashToGroup.Small
open Standards Baseline

def agrees (f : GF 47 → GF 47 → Option (GF 47 × GF 47)) : (Nat × Nat) × Option (Nat × Nat) → Bool
  | ((u, v), P) => (f (.ofNat 47 u) (.ofNat 47 v)).map numbers = P

abbrev E47 := curve 47 15
def Z47 : GF 47 := sswuZ47_15 mod 47
def root47 (a : GF 47) : GF 47 := (SQRT a).2
def arbitrary47 : Swift 47 := ⟨2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41⟩

theorem sswuTwice_47 : sswuTwice47_15.all (agrees (sswuTwice E47 root47 Z47)) := by decide +kernel
theorem sswuTwiceAlmost_47 : sswuTwiceAlmost47_15.all (agrees (sswuTwiceAlmost E47 root47 Z47)) := by decide +kernel
theorem totalTwice_47 : totalTwice47_15.all (agrees (totalTwice E47)) := by decide +kernel
theorem twoSymbols_47 : twoSymbols47_15.all (agrees (twoSymbols E47)) := by decide +kernel
theorem sixthRoot_47 : sixthRoot47_15.all (agrees fun t u => affine (SixthRoot.MAP E47 (t, u))) := by decide +kernel
theorem sixthRootAlmost_47 : sixthRootAlmost47_15.all (agrees fun t u => SixthRoot.ALMOST E47 (t, u)) := by decide +kernel
theorem fourthRootAlmost_47 : fourthRootAlmost47_15.all (agrees fun u v => FourthRoot.ALMOST E47 (u, v)) := by
  decide +kernel
theorem icart_47 : icart47_15.all (agrees fun u _ => ICART E47 (3 * Rfc9380.CMOV u 1 (u = 0))) ∧ ICART E47 0 = none := by decide +kernel
theorem swiftec_47 : swiftec47.all (agrees fun u t => swiftec arbitrary47 u t (odd t)) := by decide +kernel

/-- The constants of code/reference/isogeny.py for p = 31, b = 15. -/
def swift31 : Swift 31 := ⟨15, 29, 28, 6, 9, 22, 29, 17, 26, 3, 6, 22, 12⟩

instance {p} [NeZero p] (P : GF p → Prop) [DecidablePred P] : Decidable (∀ x, P x) :=
  decidable_of_iff (∀ x ∈ GF.elements p, P x) ⟨fun h x => h x (GF.mem_elements x), fun h x _ => h x⟩

theorem valid_31 : swift31.Valid (curve 31 15) := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Each condition refuses other constants. -/
theorem invalid_31 : ¬{ swift31 with X0 := 0 }.Valid (curve 31 15) ∧ ¬swift31.Valid (curve 31 16) ∧
    ¬{ swift31 with K0 := 4 }.Valid (curve 31 15) :=
  ⟨fun h => absurd h.conic (by decide +kernel), fun h => absurd h.isogeny (by decide +kernel),
    fun h => absurd h.poles (by decide +kernel)⟩

/-- At p = 5, v = 0 occurs with u = 1. -/
theorem icart_5 : ICART (curve 5 1) 1 = some (3, 3) := by decide +kernel

section
open FourthRoot.AnyPrime

theorem anyPrime_31 : fourthRoot31_6.all fun row =>
    MAP (curve 31 6) (POWER 4) (elements 31 row.1) = FourthRoot.MAP (curve 31 6) (elements 31 row.1) := by decide +kernel

instance (ROOT : GF 23 → GF 23 → GF 23 × GF 23) : Decidable (IsRoot ROOT) := by unfold IsRoot; infer_instance

/-- Nothing is asked at s = 0 or q = 0, and each equation is asked. -/
theorem isRoot_23 : IsRoot (p := 23) (fun s q => if s = 0 ∨ q = 0 then (1, 2) else POWER 3 s q) ∧
    ¬IsRoot (p := 23) (fun _ q => (q, 1)) ∧ ¬IsRoot (p := 23) (fun s _ => ((SQRT s).2, 0)) := by decide +kernel

end

end HashToGroup.Small
