import Vrf.Math.Sumcheck.Statement
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
/-! # The count of exceptions is exact and is reached -/
noncomputable section
namespace Vrf.Math.Sumcheck.Witness
open Classical Function Finset
/-- AllBut counts the exceptions, the degree is a true limit, a product of two extensions has degree 2, and the variables still
to come are the later ones. -/
def Pins : Prop := (∀ (α : Type) [Fintype α] d (P : α → Prop), AllBut d P ↔ (univ.filter fun t => ¬ P t).card ≤ d) ∧
  (IsPoly 2 (fun t : ZMod 5 => t * t) ∧ ¬ IsPoly 1 fun t : ZMod 5 => t * t) ∧
  (∀ (K ι : Type) [CommRing K] [Fintype ι] [DecidableEq ι] (f g : (ι → Bool) → K), DegEach 2 fun x => mle f x * mle g x) ∧
  ¬ DegEach 1 (fun x : Unit → ZMod 5 => x () * x ()) ∧ later 3 1 = {1, 2}
/-- The zero function is summed over one variable, and the claim is false. Modulo 7 a message of degree 2 passes at two
challenges. Modulo 8, which is no field, one passes at four. -/
def Reached : Prop :=
  ((1 : ZMod 7) ≠ part oneW {()} (fun _ => 0) 0 ∧ ¬ AllBut 1 fun t => plainStepD (1 : ZMod 7) 6 ![1] t ≠ part oneW ∅ (fun _ => 0) (update 0 () t)) ∧
  (7 : ZMod 8) ≠ part oneW {()} (fun _ => 0) 0 ∧ ¬ AllBut 3 fun t => plainStepD (7 : ZMod 8) 7 ![1] t ≠ part oneW ∅ (fun _ => 0) (update 0 () t)

theorem allBut_iff {α : Type} [Fintype α] {d : ℕ} {P : α → Prop} : AllBut d P ↔ (univ.filter fun t => ¬ P t).card ≤ d :=
  ⟨AllBut.card_le, fun h => ⟨_, h, fun t ht => by simpa using ht⟩⟩
theorem not_allBut {α : Type} {d : ℕ} {P : α → Prop} (s : Finset α) (c : d < s.card) (h : ∀ t ∈ s, ¬ P t) : ¬ AllBut d P :=
  fun ⟨_, a, b⟩ => (c.trans_le (card_le_card fun t ht => by_contra fun n => h t ht (b t n))).not_ge a
theorem square : ¬ IsPoly 1 fun t : ZMod 5 => t * t := fun h => absurd (h.eval_one 2) (by decide)
theorem pins : Pins := ⟨fun _ _ _ _ => allBut_iff, ⟨IsPoly.id.mul IsPoly.id, square⟩,
  fun _ _ _ _ _ f g => (degEach_mle f).mul (degEach_mle g), fun h => square (by simpa using h 0 ()), by decide⟩
theorem reached : Reached := by
  simp only [Reached, part, mul_zero, sum_const_zero]
  exact ⟨⟨by decide, not_allBut {2, 3} (by decide) (by decide)⟩, by decide, not_allBut {1, 3, 5, 7} (by decide) (by decide)⟩
end Vrf.Math.Sumcheck.Witness
