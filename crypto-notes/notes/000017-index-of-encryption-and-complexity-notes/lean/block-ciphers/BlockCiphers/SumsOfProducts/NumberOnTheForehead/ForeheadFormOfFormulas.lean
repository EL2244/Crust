import Mathlib
import BlockCiphers.SumsOfProducts.NumberOnTheForehead.NumberOnTheForehead
import Foundations.PolyTime.Bits.Linear
import Foundations.PolyTime.Bridge.FormulaProgram
import Foundations.PolyTime.Circuit.LevelsClassW
import Foundations.PolyTime.Program.Small

/-! Threshold formulas of polynomial size have small programs and belong to the class W (`formulaWStatement`). Hence
such a formula, composed with any affine map, has a number-on-the-forehead form for polylogarithmically many players
(`hasForm_of_formula`). -/

open scoped Classical

section
noncomputable section

namespace Pke.Align

open Pke.Unif

universe u

/-- The statement for polynomial-size threshold formulas. -/
def FormulaWStatement : Prop :=
  ∀ A ≥ 1, ∃ t₀ : ℕ, ∀ ⦃α : Type u⦄ (e : α → Unif.Tree) (t n m d : α → ℕ)
    (φ : ∀ a, Notions.Threshold (Fin (n a)) (m a) (d a)), PTime e t → PTime e n → PTime e m → PTime e d →
    (PTime e fun a => (φ a).code) → (∀ a, t₀ ≤ t a ∧ (m a + 2) ^ d a ≤ t a ^ A) →
    UW e (fun a (x : Fin (n a) → F2) => (φ a).val x) (A * (2 * A + 2)) (fun a => t a ^ (3 * A + 1)) t ∧
      UProg e (fun a (x : Fin (n a) → F2) => (φ a).val x) fun a => t a ^ (3 * A)

end Pke.Align
end
end

section
noncomputable section

namespace Pke.Align

open Pke.Unif Notions

universe u

theorem formulaWStatement : FormulaWStatement.{u} := by
  intro A hA
  obtain ⟨t₀, classW⟩ := Levels.exists_uW_climb.{u} A
  refine ⟨t₀ + 1, fun α e t n m d φ ht hn hm hd hφ h => ?_⟩
  have bd : PBound e fun a => (m a + 2) ^ d a := (ht.pbound.pow A).of_le fun a => (h a).2
  have hX : Listed e fun a => Idx (Fin (n a) → F2) := by ptime
  refine ⟨(((classW (computed_gates hn hm hd hφ bd) hd ht .finZero fun a =>
    ⟨(Nat.le_succ _).trans (h a).1, (h a).2⟩).comp_affine (.lam (uAffine_literal hn hφ)) hX).congr fun a x =>
      (climb_gates (o := 0) (φ a) le_rfl List.prefix_rfl x).symm).mono le_rfl (fun a => ?_) fun _ => le_rfl,
    (uProg_of_formula φ hn hm hd hφ bd).mono fun a => ?_⟩
  · exact Nat.pow_le_pow_right ((Nat.succ_pos _).trans_le (h a).1) (by omega)
  · rw [mul_comm]
    exact pow_le_pow_mul (h a).2 3

end Pke.Align
end
end

section
noncomputable section

namespace Pke.Align

open Pke.Unif Filter Notions

/-- Polynomial-size threshold formulas have small programs and belong to the class W. -/
theorem hasProg_and_inW_of_formula {A : ℕ} (hA : 1 ≤ A) : ∀ᶠ t : ℕ in atTop, ∀ (n m d : ℕ) (φ : Threshold (Fin n) m d),
    (m + 2) ^ d ≤ t ^ A → HasProg (fun x : V n => φ.val x) (t ^ (3 * A)) ∧
      InW (fun x : V n => φ.val x) (A * (2 * A + 2)) (t ^ (3 * A + 1)) t := by
  obtain ⟨t₀, h⟩ := formulaWStatement.{0} A hA
  refine (eventually_ge_atTop t₀).mono fun t ht n m d φ size => ?_
  obtain ⟨classW, prog⟩ := h (fun _ : Unit => .nil) _ _ _ _ (fun _ => φ) (.const t) (.const n) (.const m) (.const d)
    (.const _) fun _ => ⟨ht, size⟩
  exact ⟨prog.hasProg (), classW.inW ()⟩

end Pke.Align
end
end

noncomputable section

namespace Pke.Keys.Forehead

open Filter Notions

theorem hasForm_of_formula (C : ℕ) : ∃ a c : ℕ, 0 < a ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (X : Type) [Fintype X], Fintype.card X = n → ∀ (P : Type) [Fintype P], Nat.clog 2 n ^ a ≤ Fintype.card P →
      ∀ B : P → Finset X, Pairwise (Function.onFun Disjoint B) → ∀ Λ : ℕ, n ^ (c - 1) ≤ Λ ^ c →
        ∀ (Y : Type) [Fintype Y], Fintype.card Y ≤ n ^ C → ∀ (N m d : ℕ) (φ : Threshold (Fin N) m d),
          (m + 2) ^ d ≤ n ^ C → ∀ π : (X → F2) × (Y → F2) → V N, IsAffine π →
            HasForm (fun y x => φ.val (π (x, y))) B (Fin Λ → F2) (2 ^ (3 * n)) := by
  set A := 11 * C + 1
  obtain ⟨a, c, n₀, ha, hc, form⟩ := foreheadStatement (A * (2 * A + 2)) (3 * A + 1)
  have large : Tendsto (Nat.nthRoot 10) atTop atTop := tendsto_atTop_atTop.2 fun b =>
    ⟨b ^ 10, fun n hn => (Nat.le_nthRoot_iff (by decide)).2 hn⟩
  have scale : ∀ᶠ n : ℕ in atTop, n ≤ Nat.nthRoot 10 n ^ 11 := by growth
  refine ⟨a, c, ha, hc, ?_⟩
  filter_upwards [eventually_ge_atTop n₀, eventually_ge_atTop 1, scale,
    large.eventually (Align.hasProg_and_inW_of_formula (A := A) (by omega))]
    with n hn hn₁ scale classW X _ hX P _ hP B hB Λ hΛ Y _ hY N m d φ hφ π hπ
  have ht : 1 ≤ Nat.nthRoot 10 n := (Nat.le_nthRoot_iff (by decide)).2 (by simpa using hn₁)
  have htn : Nat.nthRoot 10 n ≤ n := (Nat.le_self_pow (by decide) _).trans (Nat.pow_nthRoot_le (.inl (by decide)))
  have size : n ^ C ≤ Nat.nthRoot 10 n ^ A :=
    ((Nat.pow_le_pow_left scale C).trans_eq (pow_mul ..).symm).trans (Nat.pow_le_pow_right ht (by omega))
  exact form n hn X hX P hP B hB Λ hΛ Y (hY.trans (Nat.pow_le_pow_right hn₁ (by omega))) _
    (((classW N m d φ (hφ.trans size)).2.comp_affine hπ).mono le_rfl (Nat.pow_le_pow_left htn _) le_rfl)

end Pke.Keys.Forehead
