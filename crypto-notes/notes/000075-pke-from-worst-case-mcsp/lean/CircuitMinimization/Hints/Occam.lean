import CircuitMinimization.Basic
import Foundations.Prob.FirstGood

/-! # Occam's razor -/

noncomputable section
namespace CircuitMinimization
open Pke Finset

/-- Any description of v bits that agrees with 48 (v + 2) random examples predicts the next label well. -/
theorem occam {X Ξ : Type} [Finite Ξ] [Nonempty Ξ] {v : ℕ} (h : V v → X → F2) (f : X → F2) (D : Ξ → X)
    (found : (Fin (48 * (v + 2)) → Ξ) → V v) :
    ((unif ((Fin (48 * (v + 2)) → Ξ) × Ξ)).pr fun ξ => h (found ξ.1) (D ξ.2) ≠ f (D ξ.2)) ≤
      ((unif (Fin (48 * (v + 2)) → Ξ)).pr fun ξ => ¬∀ r, h (found ξ) (D (ξ r)) = f (D (ξ r))) + 1 / 8 := by
  let error (d : V v) : ℝ := (unif Ξ).pr fun ξ => h d (D ξ) ≠ f (D ξ)
  let Fits (d : V v) (ξ : Fin (48 * (v + 2)) → Ξ) : Prop := ∀ r, h d (D (ξ r)) = f (D (ξ r))
  -- A description with error above 1/16 rarely fits, so rarely that we can take a union bound.
  have each (d : V v) : (unif _).pr (fun ξ => 1 / 16 < error d ∧ Fits d ξ) ≤ (1 / 8) ^ (v + 2) := by
    by_cases bad : 1 / 16 < error d
    · refine (Law.pr_mono _ fun _ => And.right).trans ((pr_unif_forall fun ξ => h d (D ξ) = f (D ξ)).le.trans ?_)
      rw [Fintype.card_fin, pow_mul]
      have right : (unif Ξ).pr (fun ξ => h d (D ξ) = f (D ξ)) ≤ 1 - 1 / (16 : ℕ) := by
        have : error d = 1 - _ := Law.pr_not _ fun ξ => h d (D ξ) = f (D ξ)
        push_cast
        linarith
      exact pow_le_pow_left₀ (pow_nonneg (Law.pr_nonneg ..) _)
        ((pow_le_pow_left₀ (Law.pr_nonneg ..) right 48).trans (one_sub_one_div_pow_le (n := 16) (by decide))) _
    · rw [Law.pr_eq]
      exact Law.ex_le_const _ fun ξ => by rw [ite_eq_right fun h => bad h.1]; positivity
  have misled : (unif _).pr (fun ξ => ∃ d, 1 / 16 < error d ∧ Fits d ξ) ≤ 1 / 16 := by
    refine (Law.pr_exists_le_card_mul_const _ each).trans ?_
    have : (2 * (1 / 8) : ℝ) ^ v ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_add, ← mul_assoc]
    push_cast
    rw [← mul_pow]
    linarith
  have pointwise (ξ) : error (found ξ) ≤ (if ¬Fits (found ξ) ξ ∨ ∃ d, 1 / 16 < error d ∧ Fits d ξ then 1 else 0) + 1 / 16 := by
    split_ifs with bad
    · exact (Law.pr_le_one ..).trans (by norm_num)
    · rw [zero_add]
      exact not_lt.1 fun large => bad ((Classical.em _).symm.imp id fun fits => ⟨_, large, fits⟩)
  rw [pr_unif_prod]
  refine (Law.ex_mono _ pointwise).trans ?_
  rw [Law.ex_add, Law.ex_const, ← Law.pr_eq]
  linarith [Law.pr_or_le (unif _) (fun ξ => ¬Fits (found ξ) ξ) fun ξ => ∃ d, 1 / 16 < error d ∧ Fits d ξ]

end CircuitMinimization
