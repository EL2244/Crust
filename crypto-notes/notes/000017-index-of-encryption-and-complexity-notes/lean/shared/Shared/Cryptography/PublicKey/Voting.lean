import Shared.Complexity.Circuit.Majority
import Shared.Cryptography.Efficient
import Shared.Probability.Concentration.Hoeffding

/-! # A majority of polynomially many trials turns a noticeable edge into an exponentially small error -/

noncomputable section
namespace Cryptography.Voting
open Complexity Filter Shared

theorem pr_wrong {ι α : Type} [Fintype ι] (μ : Law α) (f : α → F2) {m : F2} {γ : ℝ} (hγ : 0 ≤ γ)
    (h : μ.pr (f · ≠ m) ≤ 1 / 2 - γ) :
    ((μ.iid ι).pr fun x => majority (fun i => f (x i)) ≠ m) ≤ Real.exp (-(2 * Fintype.card ι * γ ^ 2)) := by
  have right : 1 / 2 + γ ≤ μ.pr (f · = m) := by linarith [μ.pr_not (f · = m)]
  refine le_trans (Law.pr_mono _ fun x wrong => ?_)
    (Law.hoeffding_majority (fun _ : ι => μ) (fun _ a => f a = m) (fun _ => right) hγ)
  have le := card_le_of_majority_ne wrong
  rw [← Finset.card_univ, ← Finset.card_filter_add_card_filter_not (s := .univ) fun i => f (x i) = m, two_mul]
  exact Nat.add_le_add_left le _

/-- An edge of `1 / q n` needs about `n (q n)²` trials. -/
theorem exists_trials (L : Level) [L.IsStandard] {q : ℕ → ℕ} (hq : PolyBounded q) (pos : ∀ᶠ n in atTop, 0 < q n) :
    ∃ r : ℕ → ℕ, PTime enc r ∧ L fun n _ ε => Real.exp (-(2 * r n * (1 / q n) ^ 2)) ≤ ε := by
  obtain ⟨r, hr, le⟩ := (pbound_of_polyBounded (PolyBounded.id.mul (hq.pow 2))).exists_ptime
  refine ⟨r, hr, Level.of_le_exp one_pos (pos.mono fun n pos => Real.exp_le_exp.2 (neg_le_neg ?_))⟩
  have le : (n : ℝ) * (q n : ℝ) ^ 2 ≤ r n := by exact_mod_cast le n
  rw [Real.rpow_one, div_pow, one_pow, mul_one_div, le_div_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) (r n)]

end Cryptography.Voting
