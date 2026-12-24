import LossyFunctions.Definitions
import Shared.Probability.Basic
import Shared.Probability.RandomLinear

/-!
# The span of many samples

The linear algebra behind Shmueli and Zhandry's lemma on anti-concentration.
-/

noncomputable section
namespace LossyFunctions.OneShot
open Complexity Cryptography Matrix Module Submodule

variable {n : ℕ}

/-- The probability that `R` samples of `μ` do not span `Δ`. -/
def missed (μ : Law (Str n)) (R : ℕ) (Δ : Str n) : ℝ := (μ.iid (Fin R)).pr fun v => Δ ∉ span F2 (Set.range v)

/-- One more sample is seldom new, because the span can grow only `n` times. -/
theorem ex_missed_le (μ : Law (Str n)) (R : ℕ) : (R + 1) * μ.ex (missed μ R) ≤ n := by
  classical
  suffices ∀ W : Submodule F2 (Str n),
      ((R + 1) * μ.ex fun Δ => (μ.iid (Fin R)).pr fun v => Δ ∉ W ⊔ span F2 (Set.range v)) ≤ (n : ℝ) - finrank F2 W by
    have := this ⊥
    simp only [bot_sup_eq] at this
    exact this.trans (sub_le_self _ (Nat.cast_nonneg _))
  have grows (W : Submodule F2 (Str n)) :
      (μ.ex fun a => (n : ℝ) - finrank F2 ↥(W ⊔ span F2 {a})) ≤ n - finrank F2 W - μ.pr (· ∉ W) := by
    rw [Law.pr_eq, ← μ.ex_const ((n : ℝ) - finrank F2 W), ← Law.ex_sub]
    refine μ.ex_mono fun a => ?_
    by_cases h : a ∈ W
    · rw [sup_eq_left.2 ((span_singleton_le_iff_mem a W).2 h)]
      simp [h]
    · simp [finrank_sup_span_singleton h, h, sub_sub]
  have outside (W : Submodule F2 (Str n)) (R : ℕ) :
      (μ.ex fun Δ => (μ.iid (Fin R)).pr fun v => Δ ∉ W ⊔ span F2 (Set.range v)) ≤ μ.pr (· ∉ W) := by
    rw [μ.pr_eq]
    refine μ.ex_mono fun Δ => ?_
    by_cases h : Δ ∈ W
    · simp [h, mem_sup_left h]
    · simpa [h] using Law.pr_le_one _ _
  induction R with
  | zero =>
    intro W
    have := μ.ex_nonneg (fun a => (n : ℝ) - finrank F2 ↥(W ⊔ span F2 {a})) fun a =>
      sub_nonneg.2 (Nat.cast_le.2 ((Submodule.finrank_le _).trans_eq (finrank_fin_fun F2)))
    rw [Nat.cast_zero]
    linarith [outside W 0, grows W]
  | succ R ih =>
    intro W
    have first : (μ.ex fun Δ => (μ.iid (Fin (R + 1))).pr fun v => Δ ∉ W ⊔ span F2 (Set.range v)) =
        μ.ex fun a => μ.ex fun Δ => (μ.iid (Fin R)).pr fun v => Δ ∉ W ⊔ span F2 {a} ⊔ span F2 (Set.range v) := by
      rw [Law.ex_comm]
      simp only [Law.iid, Law.pi_finCons, Law.pr_bind, Law.pr_map, Fin.range_cons, span_insert, sup_assoc]
    have rest := μ.ex_mono fun a => ih (W ⊔ span F2 {a})
    rw [Law.ex_const_mul, ← first] at rest
    push_cast
    linarith [outside W (R + 1), grows W]

/-- Samples that are all orthogonal to `α` span only vectors that are. -/
theorem le_missed (μ : Law (Str n)) (R : ℕ) {Δ α : Str n} (h : Δ ⬝ᵥ α ≠ 0) :
    1 ≤ missed μ R Δ + R * μ.pr (· ⬝ᵥ α ≠ 0) := by
  have some := (μ.iid (Fin R)).pr_exists_le_card_mul_const (E := fun j v => v j ⬝ᵥ α ≠ 0)
    fun j => (Law.pr_pi_apply (fun _ => μ) j (· ⬝ᵥ α ≠ 0)).le
  have none : ((μ.iid (Fin R)).pr fun v => ¬ ∃ j, v j ⬝ᵥ α ≠ 0) ≤ missed μ R Δ := by
    refine Law.pr_mono _ fun v hv mem => h ?_
    obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun F2).1 mem
    simp only [not_exists, not_not] at hv
    simp [sum_dotProduct, hv]
  rw [Law.pr_not] at none
  rw [Fintype.card_fin] at some
  linarith

/-- Suppose that samples of `μ α` are nearly always orthogonal to `α`, and yet, on average over `α`, span each vector
about as often as samples of `ν` do. Then `ν` nearly always gives zero. -/
theorem mul_pr_ne_zero_le (ν : Law (Str n)) (μ : Str n → Law (Str n)) (c : ℕ)
    (orthogonal : ∀ α, (c * (c * n) : ℕ) * (μ α).pr (· ⬝ᵥ α ≠ 0) ≤ 1)
    (same : ∀ Δ, c * |missed ν (c * n) Δ - (unif (Str n)).ex fun α => missed (μ α) (c * n) Δ| ≤ 1) :
    c * ν.pr (· ≠ 0) ≤ 6 := by
  have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have each (Δ : Str n) : c * (if Δ ≠ 0 then 1 else 0 : ℝ) ≤ 2 * c * missed ν (c * n) Δ + 4 := by
    split_ifs with h
    · have half : ((unif (Str n)).ex fun α => if Δ ⬝ᵥ α ≠ 0 then (c : ℝ) else 0) = c / 2 := by
        refine (ex_unif_comp (law_dotProduct (F := F2) (n := Fin n) h) fun b : F2 =>
          if b ≠ 0 then (c : ℝ) else 0).trans ?_
        rw [ex_unif_F2]
        simp
      have mean := (unif (Str n)).ex_mono (φ := fun α => if Δ ⬝ᵥ α ≠ 0 then (c : ℝ) else 0)
        (ψ := fun α => c * missed (μ α) (c * n) Δ + 1) fun α => by
          split_ifs with h
          · have := orthogonal α
            rw [Nat.cast_mul] at this
            linarith [mul_le_mul_of_nonneg_left (le_missed (μ α) (c * n) h) c0]
          · exact add_nonneg (mul_nonneg c0 (Law.pr_nonneg _ _)) zero_le_one
      rw [half, Law.ex_add, Law.ex_const_mul, Law.ex_const] at mean
      linarith [(mul_le_mul_of_nonneg_left (neg_le_abs _) c0).trans (same Δ)]
    · linarith [mul_nonneg c0 (show 0 ≤ missed ν (c * n) Δ from Law.pr_nonneg _ _)]
  have mean := ν.ex_mono each
  rw [Law.ex_const_mul, ← Law.pr_eq, Law.ex_add, Law.ex_const_mul, Law.ex_const] at mean
  have rare : c * ν.ex (missed ν (c * n)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (ex_missed_le ν (c * n)) c0
    push_cast at this
    exact le_of_mul_le_mul_left (a := (c : ℝ) * n + 1) (by linarith) (by positivity)
  linarith

end LossyFunctions.OneShot
