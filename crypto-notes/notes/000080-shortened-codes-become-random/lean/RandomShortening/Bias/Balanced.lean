import Shared.Probability.Concentration.Hoeffding
import Shared.Probability.RandomLinear
import Shared.LinearAlgebra.GrowthTactic
import RandomShortening.Statements
import RandomShortening.Bias.Flat

/-!
# First facts about balanced codes

The rows of a balanced code are flat, so a few random rows are linearly independent (Lemma 3.2(a)). Almost all long codes
are balanced. Together these show that the hypotheses of Theorem 1.1 can be met.
-/

noncomputable section

namespace RandomShortening

open Complexity Cryptography Filter Finset Matrix Module Real Topology

variable {ι : Type} [Fintype ι] {k₀ n L : ℕ} {A : Matrix ι (Fin k₀) F2} {β : ℝ}

theorem card_ones_eq_hammingNorm (c : ι → F2) : #{i | c i = 1} = hammingNorm c :=
  congrArg card (filter_congr fun i _ => (by decide : ∀ b : F2, b = 1 ↔ b ≠ 0) (c i))

/-- Small bias means that every nonzero codeword vanishes at about half of the positions. -/
theorem biasAtMost_iff_pr [Nonempty ι] :
    BiasAtMost A β ↔ ∀ x ≠ 0, |2 * (unif ι).pr (fun i => A i ⬝ᵥ x = 0) - 1| ≤ β := by
  refine forall₂_congr fun x _ => ?_
  have pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have total : (#{i | (A *ᵥ x) i = 0} : ℝ) + #{i | (A *ᵥ x) i = 1} = Fintype.card ι := by
    rw [card_ones_eq_hammingNorm]
    exact_mod_cast card_zero_add_hammingNorm (A *ᵥ x)
  have zeros : (unif ι).pr (fun i => A i ⬝ᵥ x = 0) * Fintype.card ι = #{i | (A *ᵥ x) i = 0} := by
    rw [pr_unif, div_mul_cancel₀ _ pos.ne']
    rfl
  rw [show (#{i | (A *ᵥ x) i = 0} : ℝ) - #{i | (A *ᵥ x) i = 1} =
    (2 * (unif ι).pr (fun i => A i ⬝ᵥ x = 0) - 1) * Fintype.card ι by linarith, abs_mul, abs_of_pos pos]
  exact mul_le_mul_iff_of_pos_right pos

/-- Equation (2.1) for a binary code. -/
theorem BiasAtMost.flat_rows [Nonempty ι] (h : BiasAtMost A β) (hβ : 0 ≤ β) : Flat F2 β (law fun i => A i) := by
  refine SmallBias.flat ⟨law fun i => A i, fun c hc => ?_, fun x => by linarith [(law fun i => A i).mass_nonneg x]⟩ hβ
  obtain ⟨x, hx⟩ := c.exists_eq_dotProduct
  have := biasAtMost_iff_pr.1 h x fun zero => hc (LinearMap.ext fun v => by simp [hx, zero])
  norm_num [bias, hx]
  exact this

/-- Distinct codewords of a balanced code differ in at least `3/8` of the positions. -/
theorem Balanced.le_hammingDist (h : Balanced A) (two : 2 ≤ k₀) {x x' : Str k₀} (ne : x ≠ x') :
    3 / 8 * (Fintype.card ι : ℝ) ≤ hammingDist (A *ᵥ x) (A *ᵥ x') := by
  have bias := (le_abs_self _).trans (h (x - x') (sub_ne_zero.2 ne))
  have total : (#{i | (A *ᵥ (x - x')) i = 0} : ℝ) + hammingNorm (A *ᵥ (x - x')) = Fintype.card ι := by
    exact_mod_cast card_zero_add_hammingNorm (A *ᵥ (x - x'))
  have : 1 / (k₀ : ℝ) ^ 2 * Fintype.card ι ≤ 1 / 2 ^ 2 * Fintype.card ι := by
    gcongr
    exact_mod_cast two
  rw [card_ones_eq_hammingNorm] at bias
  rw [hammingDist_eq_hammingNorm_sub, ← mulVec_sub]
  linarith

/-- **Lemma 3.2(a).** Up to `k₀ - k` random rows of a balanced code are almost surely linearly independent. -/
theorem Balanced.pr_dependent_rows_le [Nonempty ι] (h : Balanced A) {k : ℕ} (room : n + k ≤ k₀) :
    (unif (Fin n → ι)).pr (fun J => ¬LinearIndependent F2 fun j => A (J j)) ≤ 2 * (1 / 2 ^ k + n / (k₀ : ℝ) ^ 2) := by
  have := (h.flat_rows (by positivity)).pr_dependent_le (ι := Fin n) (by positivity) ⊥ (room := k)
    (by simpa [codim] using room)
  rw [Law.iid, ← law_pi_eq_pi, pr_law] at this
  refine ((Law.pr_mono _ fun J dependent full => dependent ?_).trans this).trans_eq (by simp [div_eq_mul_inv])
  rw [bot_sup_eq, finrank_bot, zero_add] at full
  exact linearIndependent_iff_card_eq_finrank_span.2 full.symm

/-- Hoeffding's inequality for each codeword, and a union bound. -/
theorem pr_not_balanced_le (pos : 0 < k₀) (long : 2 * k₀ ^ 5 ≤ L) :
    (unif (Matrix (Fin L) (Fin k₀) F2)).pr (fun A => ¬Balanced A) ≤ 2 ^ k₀ * (2 * exp (-k₀)) := by
  have : NeZero L := ⟨by have := Nat.pow_pos (n := 5) pos; omega⟩
  have k₀_pos : (0 : ℝ) < k₀ := Nat.cast_pos.2 pos
  have one (x : Str k₀) : (unif (Fin L → Str k₀)).pr
      (fun A => x ≠ 0 ∧ 1 / (k₀ : ℝ) ^ 2 < |2 * (unif (Fin L)).pr (fun i => A i ⬝ᵥ x = 0) - 1|) ≤ 2 * exp (-k₀) := by
    by_cases zero : x = 0
    · exact (Law.pr_eq_zero _ fun _ h => h.1 zero).trans_le (by positivity)
    have half : (unif (Str k₀)).pr (· ⬝ᵥ x = 0) = 1 / 2 := by simpa using pr_eq_of_unif (law_dotProduct_left zero) 0
    refine (Law.pr_mono _ fun A far => ?_).trans ((hoeffding_unif_frequency (ι := Fin L) (· ⬝ᵥ x = 0)
      (ε := 1 / (k₀ : ℝ) ^ 2 / 2) (by positivity)).trans ?_)
    · rw [half, ← pr_unif]
      rcases lt_abs.1 far.2 with h | h
      · exact le_abs.2 (.inl (by linarith))
      · exact le_abs.2 (.inr (by linarith))
    · gcongr
      calc (k₀ : ℝ) = 2 * (2 * k₀ ^ 5) * (1 / (k₀ : ℝ) ^ 2 / 2) ^ 2 := by field_simp
        _ ≤ _ := by gcongr; rw [Fintype.card_fin]; exact_mod_cast long
  refine (Law.pr_mono (unif (Fin L → Str k₀)) fun A h => ?_).trans
    ((Law.pr_exists_le_card_mul_const _ one).trans_eq (by simp))
  by_contra none
  exact h (biasAtMost_iff_pr.2 fun x hx => not_lt.1 fun far => none ⟨x, hx, far⟩)

theorem eventually_pr_balanced {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k₀ in atTop, ∀ L, 2 * k₀ ^ 5 ≤ L → 1 - ε < (unif (Matrix (Fin L) (Fin k₀) F2)).pr Balanced := by
  have ratio : 2 / exp 1 < 1 := (div_lt_one (exp_pos 1)).2 (by linarith [add_one_lt_exp one_ne_zero])
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ratio).eventually (gt_mem_nhds (half_pos hε)),
    eventually_gt_atTop 0] with k₀ small pos L long
  have := pr_not_balanced_le pos long
  rw [div_pow, ← exp_nat_mul, mul_one, div_eq_mul_inv, ← Real.exp_neg] at small
  rw [Law.pr_not] at this
  linarith

/-- Almost all codes of length `2 k₀⁵` are balanced. -/
theorem mostCodesAreBalanced : MostCodesAreBalanced := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => .of_forall fun _ => (Law.pr_le_one _ _).trans_lt ha⟩
  filter_upwards [eventually_pr_balanced (sub_pos.2 ha)] with k₀ h
  linarith [h _ le_rfl]

/-- The hypotheses of Theorem 1.1 can be met: for every `n`, in every large dimension, some balanced code has `n`
positions with linearly independent rows. -/
theorem exists_balanced_independent (n : ℕ) :
    ∀ᶠ k₀ in atTop, ∃ (A : Matrix (Fin (2 * k₀ ^ 5)) (Fin k₀) F2) (J : Fin n → Fin (2 * k₀ ^ 5)),
      Balanced A ∧ LinearIndependent F2 fun j => A (J j) := by
  filter_upwards [eventually_pr_balanced one_pos, eventually_ge_atTop (n + 3),
    (by growth : ∀ᶠ k₀ : ℕ in atTop, n / (k₀ : ℝ) ^ 2 ≤ 1 / 8)] with k₀ most room small
  have : NeZero (2 * k₀ ^ 5) := ⟨by have := Nat.pow_pos (n := 5) (by omega : 0 < k₀); omega⟩
  obtain ⟨A, hA⟩ := Law.exists_of_pr_pos _ ((sub_self 1).symm.trans_lt (most _ le_rfl))
  obtain ⟨J, -, hJ⟩ := Law.exists_not_of_pr_lt_one _ ((hA.pr_dependent_rows_le room).trans_lt (by linarith))
  exact ⟨A, J, hA, not_not.1 hJ⟩

end RandomShortening
