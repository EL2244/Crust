import CoinFlipping.Teams.SpectralSample
import Shared.LinearAlgebra.Estimates

/-!
# The spectral sample holds few surprises (Section 8.1)

Reveal the spectral sample one player at a time, and list each player whose conditional probability is at least `τ`.
Any `j` given players are all surprises with probability at most `τ ^ j`. By Lemma 7.1 only a few `j`-tuples need to be
considered, so by a union bound there are typically fewer than `j` surprises.
-/

noncomputable section

namespace CoinFlipping

open Finset Real

variable {n j : ℕ}

namespace Prediction

/-! ## The list of a random set -/

variable (μ : Law (Finset (Fin n))) {τ : ℝ}

/-- The conditional probability that the set contains `i`, given its elements before `i`. -/
def chance (i : Fin n) (S : Finset (Fin n)) : ℝ := (μ.cond fun T => T.filter (· < i) = S.filter (· < i)).pr (i ∈ ·)

/-- The players whose conditional probability is at least `τ`. -/
def list (τ : ℝ) (S : Finset (Fin n)) : Finset (Fin n) := {i | τ ≤ chance μ i S}

theorem predictable_list (τ : ℝ) : Predictable (list μ τ) := fun i S T h => by
  have : S.filter (· < i) = T.filter (· < i) := by ext l; simpa using h l
  have same : chance μ i S = chance μ i T := by rw [chance, chance, this]
  simp [list, same]

/-- The defining property of a conditional probability, for an event `E` that is settled before `i`. -/
theorem pr_and_mem (i : Fin n) (E : Finset (Fin n) → Prop) [DecidablePred E] (past : ∀ S, E (S.filter (· < i)) ↔ E S) :
    (μ.pr fun S => E S ∧ i ∈ S) = μ.ex fun S => if E S then chance μ i S else 0 := by
  have := μ.ex_ex_cond (·.filter (· < i)) fun P S => if E P ∧ i ∈ S then 1 else 0
  simp only [Law.ex_map, past] at this
  rw [Law.pr_eq, ← this]
  exact μ.ex_congr fun S => by by_cases h : E S <;> simp [h, chance, Law.pr_eq]

/-- The list is short. -/
theorem ex_card_list_le (hτ : 0 < τ) : (μ.ex fun S => #(list μ τ S)) ≤ (μ.ex fun S => #S) / τ := by
  have size : (μ.ex fun S => #S) = ∑ i, μ.pr (i ∈ ·) := by simpa using μ.ex_card_filter univ fun i S => i ∈ S
  rw [size, sum_div]
  refine (μ.ex_card_filter univ fun i S => τ ≤ chance μ i S).trans_le (sum_le_sum fun i _ => ?_)
  have mean : μ.pr (i ∈ ·) = μ.ex (chance μ i) := by simpa using pr_and_mem μ i (fun _ => True) fun _ => Iff.rfl
  exact mean ▸ μ.pr_ge_le (fun _ => Law.pr_nonneg _ _) hτ

/-- Any `j` players are all surprises with probability at most `τ ^ j`. -/
theorem pr_surprises_le (hτ : 0 ≤ τ) (T : Finset (Fin n)) : (μ.pr fun S => T ⊆ S \ list μ τ S) ≤ τ ^ #T := by
  induction T using Finset.induction_on_max with
  | empty => simp
  | insert i T last ih =>
    have listed (S : Finset (Fin n)) {l} (hl : l ≤ i) : l ∈ list μ τ (S.filter (· < i)) ↔ l ∈ list μ τ S :=
      predictable_list μ τ l _ _ fun a ha => by simp [ha.trans_le hl]
    calc _ = μ.pr fun S => (T ⊆ S \ list μ τ S ∧ i ∉ list μ τ S) ∧ i ∈ S :=
          μ.pr_congr fun S => by rw [insert_subset_iff, mem_sdiff]; tauto
      _ = _ := pr_and_mem μ i (fun S => T ⊆ S \ list μ τ S ∧ i ∉ list μ τ S) fun S =>
          and_congr (forall₂_congr fun l hl => by simp [listed S (last l hl).le, last l hl]) (listed S le_rfl).not
      _ ≤ (μ.pr fun S => T ⊆ S \ list μ τ S) * τ := by
          rw [Law.pr_eq, ← Law.ex_mul_const]
          refine μ.ex_mono fun S => ?_
          by_cases h : T ⊆ S \ list μ τ S ∧ i ∉ list μ τ S
          · rw [ite_eq_left h, ite_eq_left h.1, one_mul]
            exact le_of_lt (by simpa [list] using h.2)
          · rw [ite_eq_right h]; split_ifs <;> simp [hτ]
      _ ≤ _ := by
          rw [card_insert_of_notMem fun h => lt_irrefl i (last i h), pow_succ]
          exact mul_le_mul_of_nonneg_right ih hτ

/-- The union bound over the tuples that weigh at least `a`. -/
theorem pr_heavy_surprises_le (hτ : 0 ≤ τ) (w : TupleWeights n j) {a : ℝ} (ha : 0 < a) :
    (μ.pr fun S => ∃ U, (a ≤ w.weight U ∧ U.Injective) ∧ univ.image U ⊆ S \ list μ τ S) ≤ τ ^ j / a := by
  have bound : 0 ≤ τ ^ j / a := by positivity
  refine (μ.pr_exists_le _).trans (le_trans ?_ (mul_le_of_le_one_right bound w.total))
  rw [mul_sum]
  refine sum_le_sum fun U _ => ?_
  by_cases h : a ≤ w.weight U ∧ U.Injective
  · refine ((μ.pr_mono fun _ => And.right).trans (pr_surprises_le μ hτ _)).trans ?_
    rw [card_image_of_injective _ h.2, card_univ, Fintype.card_fin]
    exact (div_mul_cancel₀ _ ha.ne').ge.trans (mul_le_mul_of_nonneg_left h.1 bound)
  · exact (μ.pr_eq_zero fun _ h' => h h'.1).trans_le (mul_nonneg bound (w.pos U).le)

/-- Every tuple in a typical set is heavy. -/
theorem heavy_of_typical (w : TupleWeights n j) {s : ℝ} (s0 : 0 < s) (lower : s ≤ j) (upper : j ≤ 2 * s)
    {S : Finset (Fin n)} (small : #S ≤ s ^ 2) (cheap : 2 ^ (-(3 * #S / j : ℝ)) * w.rarity S ≤ 5 ^ j * s ^ 2)
    {U : Fin j → Fin n} (hU : ∀ k, U k ∈ S) : exp (-(19 * j * s)) ≤ w.weight U := by
  have j0 : (0 : ℝ) < j := s0.trans_le lower
  have := (mul_le_mul_of_nonneg_left (w.le_rarity hU) (rpow_nonneg two_pos.le _)).trans cheap
  rw [rpow_def_of_pos two_pos, rpow_def_of_pos (w.pos U), ← exp_add, ← le_log_iff_exp_le (by positivity),
    log_mul (by positivity) (by positivity), log_pow 5,
    show log 2 * -(3 * #S / j : ℝ) + log (w.weight U) * -(3 * j : ℝ)⁻¹ =
      (-9 * (#S * log 2) - log (w.weight U)) / (3 * j) by field_simp; ring,
    div_le_iff₀ (by positivity)] at this
  have log_d : log (s ^ 2) ≤ s := (log_le_sqrt (sq_nonneg s)).trans_eq (sqrt_sq s0.le)
  have log_five : j * log 5 ≤ 2 * s * 1.62 := mul_le_mul upper (by numerical) (by numerical) (by linarith)
  have log_two : #S * log 2 ≤ j * s * 0.694 :=
    mul_le_mul (by linarith [mul_le_mul_of_nonneg_right lower s0.le]) (by numerical) (by numerical) (by positivity)
  rw [← le_log_iff_exp_le (w.pos U)]
  linarith [mul_le_mul_of_nonneg_left log_d j0.le, mul_le_mul_of_nonneg_left log_five j0.le, mul_pos j0 s0]

end Prediction

open Prediction in
/-- **Proposition 8.3.** A short list predicts all but a few elements of the spectral sample. -/
theorem exists_predictable_list {K δ : ℝ} (hK : 1 ≤ K) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 16) {f : (Fin n → Bool) → Bool}
    (hf : totalInfluence (unif _) f ≤ K) :
    ∃ C, Predictable C ∧ 1 - 4 * δ ≤ (spectralSample f).pr fun S =>
      (S \ C S).card ≤ 2 * √(K / δ) ∧ (C S).card ≤ K / δ * Real.exp (20 * √(K / δ)) := by
  have K0 : 0 < K := by linarith
  have square : √(K / δ) ^ 2 = K / δ := sq_sqrt (by positivity)
  have s1 : 1 ≤ √(K / δ) := one_le_sqrt.2 ((one_le_div hδ).2 (by linarith))
  generalize √(K / δ) = s at square s1 ⊢
  -- Take the weights of Lemma 7.1, for a power of two `j` between `s = √(K / δ)` and `2s`.
  obtain ⟨j, k, hj, lower, upper⟩ : ∃ j k : ℕ, j = 2 ^ k ∧ s ≤ j ∧ j ≤ 2 * s := by
    obtain ⟨k, below, above⟩ := exists_nat_pow_near s1 one_lt_two
    exact ⟨_, k + 1, rfl, by push_cast; exact above.le, by push_cast; rw [pow_succ]; linarith⟩
  obtain ⟨w, cost⟩ := exists_tuple_weights hj f
  have size := (ex_card_spectralSample f).trans_le hf
  replace cost := cost.trans (mul_le_mul_of_nonneg_left hf (by positivity))
  rw [TupleWeights.cost] at cost
  generalize spectralSample f = μ at size cost ⊢
  let τ := exp (-(20 * s))
  refine ⟨list μ τ, predictable_list μ τ, ?_⟩
  -- Four events have probability at most `δ` each, three of them by Markov's inequality.
  have markov {φ : Finset (Fin n) → ℝ} {c : ℝ} (hc : 0 < c) (hφ : ∀ S, 0 ≤ φ S) (mean : μ.ex φ ≤ c * K) :
      (μ.pr fun S => c * s ^ 2 < φ S) ≤ δ := by
    rw [square]
    refine (μ.pr_gt_le hφ (by positivity)).trans ((div_le_iff₀ (by positivity)).2 (mean.trans_eq (by field_simp)))
  have large := markov one_pos (fun S => Nat.cast_nonneg #S) (by rwa [one_mul])
  have long := markov (exp_pos (20 * s)) (fun S => Nat.cast_nonneg #(list μ τ S)) <|
    (ex_card_list_le μ (exp_pos _)).trans <| by
      rw [exp_neg, div_inv_eq_mul, mul_comm]; exact mul_le_mul_of_nonneg_left size (exp_pos _).le
  have costly := markov (by positivity) (fun S => mul_nonneg (rpow_nonneg two_pos.le _) (w.rarity_nonneg S)) cost
  have surprising := (pr_heavy_surprises_le μ (τ := τ) (exp_pos _).le w (exp_pos (-(19 * j * s)))).trans <| calc
    _ = (exp (j * s))⁻¹ := by rw [← exp_nat_mul, ← exp_sub, ← exp_neg]; congr 1; ring
    _ ≤ (K / δ)⁻¹ := inv_anti₀ (by positivity) <| by
      linarith [add_one_le_exp (j * s), mul_le_mul_of_nonneg_right lower (zero_le_one.trans s1)]
    _ ≤ δ := by rw [inv_div]; exact div_le_self hδ.le hK
  have bad := (μ.pr_or_le _ _).trans (add_le_add ((μ.pr_or_le _ _).trans (add_le_add large long))
    ((μ.pr_or_le _ _).trans (add_le_add costly surprising)))
  refine le_trans (by linarith) ((sub_le_sub_left bad 1).trans ?_)
  rw [← Law.pr_not]
  refine μ.pr_mono fun S typical => ?_
  simp only [not_or, not_lt, one_mul] at typical
  obtain ⟨⟨small, short⟩, cheap, none⟩ := typical
  -- Outside them, any `j` surprises would form a heavy tuple.
  refine ⟨le_of_not_gt fun many => ?_, by rwa [← square, mul_comm]⟩
  have enough : j ≤ #(S \ list μ τ S) := by exact_mod_cast upper.trans many.le
  have surprise := orderEmbOfCardLe_mem _ enough
  refine none ⟨orderEmbOfCardLe _ enough, ⟨?_, RelEmbedding.injective _⟩, image_subset_iff.2 fun k _ => surprise k⟩
  exact heavy_of_typical w (by linarith) lower upper small cheap fun k => (mem_sdiff.1 (surprise k)).1

end CoinFlipping
