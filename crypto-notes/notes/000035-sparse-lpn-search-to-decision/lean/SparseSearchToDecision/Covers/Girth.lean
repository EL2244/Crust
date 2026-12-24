import Shared.LinearAlgebra.Binomial
import SparseSearchToDecision.Background.Powers
import SparseSearchToDecision.Covers.Closed

/-!
# Small covers are rare (Lemma 4.4)

A cover is a closed family, so Lemma 4.3 and a union bound give the expected number of covers of each size. These
numbers decrease geometrically.
-/

noncomputable section
namespace SparseSearchToDecision
open Complexity Cryptography Filter Finset Function

variable {ι : Type} {n m k t i j w : ℕ} {A : ι → Tuple n k}

/-- Some cover has at least `j` and at most `w` tuples. -/
def HasCover (t j w : ℕ) (A : ι → Tuple n k) : Prop := ∃ I, IsCover t A I ∧ j ≤ #I ∧ #I ≤ w

theorem not_girthAbove_iff : ¬GirthAbove t w A ↔ HasCover t 1 w A := by
  simp only [GirthAbove, not_forall, not_lt, exists_prop]
  exact exists_congr fun I => and_congr_right fun cover => (and_iff_right (card_pos.2 cover.1)).symm

theorem pr_hasCover_le_add (μ : Law (ι → Tuple n k)) (i : ℕ) :
    μ.pr (HasCover t j w) ≤ μ.pr (HasCover t j i) + μ.pr (HasCover t (i + 1) w) :=
  μ.pr_le_add fun _ ⟨I, cover, lower, upper⟩ =>
    (le_or_gt #I i).imp (fun le => ⟨I, cover, lower, le⟩) fun gt => ⟨I, cover, gt, upper⟩

/-! ## The rate of decrease -/

/-- A constant that depends only on `k` and `t`. -/
def coverConstant (k t : ℕ) : ℝ := (2 * Real.exp 1) ^ 2 * 4 ^ (k + 1) * k ^ t

theorem coverConstant_nonneg (k t : ℕ) : 0 ≤ coverConstant k t := by unfold coverConstant; positivity

/-- The paper's `ζ`, up to a constant factor: it is `O(m w ^ (t / 2 - 1) / n ^ (t / 2))`. -/
def coverRate (k t n m w : ℕ) : ℝ := √(coverConstant k t * w ^ (t - 2) * (m ^ 2 / n ^ t))

theorem coverRate_nonneg (k t n m w : ℕ) : 0 ≤ coverRate k t n m w := Real.sqrt_nonneg _

theorem coverRate_sq (k t n m w : ℕ) : coverRate k t n m w ^ 2 = coverConstant k t * w ^ (t - 2) * (m ^ 2 / n ^ t) :=
  Real.sq_sqrt (by have := coverConstant_nonneg k t; positivity)

/-- The exponent of `ζ`, for `m = n ^ σ` and `w ≤ n ^ (δ + o(1))`. -/
theorem coverRate_le_rpow (k : ℕ) (two : 2 ≤ t) (σ a : ℝ) {δ : ℝ} {w : ℕ → ℕ} (short : Shared.ExponentAtMost w δ)
    (lt : (t - 2) * δ + (2 * σ - t) < 2 * a) :
    ∀ᶠ n : ℕ in atTop, coverRate k t n (power n σ) (w n) ≤ (n : ℝ) ^ a := by
  obtain ⟨b, above, below⟩ := _root_.exists_between (lt_sub_iff_add_lt.2 lt)
  have total : ∀ᶠ n : ℕ in atTop, coverConstant k t * (n : ℝ) ^ b * (n : ℝ) ^ (2 * σ - t) ≤ ((n : ℝ) ^ a) ^ 2 := by
    generalize coverConstant k t = C
    growth
  have nonneg := coverConstant_nonneg k t
  filter_upwards [(short.pow (t - 2)).eventually_le (β := b) (by simpa [two] using above), total, eventually_gt_atTop 0]
    with n girth total pos
  have pairs := power_sq_div_le pos σ t
  rw [Nat.cast_pow] at girth
  exact Real.sqrt_le_iff.2 ⟨by positivity, le_trans (by gcongr) total⟩

/-- So `ζ` tends to zero if `δ < (t - 2σ) / (t - 2)`. -/
theorem coverRate_le_const (k : ℕ) (two : 2 ≤ t) {σ δ ε : ℝ} {w : ℕ → ℕ} (short : Shared.ExponentAtMost w δ)
    (small : (t - 2) * δ < t - 2 * σ) (pos : 0 < ε) : ∀ᶠ n : ℕ in atTop, coverRate k t n (power n σ) (w n) ≤ ε := by
  obtain ⟨a, above, neg⟩ := _root_.exists_between (by linarith : ((t - 2) * δ + (2 * σ - t)) / 2 < 0)
  have vanishes : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ a ≤ ε := by growth
  filter_upwards [coverRate_le_rpow k two σ a short (by linarith), vanishes] with n using le_trans

/-! ## The union bound -/

variable [NeZero n] (model : Positions)

/-- A cover with exactly `i` tuples occurs with probability at most `(ζ / 2) ^ i`, by a union bound. -/
theorem pr_cover_of_size_le (two : 2 ≤ t) (large : 2 * k ^ 2 ≤ n) (le : i ≤ w) :
    (model.hypergraph n m k).pr (HasCover t i i) ≤ (coverRate k t n m w / 2) ^ i := by
  obtain rfl | pos := i.eq_zero_or_pos
  · simpa using Law.pr_le_one _ _
  have q_nonneg := closedBound_nonneg k t n (k * i)
  have rate : 2 * (Real.exp 1 * m / i * closedBound k t n (k * i)) ≤ coverRate k t n m w := by
    have i_pos : (0 : ℝ) < i := Nat.cast_pos.2 pos
    have n_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
    have constant_nonneg := coverConstant_nonneg k t
    refine Real.le_sqrt_of_sq_le ?_
    calc _ = coverConstant k t * i ^ (t - 2) * (m ^ 2 / n ^ t) := by
          rw [mul_pow, mul_pow, closedBound_sq, coverConstant, Nat.cast_mul, mul_pow (k : ℝ),
            ← pow_sub_mul_pow (i : ℝ) two]
          field_simp
      _ ≤ coverConstant k t * w ^ (t - 2) * (m ^ 2 / n ^ t) := by gcongr
  rw [model.hypergraph_eq]
  calc _ ≤ ((model.tuple n k).iid (Fin m)).pr fun A => ∃ I ∈ powersetCard i univ, ClosedOver t ∅ A I :=
        Law.pr_mono _ fun A ⟨I, ⟨_, marked, many, even⟩, lower, upper⟩ =>
          ⟨I, mem_powersetCard.2 ⟨subset_univ I, upper.antisymm lower⟩, marked, many,
            fun v _ once => Nat.not_even_one (once ▸ even v)⟩
    _ ≤ #(powersetCard i (univ : Finset (Fin m))) * closedBound k t n (k * i) ^ i :=
        Law.pr_exists_mem_le_card_mul _ _ fun I hI => by
          obtain rfl := (mem_powersetCard.1 hI).2
          exact pr_closedOver_le model large t (by simp)
    _ ≤ (Real.exp 1 * m / i * closedBound k t n (k * i)) ^ i := by
        rw [card_powersetCard, card_univ, Fintype.card_fin, mul_pow]
        exact mul_le_mul_of_nonneg_right (Nat.choose_le_exp_mul_div_pow m i) (pow_nonneg q_nonneg i)
    _ ≤ (coverRate k t n m w / 2) ^ i := pow_le_pow_left₀ (by positivity) (by linarith) i

/-- **Lemma 4.4.** A cover with between `j` and `w` tuples occurs with probability at most `ζ ^ j`. -/
theorem pr_hasCover_le (two : 2 ≤ t) (large : 2 * k ^ 2 ≤ n) (j w : ℕ) :
    (model.hypergraph n m k).pr (HasCover t j w) ≤ coverRate k t n m w ^ j := by
  have nonneg := coverRate_nonneg k t n m w
  have each (i : ℕ) := pr_cover_of_size_le (m := m) (i := i) (w := w) model two large
  generalize coverRate k t n m w = ζ at nonneg each
  obtain trivial | small := le_total 1 ζ
  · exact (Law.pr_le_one _ _).trans (one_le_pow₀ trivial)
  have geometric (d j : ℕ) (reach : w < j + d) : (model.hypergraph n m k).pr (HasCover t j w) ≤ 2 * (ζ / 2) ^ j := by
    induction d generalizing j with
    | zero =>
      rw [Law.pr_eq_zero _ fun A ⟨I, _, lower, upper⟩ => by omega]
      positivity
    | succ d ih =>
      obtain beyond | within := lt_or_ge w j
      · exact ih j (by omega)
      calc _ ≤ (ζ / 2) ^ j + 2 * (ζ / 2) ^ (j + 1) :=
            (pr_hasCover_le_add _ j).trans (add_le_add (each j within) (ih (j + 1) (by omega)))
        _ = (1 + ζ) * (ζ / 2) ^ j := by rw [pow_succ]; ring
        _ ≤ 2 * (ζ / 2) ^ j := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  obtain rfl | pos := j.eq_zero_or_pos
  · simpa using Law.pr_le_one _ _
  calc _ ≤ 2 * (ζ / 2) ^ j := geometric (w + 1) j (by omega)
    _ ≤ 2 ^ j * (ζ / 2) ^ j := mul_le_mul_of_nonneg_right (le_self_pow₀ one_le_two pos.ne') (by positivity)
    _ = ζ ^ j := by rw [← mul_pow, mul_div_cancel₀ ζ two_ne_zero]

theorem le_pr_girthAbove (two : 2 ≤ t) (large : 2 * k ^ 2 ≤ n) (w : ℕ) :
    1 - coverRate k t n m w ≤ (model.hypergraph n m k).pr (GirthAbove t w) := by
  have rare := pr_hasCover_le (m := m) model two large 1 w
  rw [← Law.pr_congr _ fun _ => not_girthAbove_iff, Law.pr_not, pow_one] at rare
  linarith

end SparseSearchToDecision
