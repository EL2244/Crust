import OptimalRounds.Sparse.Trails.ActiveColumns

/-!
# Markov chains with wide trails

Differences and masks pass through the cipher by Markov chains with the same three features. The matrix is doubly
stochastic, every possible step respects the branch number, and a step with `v` active columns has probability at most
`p ^ v`. Since the matrix is doubly stochastic, one wide round in every trail is enough to bound the probability of all
trails together. This gives Lemmas 12.4(b) and 13.5 for both chains at once, and for the inverse cipher by
transposition.
-/

noncomputable section

open Finset Matrix

namespace OptimalRounds.Sparse

variable {Pos Ω : Type} [Fintype Pos] [Fintype Ω] [DecidableEq Ω] {m a : ℕ}

/-- `Q` is the transition matrix of a chain with wide trails. A state `x` has the active words `active x`. -/
structure WideTrail (H : ColumnGraph Pos m a) (active : Ω → Finset Pos) (p : ℝ) (Q : Matrix Ω Ω ℝ) : Prop where
  p_nonneg : 0 ≤ p
  p_le_one : p ≤ 1
  stochastic : Q ∈ doublyStochastic ℝ Ω
  branches : ∀ x y, Q x y ≠ 0 → H.Branches (active x) (active y)
  le_pow : ∀ x y, Q x y ≤ p ^ #((active x).image H.input)

namespace WideTrail

variable {H : ColumnGraph Pos m a} {active : Ω → Finset Pos} {p : ℝ} {Q : Matrix Ω Ω ℝ}
  (chain : WideTrail H active p Q)
include chain

/-- The chain that runs backwards has wide trails too. -/
theorem transpose : WideTrail H.reverse active p Qᵀ where
  p_nonneg := chain.p_nonneg
  p_le_one := chain.p_le_one
  stochastic := transpose_mem_doublyStochastic_iff.2 chain.stochastic
  branches x y possible := (chain.branches y x possible).reverse
  le_pow x y := by
    by_cases impossible : Q y x = 0
    · exact impossible.trans_le (pow_nonneg chain.p_nonneg _)
    · exact (chain.le_pow y x).trans_eq (congrArg (p ^ #·) (chain.branches y x impossible).image_eq.symm)

/-- If `r` steps lead from `x` to `y` with probability above `p ^ (G + 1)`, then some trail from `x` has at most `G`
active columns in every round. -/
theorem exists_narrow_trail {G r : ℕ} {x y : Ω} (likely : p ^ (G + 1) < (Q ^ r) x y) :
    ∃ δ : ℕ → Ω, δ 0 = x ∧ ∀ i < r, Q (δ i) (δ (i + 1)) ≠ 0 ∧ #((active (δ i)).image H.input) ≤ G := by
  induction r generalizing x with
  | zero => exact ⟨fun _ => x, rfl, nofun⟩
  | succ r ih =>
    rw [pow_succ' Q, Matrix.mul_apply] at likely
    have remaining := pow_mem chain.stochastic r
    -- The first round is narrow, because the columns of the remaining power have sum 1.
    have narrow : #((active x).image H.input) ≤ G := by
      contrapose! likely
      have wide (z) : Q x z ≤ p ^ (G + 1) :=
        (chain.le_pow x z).trans (pow_le_pow_of_le_one chain.p_nonneg chain.p_le_one likely)
      calc ∑ z, Q x z * (Q ^ r) z y ≤ ∑ z, p ^ (G + 1) * (Q ^ r) z y :=
            sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (wide z) (nonneg_of_mem_doublyStochastic remaining)
        _ = p ^ (G + 1) := by rw [← Finset.mul_sum, sum_col_of_mem_doublyStochastic remaining, mul_one]
    -- Some possible first step leaves `y` as likely as before.
    obtain ⟨z, possible, still_likely⟩ : ∃ z, Q x z ≠ 0 ∧ p ^ (G + 1) < (Q ^ r) z y := by
      contrapose! likely
      calc ∑ z, Q x z * (Q ^ r) z y ≤ ∑ z, Q x z * p ^ (G + 1) := sum_le_sum fun z _ => by
            by_cases impossible : Q x z = 0
            · simp [impossible]
            · exact mul_le_mul_of_nonneg_left (likely z impossible) (nonneg_of_mem_doublyStochastic chain.stochastic)
        _ = p ^ (G + 1) := by rw [← Finset.sum_mul, sum_row_of_mem_doublyStochastic chain.stochastic, one_mul]
    obtain ⟨δ, rfl, trail⟩ := ih still_likely
    refine ⟨fun | 0 => x | i + 1 => δ i, rfl, fun i hi => ?_⟩
    obtain _ | i := i
    exacts [⟨possible, narrow⟩, trail i (by omega)]

variable {Γ G r : ℕ} (sparse : H.LocalSparsity Γ) (ha : 4 ≤ a) {x : Ω} (nonzero : (active x).Nonempty) (y : Ω)
include sparse ha nonzero

/-- A narrow trail would have to shrink below one column within `j` rounds, or else grow beyond `G` within `l` more. -/
theorem pow_apply_le {j l : ℕ} (small : 2 * Γ * G ≤ m) (rounds : j + l + 2 ≤ r)
    (shrink : 3 * (min G #(active x) : ℕ) < (3 / 2 : ℝ) ^ j) (grow : 3 * G < (3 / 2 : ℝ) ^ l) :
    (Q ^ r) x y ≤ p ^ (G + 1) := by
  by_contra! likely
  obtain ⟨δ, rfl, trail⟩ := chain.exists_narrow_trail likely
  obtain first | last := sparse.trail_grows (j := j) (l := l) ha (A := fun i => active (δ i)) nonzero
    (fun i hi => chain.branches _ _ (trail i (by omega)).1)
    (fun i hi => (Nat.mul_le_mul_left _ (trail i (by omega)).2).trans small)
  · refine shrink.not_ge (first.trans ?_)
    gcongr 3 * (?_ : ℕ)
    exact le_min (trail 0 (by omega)).2 card_image_le
  · refine grow.not_ge (last.trans ?_)
    gcongr 3 * (?_ : ℕ)
    exact (trail _ (by omega)).2

/-- **Lemma 12.4(b).** After `O(log m)` steps, every transition probability is below `p ^ (m / (2 Γ))`. -/
theorem pow_apply_le_of_log (rounds : 4 * Nat.log 2 m + 12 ≤ r) : (Q ^ r) x y ≤ p ^ (m / (2 * Γ) + 1) := by
  have grow : 3 * (m / (2 * Γ) : ℕ) < (3 / 2 : ℝ) ^ (3 + 2 * (Nat.log 2 m + 1)) := by
    have below : ((m / (2 * Γ) : ℕ) : ℝ) < 2 ^ (Nat.log 2 m + 1) := by
      exact_mod_cast (Nat.div_le_self _ _).trans_lt (Nat.lt_pow_succ_log_self one_lt_two m)
    calc 3 * ((m / (2 * Γ) : ℕ) : ℝ) < 3 * 2 ^ (Nat.log 2 m + 1) := by linarith
      _ ≤ (3 / 2) ^ 3 * ((3 / 2) ^ 2) ^ (Nat.log 2 m + 1) := by gcongr ?_ * ?_ ^ _ <;> norm_num
      _ = _ := by rw [← pow_mul, ← pow_add]
  refine chain.pow_apply_le sparse ha nonzero y (Nat.mul_div_le _ _) (by omega) (lt_of_le_of_lt ?_ grow) grow
  gcongr 3 * (?_ : ℕ)
  exact min_le_left _ _

/-- **Lemma 13.5.** From a state with at most eight active words, the transition probabilities of `r` steps are
exponentially small in `(3 / 2) ^ r`, as long as this number is small compared with `m`. -/
theorem pow_apply_le_of_low_weight (light : #(active x) ≤ 8) (small : 2 * Γ * G ≤ m)
    (rounds : 200 * G ≤ (3 / 2 : ℝ) ^ r) : (Q ^ r) x y ≤ p ^ G := by
  obtain _ | G := G
  · exact (le_one_of_mem_doublyStochastic (pow_mem chain.stochastic r)).trans_eq (pow_zero p).symm
  have nonneg : (0 : ℝ) ≤ G := G.cast_nonneg
  push_cast at rounds
  obtain ⟨l, rfl⟩ : ∃ l, r = 10 + l := Nat.exists_eq_add_of_le <| by
    by_contra! few
    have : (3 / 2 : ℝ) ^ r ≤ (3 / 2) ^ 10 := pow_le_pow_right₀ (by norm_num) few.le
    linarith
  rw [pow_add] at rounds
  refine chain.pow_apply_le sparse ha nonzero y (j := 8) (l := l) (by linarith [Nat.zero_le Γ]) (by omega) ?_
    (by linarith)
  have : ((min G #(active x) : ℕ) : ℝ) ≤ 8 := by exact_mod_cast (min_le_right _ _).trans light
  linarith

end WideTrail

end OptimalRounds.Sparse
