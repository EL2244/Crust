import RandomLinearCodes.Potential.Guessing

/-!
# The potential in one position (Definition 3.4, Lemmas 3.5 and 3.6)

The potential of a split is the gain from its coincidences, net of the cost of the guesses. It is defined without
reference to a received word. It is small on average over the column, because representatives are affinely independent.
Its product over the tree is large when the list has many coincidences, because guessing is cheap.
-/

noncomputable section

open Finset

namespace RandomLinearCodes

variable {F : Type} [Field F] {k : ℕ} {gain : ℝ}

namespace FlagPartition

variable (P : FlagPartition F k)

/-- **Definition 3.4.** The potential `W_P(g)`. Each coincidence gains the factor `gain`, which is the paper's `λ`. -/
def potential (gain : ℝ) (g : Fin k → F) : ℝ :=
  1 + ∑ M : Finset (Fin (P.dim + 1)) with 2 ≤ #M, gain ^ (#M - 1) * P.guess.pr fun x => SameSymbol x M g

theorem one_le_potential (hgain : 0 ≤ gain) (g : Fin k → F) : 1 ≤ P.potential gain g :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hgain _) (Law.pr_nonneg _ _))

/-! ## The potential is small on average -/

variable [Fintype F]

/-- Over a random column, the guessed representatives of `s + 1` parts have the same symbol with probability `q⁻ˢ`. -/
theorem ex_pr_sameSymbol {M : Finset (Fin (P.dim + 1))} (hM : M.Nonempty) :
    ((unif (Fin k → F)).ex fun g => P.guess.pr fun x => SameSymbol x M g) = 1 / (Fintype.card F : ℝ) ^ (#M - 1) :=
  calc _ = P.guess.ex fun x => (unif (Fin k → F)).pr (SameSymbol x M) := Law.ex_comm _ _ _
    _ = _ := by rw [P.guess.ex_congr_support fun x hx => pr_sameSymbol (P.affineIndependent_guess hx) hM, Law.ex_const]

/-- The mean of the potential depends only on the dimension and on `t = λ / q`. -/
theorem ex_potential (t : ℝ) : (unif (Fin k → F)).ex (P.potential (t * Fintype.card F)) =
    1 + ∑ s ∈ range P.dim, (P.dim + 1).choose (s + 2) * t ^ (s + 1) := by
  have hq : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  unfold potential
  rw [Law.ex_add, Law.ex_const, Law.ex_sum]
  congr 1
  calc _ = ∑ M : Finset (Fin (P.dim + 1)) with 2 ≤ #M, t ^ (#M - 1) := sum_congr rfl fun M hM => by
        rw [Law.ex_const_mul, P.ex_pr_sameSymbol (card_pos.1 (two_pos.trans_le (mem_filter.1 hM).2)), mul_pow,
          mul_one_div, mul_div_cancel_right₀ _ (pow_ne_zero _ hq)]
    _ = _ := by
        rw [sum_filter, ← powerset_univ, sum_powerset_apply_card fun m => if 2 ≤ m then t ^ (m - 1) else 0, card_univ,
          Fintype.card_fin, sum_range_succ', sum_range_succ']
        simp

/-- **Lemma 3.5(a).** With `λ = q`, the mean is `2^(r+1) - r - 1 ≤ 2.29^r`. -/
theorem ex_potential_le : (unif (Fin k → F)).ex (P.potential (Fintype.card F)) ≤ 2.29 ^ P.dim := by
  rw [← one_mul (Fintype.card F : ℝ), ex_potential]
  generalize P.dim = r
  have terms : 1 + ∑ s ∈ range r, ((r + 1).choose (s + 2) : ℝ) = 2 * 2 ^ r - r - 1 := by
    have h := congrArg (Nat.cast (R := ℝ)) (Nat.sum_range_choose (r + 1))
    rw [sum_range_succ', sum_range_succ', Nat.choose_one_right, Nat.choose_zero_right] at h
    push_cast at h
    linear_combination h
  simp only [one_pow, mul_one, terms]
  obtain small | large := lt_or_ge r 6
  · interval_cases r <;> norm_num
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le large
    have : (2 : ℝ) * 2 ^ 6 * 2 ^ d ≤ 2.29 ^ 6 * 2.29 ^ d :=
      mul_le_mul (by norm_num) (pow_le_pow_left₀ zero_le_two (by norm_num) d) (by positivity) (by norm_num)
    rw [pow_add, pow_add]
    linarith [(6 + d).cast_nonneg (α := ℝ)]

/-- **Lemma 3.5(b).** With `λ = θ² q`, the mean is at most `(1 + θ)^(2r)`, by comparison with the even terms of that power. -/
theorem ex_potential_le_binomial {θ : ℝ} (hθ : 0 ≤ θ) :
    (unif (Fin k → F)).ex (P.potential (θ ^ 2 * Fintype.card F)) ≤ ((1 + θ) ^ 2) ^ P.dim := by
  rw [ex_potential]
  generalize P.dim = r
  let term (u : ℕ) : ℝ := (2 * r).choose u * θ ^ u
  have vandermonde (s : ℕ) (hs : s < r) : (r + 1).choose (s + 2) ≤ (2 * r).choose (2 * (s + 1)) :=
    calc _ ≤ (r + 1).choose (s + 2) * (r - 1).choose s := Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega))
      _ ≤ _ := (Nat.choose_mul_choose_le_add_choose _ _ _ _).trans_eq (congrArg₂ Nat.choose (by omega) (by omega))
  calc _ ≤ 1 + ∑ s ∈ range r, term (2 * (s + 1)) := add_le_add le_rfl <| sum_le_sum fun s hs => by
        rw [← pow_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (vandermonde s (mem_range.1 hs))) (pow_nonneg hθ _)
    _ = ∑ u ∈ (range (r + 1)).image (2 * ·), term u := by
        rw [sum_image (mul_right_injective₀ two_ne_zero).injOn, sum_range_succ', add_comm]
        simp [term]
    _ ≤ _ := (Nat.sum_choose_mul_pow_le_one_add_pow hθ _ _).trans_eq (pow_mul _ _ _)

end FlagPartition

/-! ## Coincidences make the product large -/

variable [DecidableEq F]

/-- Whatever the received symbol `z`, one term of the potential covers the coincidences of the split, times the
probability that its guesses are right. -/
theorem FlagPartition.le_potential (P : FlagPartition F k) (hgain : 0 ≤ gain) (g : Fin k → F) (z : F) :
    gain ^ P.coincidencesBetween (· ⬝ᵥ g = z) * P.guessChance (· ⬝ᵥ g = z) ≤ P.potential gain g := by
  unfold guessChance
  split_ifs with h
  · simpa [h] using P.one_le_potential hgain g
  · let term (M : Finset (Fin (P.dim + 1))) : ℝ := gain ^ (#M - 1) * P.guess.pr fun x => SameSymbol x M g
    calc _ ≤ term (P.agreeingParts (· ⬝ᵥ g = z)) :=
          mul_le_mul_of_nonneg_left (Law.pr_mono _ fun x hx => ⟨z, hx⟩) (pow_nonneg hgain _)
      _ ≤ ∑ M with 2 ≤ #M, term M :=
          single_le_sum (f := term) (fun _ _ => mul_nonneg (pow_nonneg hgain _) (Law.pr_nonneg _ _))
            (mem_filter.2 ⟨mem_univ _, Nat.lt_of_sub_ne_zero h⟩)
      _ ≤ P.potential gain g := le_add_of_nonneg_left zero_le_one

/-- **Lemma 3.6.** If `a` of the `m` messages have the symbol `z`, the product of the potentials over the tree is at least
`λ^(a-1) / C(m - 1, a - 1)²`. -/
theorem le_prod_potential [Splitting F k] (hgain : 0 ≤ gain) (g : Fin k → F) (z : F) (S : Finset (Fin k → F)) :
    gain ^ coincidences (· ⬝ᵥ g = z) S / (placements (· ⬝ᵥ g = z) S : ℝ) ^ 2 ≤ ∏ P ∈ tree S, P.potential gain g :=
  calc _ ≤ gain ^ coincidences (· ⬝ᵥ g = z) S * ∏ P ∈ tree S, P.guessChance (· ⬝ᵥ g = z) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (guessing_is_cheap _ S) (pow_nonneg hgain _)
    _ = ∏ P ∈ tree S, gain ^ P.coincidencesBetween (· ⬝ᵥ g = z) * P.guessChance (· ⬝ᵥ g = z) := by
        rw [prod_mul_distrib, prod_pow_eq_pow_sum, sum_coincidencesBetween]
    _ ≤ ∏ P ∈ tree S, P.potential gain g :=
        prod_le_prod₀ (fun P _ => mul_nonneg (pow_nonneg hgain _) (P.guessChance_nonneg _))
          fun P _ => P.le_potential hgain g z

end RandomLinearCodes
