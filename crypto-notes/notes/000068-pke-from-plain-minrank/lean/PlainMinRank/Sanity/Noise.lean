import PlainMinRank.Attackers.Matrices
import PlainMinRank.Scheme.Hybrids
import Shared.Algebra.Counting.RandomMatrix
import Shared.LinearAlgebra.GrowthTactic
import Shared.LinearAlgebra.Rank

/-!
# The noise may be drawn uniformly among the matrices of low rank

Chatterjee, Mu and Vasudevan draw the noise uniformly among the matrices of rank at most `r` (their Definition 3.1). A product
of two uniform factors is close to that: a matrix of rank `r` has one factorization for each invertible `r × r` matrix, and a
matrix of lower rank has at least as many.
-/

noncomputable section
namespace PlainMinRank.Sanity
open Complexity Cryptography Filter Matrix

/-- MinRank with noise that is uniform among the matrices of rank at most `r`. -/
def minRankInBall (m b K r : ℕ) : Law ((Fin K → Mat m b) × Mat m b) := do
  let A ← unif (Fin K → Mat m b)
  let s ← unif (Str K)
  let E ← (unif (Mat m b)).cond (·.rank ≤ r)
  return (A, codeword A s + E)

variable {m b r : ℕ}

/-- The factorizations that an invertible matrix makes from a given one. -/
def refactor (L : Mat m r) (R : Mat r b) (G : (Mat r r)ˣ) : {f : Mat m r × Mat r b // f.1 * f.2 = L * R} :=
  ⟨(L * G.val, G⁻¹.val * R), by rw [Matrix.mul_assoc, ← Matrix.mul_assoc G.val, G.mul_inv, Matrix.one_mul]⟩

theorem many_factorizations (fits : r ≤ m) {E : Mat m b} (low : E.rank ≤ r) :
    Nat.card (Mat r r)ˣ ≤ Nat.card {f : Mat m r × Mat r b // f.1 * f.2 = E} := by
  obtain ⟨U, le, dim⟩ := Submodule.exists_ge_finrank_eq (LinearMap.range E.mulVecLin) low (by simpa using fits)
  obtain ⟨v, independent, span⟩ := U.exists_linearIndependent_span_eq dim
  let L : Mat m r := (of v)ᵀ
  obtain ⟨R, rfl⟩ := (range_mulVecLin_le_iff (A := L)).1 (le.trans_eq (span.symm.trans L.range_mulVecLin.symm))
  obtain ⟨L', inverse⟩ := rank_eq_card_width_iff_exists_left_inverse.1
    ((rank_eq_card_width_iff_linearIndependent (A := L)).2 independent)
  refine Nat.card_le_card_of_injective (refactor L R) fun G G' same => Units.ext ?_
  simpa only [refactor, ← Matrix.mul_assoc, inverse, Matrix.one_mul] using congrArg (L' * ·.1.1) same

theorem few_factorizations {E : Mat m b} (full : E.rank = r) :
    Nat.card {f : Mat m r × Mat r b // f.1 * f.2 = E} ≤ Nat.card (Mat r r)ˣ := by
  obtain ⟨L, R, rfl, hL, -⟩ := exists_rank_factorization full
  obtain ⟨L', inverse⟩ := rank_eq_card_width_iff_exists_left_inverse.1 (hL.trans (Fintype.card_fin r).symm)
  refine Nat.card_le_card_of_surjective (refactor L R) fun ⟨⟨L₁, R₁⟩, eq⟩ => ?_
  dsimp only at eq
  have columns {L : Mat m r} {R : Mat r b} (h : (L * R).rank = r) :
      LinearMap.range (L * R).mulVecLin = LinearMap.range L.mulVecLin :=
    Submodule.eq_of_le_of_finrank_le (range_mulVecLin_mul_le L R) (L.rank_le_width.trans h.ge)
  obtain ⟨G, rfl⟩ := range_mulVecLin_le_iff.1 ((columns (eq ▸ full)).symm.trans (eq ▸ columns full)).le
  obtain ⟨G, rfl⟩ : IsUnit G := rank_eq_card_iff_isUnit.1 <| G.rank_le_card_width.antisymm <| by
    rw [← eq] at full
    exact (Fintype.card_fin r).trans_le (full.ge.trans ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)))
  have : R = G.val * R₁ := by simpa only [← Matrix.mul_assoc, inverse, Matrix.one_mul] using congrArg (L' * ·) eq.symm
  exact ⟨G, Subtype.ext (Prod.ext rfl (by simp only [refactor, this, ← Matrix.mul_assoc, G.inv_mul, Matrix.one_mul]))⟩

/-- The product of two uniform factors is close to uniform among the matrices of rank at most `r`. -/
theorem product_close_to_ball (fits : r ≤ m) :
    Close (2 ^ r / 2 ^ m + 2 ^ r / 2 ^ b) (law fun f : Mat m r × Mat r b => f.1 * f.2) ((unif (Mat m b)).cond (·.rank ≤ r)) := by
  classical
  let μ := law fun f : Mat m r × Mat r b => f.1 * f.2
  let c : ℝ := Nat.card (Mat r r)ˣ / Nat.card (Mat m r × Mat r b)
  let ball := Finset.univ.filter fun E : Mat m b => E.rank ≤ r
  have nonempty : ball.Nonempty := ⟨0, by simp [ball]⟩
  have pos : (0 : ℝ) < ball.card := Nat.cast_pos.2 nonempty.card_pos
  have mass (E) : μ.mass E = Nat.card {f : Mat m r × Mat r b // f.1 * f.2 = E} / Nat.card (Mat m r × Mat r b) := pr_unif' _
  have deficient : μ.pr (¬·.rank = r) ≤ 2 ^ r / 2 ^ m + 2 ^ r / 2 ^ b := by
    refine ((unif (Mat m r × Mat r b)).pr_le_add (F := fun f => f.1.rank ≠ Fintype.card (Fin r))
      (G := fun f => f.2.rank ≠ Fintype.card (Fin r)) fun f h => ?_).trans (add_le_add ?_ ?_)
    · by_contra! full
      exact h ((rank_mul_eq_left_of_rank_eq _ full.2).trans (full.1.trans (Fintype.card_fin r)))
    · simpa using (pr_unif_fst fun L : Mat m r => L.rank ≠ Fintype.card (Fin r)).trans_le pr_rank_ne_card_width_le
    · simpa using (pr_unif_snd fun R : Mat r b => R.rank ≠ Fintype.card (Fin r)).trans_le pr_rank_ne_card_height_le
  have full : μ.pr (·.rank = r) ≤ ball.card * c := by
    rw [Law.pr_eq_sum]
    refine (Finset.sum_le_card_nsmul _ _ c fun E hE => ?_).trans ?_
    · rw [mass]
      exact div_le_div_of_nonneg_right (Nat.cast_le.2 (few_factorizations (Finset.mem_filter.1 hE).2)) (Nat.cast_nonneg _)
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ h => h.le)))
        (by positivity)
  rw [unif_cond _ nonempty]
  refine (close_of_pr_le fun F => ?_).symm
  have many : (ball.filter F).card * c ≤ μ.pr F := by
    rw [← nsmul_eq_mul]
    refine (Finset.card_nsmul_le_sum _ μ.mass c fun E hE => ?_).trans
      ((μ.pr_mem _).ge.trans (μ.pr_mono fun E hE => (Finset.mem_filter.1 hE).2))
    rw [mass]
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.2 (many_factorizations fits (Finset.mem_filter.1 (Finset.mem_filter.1 hE).1).2)) (Nat.cast_nonneg _)
  have part : ((ball.filter F).card : ℝ) / ball.card ≤ 1 := (div_le_one pos).2 (Nat.cast_le.2 (Finset.card_filter_le _ _))
  have nonneg : (0 : ℝ) ≤ (ball.filter F).card / ball.card := by positivity
  have eq : ((ball.filter F).card : ℝ) / ball.card * (ball.card * c) = (ball.filter F).card * c := by field_simp
  rw [pr_unifOn]
  rw [μ.pr_not] at deficient
  nlinarith [mul_le_mul_of_nonneg_left full nonneg, μ.pr_le_one (·.rank = r)]

theorem minRank_close_to_ball (K : ℕ) (fits : r ≤ m) :
    Close (2 ^ r / 2 ^ m + 2 ^ r / 2 ^ b) (minRank m b K r) (minRankInBall m b K r) := by
  have h := Close.bind (unif (Fin K → Mat m b)) fun A => Close.bind (unif (Str K)) fun s =>
    (product_close_to_ball (b := b) fits).map fun E => (A, codeword A s + E)
  convert h using 1
  · unfold minRank
    same_law
  · rfl

/-- Laws within `2 ^ (-n / 2)` of each other give the same problem. -/
theorem hard_iff_of_close {𝒞 : Circuits} {level : Growth} {X : ℕ → Type} [∀ n, Bits (X n)] [∀ n, Finite (X n)]
    [∀ n, Nonempty (X n)] {μ ν : ∀ n, Law (X n)} (close : ∀ᶠ n in atTop, Close (1 / 2 ^ (n / 2)) (μ n) (ν n)) :
    Hard 𝒞 level μ ↔ Hard 𝒞 level ν := by
  have rare := Level.comp (L := level.holds) (k := (· / 2)) (c := 2)
    (Level.of_le_inv_two_pow (δ := fun n => 1 / 2 ^ n) (.of_forall fun _ => le_rfl)) (monotonic_le _)
    ((eventually_ge_atTop 16).mono fun n h => by
      have : 8 ≤ n / 2 := by omega
      nlinarith [Nat.lt_div_mul_add (a := n) two_pos])
  have alike : Scheme.Alike 𝒞 level μ ν := Level.imp (L := level.holds) rare (monotonic_le fun n => 1 / 2 ^ (n / 2)) <|
    close.mono fun n close _ _ small => (Circuits.Indist.of_close close).mono le_rfl small
  exact ⟨fun hard => alike.symm.trans hard, fun hard => alike.trans hard⟩

/-- **The two laws of the noise give the same problem** at every point of the map. -/
theorem hard_iff_hard_in_ball (𝒞 : Circuits) (level : Growth) (x : ℝ) {y : ℝ} (pos : 0 < y) (lt : y < 1) :
    Hard 𝒞 level (minRankAt x y) ↔ Hard 𝒞 level fun n => minRankInBall n n (power n x) (power n y) := by
  have sizes : ∀ᶠ n : ℕ in atTop, 2 * power n y + 2 ≤ n := by
    unfold power
    growth
  refine hard_iff_of_close <| sizes.mono fun n sizes => (minRank_close_to_ball _ (by omega)).mono ?_
  rw [← add_div, ← two_mul, ← pow_succ', div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ one_le_two (by omega)

end PlainMinRank.Sanity
