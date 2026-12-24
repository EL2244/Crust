import RealLDC.Background.Matrices
import RealLDC.Walk.Kernel

/-!
# Correlation comes from common directions (Section 6)

Think of `F` and `G` as projections onto subspaces that belong to two incomparable sets of queries. If they are
correlated, then `F` keeps a fixed fraction of its correlation at each step of the walk between the two partitions. But
the walk soon spreads over the block, and a correlation that survives this long needs a direction with a large share.

Where the paper applies Hölder's inequality to the spectrum of the walk, this file applies the Cauchy–Schwarz
inequality at each step.
-/

noncomputable section

namespace RealLDC

open Finset Matrix
open scoped BigOperators ComplexOrder MatrixOrder

variable {𝔽 E : Type} [RCLike 𝔽] [Fintype E] {k ℓ : ℕ} {P P' Q : Setoid E} {κ : ℝ} {F G : E → Mat 𝔽 k}

/-- The mean correlation of two matrices on a random edge. It is an inner product on Hermitian functions. -/
def corr (F G : E → Mat 𝔽 k) : ℝ := 𝔼 σ, tr (F σ * G σ)

theorem corr_comm (F G : E → Mat 𝔽 k) : corr F G = corr G F := expect_congr rfl fun _ _ => tr_mul_comm _ _

theorem corr_nonneg (hF : ∀ σ, (F σ).PosSemidef) (hG : ∀ σ, (G σ).PosSemidef) : 0 ≤ corr F G :=
  expect_nonneg fun σ _ => tr_mul_nonneg (hF σ) (hG σ)

theorem corr_self_le (hF : ∀ σ, (F σ).PosSemidef) (le : ∀ σ, F σ ≤ 1) : corr F F ≤ 𝔼 σ, tr (F σ) :=
  expect_le_expect fun σ _ => by simpa using tr_mul_le_tr_mul (hF σ) (le σ)

theorem corr_sq_le (hF : ∀ σ, (F σ).PosSemidef) (hG : ∀ σ, (G σ).PosSemidef) : corr F G ^ 2 ≤ corr F F * corr G G := by
  have square (x : ℝ) : 0 ≤ corr F F * (x * x) + 2 * corr F G * x + corr G G := by
    simp only [corr, expect_mul, mul_expect, ← expect_add_distrib]
    refine expect_nonneg fun σ _ => ?_
    have := tr_nonneg (posSemidef_conjTranspose_mul_self (x • F σ + G σ))
    rw [(((hF σ).isHermitian.real_smul x).add (hG σ).isHermitian).eq] at this
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, tr_add, tr_smul, tr_mul_comm (G σ) (F σ)] at this
    linarith
  have := discrim_le_zero square
  rw [discrim] at this
  linarith

/-- Averaging is an orthogonal projection. -/
theorem ConstOnBlocks.corr_avg (cF : ConstOnBlocks P F) (G : E → Mat 𝔽 k) : corr F (avg P G) = corr F G := by
  rw [corr, corr, ← expect_avg P fun σ => tr (F σ * G σ)]
  exact expect_congr rfl fun σ _ => (tr_mul_avg _ _ _ _).trans (avg_congr fun τ h => by rw [cF h])

/-- Correlation fades at most geometrically: if the first step keeps a fraction `c` of it, so does every step. -/
theorem le_corr_walk (hF : ∀ σ, (F σ).PosSemidef) (cF : ConstOnBlocks P F) {c : ℝ} (hc : 0 ≤ c)
    (first : c * corr F F ≤ corr (avg P' F) (avg P' F)) (t : ℕ) :
    c ^ t * corr (avg P' F) (avg P' F) ≤ corr (walk P P' (t + 1) F) (walk P P' (t + 1) F) := by
  induction t generalizing P P' F with
  | zero => simp [walk]
  | succ t ih =>
    have hG := posSemidef_avg hF P'
    have hH := posSemidef_avg hG P
    have cs := corr_sq_le hF hH
    rw [cF.corr_avg, corr_comm, ← (constOnBlocks_avg P' F).corr_avg] at cs
    have second : c * corr (avg P' F) (avg P' F) ≤ corr (avg P (avg P' F)) (avg P (avg P' F)) := by
      rcases (corr_nonneg hG hG).eq_or_lt with zero | pos
      · simpa [← zero] using corr_nonneg hH hH
      · refine le_of_mul_le_mul_left ?_ pos
        linarith [mul_le_mul_of_nonneg_left cs hc, mul_le_mul_of_nonneg_right first (corr_nonneg hH hH)]
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left second (pow_nonneg hc t)).trans (ih hG (constOnBlocks_avg P' F) second)

/-- If every direction has a share of at most `η` in every block, little correlation survives the whole walk. -/
theorem Expands.corr_walk_le (h : Expands κ P P' Q) (long : LongEnough κ (Fintype.card E) ℓ)
    (hF : ∀ σ, (F σ).PosSemidef) (cF : ConstOnBlocks P F) {η : ℝ} (share : ∀ σ, avg Q F σ ≤ η • 1) :
    corr (walk P P' ℓ F) (walk P P' ℓ F) ≤ 2 ^ ℓ * η * 𝔼 σ, tr (F σ) := by
  -- Work in the block of one edge `σ₀`.
  rw [corr, ← expect_avg Q, ← expect_avg Q fun σ => tr (F σ), mul_expect]
  refine expect_le_expect fun σ₀ _ => ?_
  let β := blockLaw Q σ₀
  calc avg Q (fun x => tr (walk P P' ℓ F x * walk P P' ℓ F x)) σ₀
      = β.ex fun x => β.ex fun σ => β.ex fun τ => kernel P P' Q ℓ σ x * kernel P P' Q ℓ τ x * tr (F σ * F τ) := by
        rw [← avg_eq_ex, walk_eq_avg_kernel h.le_left h.le_right cF]
        refine avg_congr fun x hx => ?_
        rw [tr_mul_avg]
        simp only [tr_mul_comm (avg Q _ x), tr_mul_avg]
        simp only [avg_eq_ex, blockLaw_congr hx, Matrix.smul_mul, Matrix.mul_smul, tr_smul]
        exact Law.ex_congr _ fun σ => Law.ex_congr _ fun τ => by ring
    _ ≤ β.ex fun σ => β.ex fun τ => 2 ^ ℓ * tr (F σ * F τ) := by
        rw [Law.ex_comm]
        refine Law.ex_mono_support _ fun σ hσ => (Law.ex_comm _ _ _).trans_le (Law.ex_mono_support _ fun τ hτ => ?_)
        rw [Law.ex_mul_const]
        exact mul_le_mul_of_nonneg_right (h.ex_kernel_mul_le long (mem_support_blockLaw.1 hσ) (mem_support_blockLaw.1 hτ))
          (tr_mul_nonneg (hF σ) (hF τ))
    _ ≤ β.ex fun σ => 2 ^ ℓ * (η * tr (F σ)) := Law.ex_mono _ fun σ => by
        rw [Law.ex_const_mul, ← avg_eq_ex, ← tr_mul_avg]
        exact mul_le_mul_of_nonneg_left (tr_mul_le_mul_tr (hF σ) (share σ₀)) (by positivity)
    _ = 2 ^ ℓ * η * avg Q (fun σ => tr (F σ)) σ₀ := by rw [Law.ex_const_mul, Law.ex_const_mul, avg_eq_ex, mul_assoc]

/-- **Lemma 6.1,** with `θ = η^{1/ℓ}`. If no direction has a share above `θ^ℓ` in a block of `Q`, then matrices that belong
to `P` and to `P'` are nearly uncorrelated. -/
theorem Expands.corr_sq_le (h : Expands κ P P' Q) (long : LongEnough κ (Fintype.card E) ℓ)
    (hF : ∀ σ, (F σ).PosSemidef) (F_le : ∀ σ, F σ ≤ 1) (cF : ConstOnBlocks P F)
    (hG : ∀ σ, (G σ).PosSemidef) (G_le : ∀ σ, G σ ≤ 1) (cG : ConstOnBlocks P' G)
    {θ : ℝ} (hθ : 0 < θ) (share : ∀ σ, avg Q F σ ≤ θ ^ ℓ • 1) :
    corr F G ^ 2 ≤ 2 * θ * (𝔼 σ, tr (F σ)) * 𝔼 σ, tr (G σ) := by
  have dim : 0 ≤ 𝔼 σ, tr (F σ) := expect_nonneg fun σ _ => tr_nonneg (hF σ)
  have hF' := posSemidef_avg hF P'
  -- If one step kept more than a fraction `2θ`, too much would survive the walk.
  have step : corr (avg P' F) (avg P' F) ≤ 2 * θ * 𝔼 σ, tr (F σ) := by
    by_contra more
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero long.ne_zero
    have first := (mul_le_mul_of_nonneg_left (corr_self_le hF F_le) (by positivity : 0 ≤ 2 * θ)).trans (not_le.1 more).le
    have survives := (le_corr_walk hF cF (by positivity) first t).trans (h.corr_walk_le long hF cF share)
    rw [← mul_pow, pow_succ, mul_assoc] at survives
    exact more (le_of_mul_le_mul_left survives (by positivity))
  rw [corr_comm, ← cG.corr_avg, corr_comm]
  exact (RealLDC.corr_sq_le hF' hG).trans (mul_le_mul step (corr_self_le hG G_le) (corr_nonneg hG hG) (by positivity))

end RealLDC
