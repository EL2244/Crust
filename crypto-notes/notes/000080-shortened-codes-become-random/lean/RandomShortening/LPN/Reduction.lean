import Shared.Algebra.Counting.RandomMatrix
import RandomShortening.LPN.Kernels
import RandomShortening.Bias.Balanced
import RandomShortening.Theorem

/-!
# Randomness without noise (Lemma 3.2)

To *reduce* an equation modulo the revealed rows is to write its row in a uniformly random basis `C` of their kernel.
This does not change whether the equation is right or wrong. By Theorem 1.1 the reduced rows are as good as uniform,
whichever equations they come from. So a sample of reduced equations is an instance of LPN.
-/

noncomputable section

namespace RandomShortening.LPN

open Complexity Cryptography Filter Matrix Real

variable {ι : Type} {b k k₀ n : ℕ}

/-! ## A random change of basis -/

/-- A uniform invertible matrix. -/
def invertible (k : ℕ) : Law (Matrix (Fin k) (Fin k) F2) := (unif _).cond IsUnit

theorem isUnit_of_mem_support {Q : Matrix (Fin k) (Fin k) F2} (h : Q ∈ (invertible k).support) : IsUnit Q :=
  ((Law.mem_support_cond (pr_unif_pos ⟨1, isUnit_one⟩)).1 h).2

/-- After a random change of basis, all that is left of a matrix is its column space. -/
theorem invertible_map_mul_eq {B B' : Matrix (Fin n) (Fin k) F2} (same : code B = code B') :
    (invertible k).map (B * ·) = (invertible k).map (B' * ·) := by
  obtain ⟨Q, rfl⟩ := range_mulVecLin_eq_iff.1 same
  have invariant : (invertible k).map (Q.val * ·) = invertible k := by
    have := Law.cond_map (unif (Matrix (Fin k) (Fin k) F2)) (Q.val * ·) IsUnit
    rw [unif_map, law_bijective Q.mulLeft_bijective] at this
    simpa [invertible] using this.symm
  conv_lhs => rw [← invariant]
  simp only [Law.map_map, Matrix.mul_assoc]

/-- A uniform `n × k` matrix with a given column space. -/
def generator (k : ℕ) (U : LinearCode F2 (Fin n)) : Law (Matrix (Fin n) (Fin k) F2) := (unif _).cond (code · = U)

/-- Any one matrix with the right column space, after a random change of basis, is a uniform one. -/
theorem generator_code (B : Matrix (Fin n) (Fin k) F2) : generator k (code B) = (invertible k).map (B * ·) := by
  have invariant (Q : (Matrix (Fin k) (Fin k) F2)ˣ) : generator k (code B) = (generator k (code B)).map (· * Q.val) := by
    have same (B' : Matrix (Fin n) (Fin k) F2) : code B' = code (B' * Q.val) := range_mulVecLin_eq_iff.2 ⟨Q, rfl⟩
    have onto : Function.Surjective fun B' : Matrix (Fin n) (Fin k) F2 => B' * Q.val :=
      fun B' => ⟨B' * Q⁻¹.val, by simp only [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]⟩
    have := Law.cond_map (unif (Matrix (Fin n) (Fin k) F2)) (· * Q.val) (code · = code B)
    rw [unif_map, law_bijective (Finite.surjective_iff_bijective.1 onto)] at this
    simpa only [generator, ← same] using this
  calc generator k (code B) = (invertible k).bind fun Q => (generator k (code B)).map (· * Q) :=
        (Law.bind_const _ _).symm.trans (Law.bind_congr_support _ fun Q hQ => invariant (isUnit_of_mem_support hQ).unit)
    _ = (generator k (code B)).bind fun B' => (invertible k).map (B' * ·) := Law.bind_comm _ _ _
    _ = _ := (Law.bind_congr_support _ fun B' h => invertible_map_mul_eq
        ((Law.mem_support_cond (E := (code · = code B)) (pr_unif_pos ⟨B, rfl⟩)).1 h).2).trans (Law.bind_const _ _)

/-- A uniform matrix can be drawn by drawing its column space first. -/
theorem randomCode_bind_generator : (randomCode F2 n k).bind (generator k) = unif _ := Law.map_bind_cond _ _

/-! ## Reducing modulo random rows -/

/-- A uniform basis of the messages orthogonal to the rows of `R`. -/
def uniformBasis (k : ℕ) (R : Matrix (Fin b) (Fin k₀) F2) : Law (Matrix (Fin k₀) (Fin k) F2) :=
  generator k (LinearMap.ker R.mulVecLin)

theorem IsKernelBasis.uniformBasis_eq {R : Matrix (Fin b) (Fin k₀) F2} {C : Matrix (Fin k₀) (Fin k) F2}
    (h : IsKernelBasis R C) : uniformBasis k R = (invertible k).map (C * ·) :=
  (congrArg (generator k) (Submodule.ext h.spans : LinearMap.ker R.mulVecLin = code C)).trans (generator_code C)

variable {A : Matrix ι (Fin k₀) F2}

/-- The minor is the column space of the reduced rows. -/
theorem IsKernelBasis.minor_eq {revealed : Fin b → ι} {C : Matrix (Fin k₀) (Fin k) F2}
    (h : IsKernelBasis (A.submatrix revealed id) C) (J : Fin n → ι) :
    minor (code A) J revealed = code (A.submatrix J id * C) := by
  ext c
  constructor
  · rintro ⟨_, ⟨⟨x, rfl⟩, zero⟩, rfl⟩
    obtain ⟨z, rfl⟩ := (h.spans x).1 (funext fun j => zero _ ⟨j, rfl⟩)
    exact ⟨z, (mulVec_mulVec z (A.submatrix J id) C).symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨A *ᵥ C *ᵥ z, ⟨⟨_, rfl⟩, Set.forall_mem_range.2 (congrFun (h.kills z))⟩, mulVec_mulVec z (A.submatrix J id) C⟩

variable [Fintype ι] [Nonempty ι]

/-- Reveal `k₀ - k` random positions, and choose a uniform basis of the messages orthogonal to their rows. -/
def randomBasis (A : Matrix ι (Fin k₀) F2) (k : ℕ) : Law (Matrix (Fin k₀) (Fin k) F2) :=
  (unif (Fin (k₀ - k) → ι)).bind fun revealed => uniformBasis k (A.submatrix revealed id)

/-- If the minor is close to a random code, then the reduced rows are close to a uniform matrix. -/
theorem close_reduction_of_minor (le : k ≤ k₀) (J : Fin n → ι) {δ : ℝ}
    (random : Close δ (randomMinor (code A) J ∅ (k₀ - k)) (randomCode F2 n k)) :
    Close ((unif (Fin (k₀ - k) → ι)).pr (fun revealed => ¬LinearIndependent F2 fun j => A (revealed j)) + δ)
      ((randomBasis A k).map (A.submatrix J id * ·)) (unif _) := by
  rw [← randomCode_bind_generator]
  refine Close.trans ?_ (random.bind_left (generator k))
  simp only [randomMinor, Finset.notMem_empty, not_false_eq_true, Law.cond_true, ← unif_fun, Law.map_bind, randomBasis,
    Law.bind_map]
  refine Close.of_bad _ fun revealed independent => ?_
  obtain ⟨C, basis⟩ := exists_isKernelBasis (R := A.submatrix revealed id) (not_not.1 independent) (Nat.sub_add_cancel le)
  rw [basis.minor_eq, basis.uniformBasis_eq, generator_code]
  simp only [Law.map_map, Matrix.mul_assoc]

/-- Lemma 3.2(a), in terms of any `n ≤ √k₀`. -/
theorem pr_dependent_le_of_sq_le (balanced : Balanced A) (pos : 0 < n) (large : n * n ≤ k₀) (room : b + k ≤ k₀) :
    (unif (Fin b → ι)).pr (fun J => ¬LinearIndependent F2 fun j => A (J j)) ≤ 2 * (1 / 2 ^ k + 1 / (n : ℝ) ^ 2) := by
  have : (b : ℝ) / k₀ ^ 2 ≤ 1 / n ^ 2 := by
    rw [div_le_div_iff₀ (pow_pos (Nat.cast_pos.2 ((Nat.mul_pos pos pos).trans_le large)) 2)
      (pow_pos (Nat.cast_pos.2 pos) 2), one_mul, sq, sq]
    exact_mod_cast Nat.mul_le_mul (by omega : b ≤ k₀) large
  linarith [balanced.pr_dependent_rows_le room]

/-- The dimension in Theorem 1.1 is far above `n`. -/
theorem sq_le_of_quasiPolynomial (two : 2 ≤ n) (huge : (2 : ℝ) ^ (120 * logb 2 n) ^ 16 ≤ k₀) : n * n ≤ k₀ := by
  have two' : (2 : ℝ) ≤ n := by exact_mod_cast two
  have log : 1 ≤ logb 2 n := by rwa [le_logb_iff_rpow_le one_lt_two (by linarith), rpow_one]
  have : logb 2 n + logb 2 n ≤ (120 * logb 2 n) ^ 16 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by decide))
  have := (rpow_le_rpow_of_exponent_le one_le_two this).trans huge
  rw [rpow_add two_pos, two_rpow_logb (by linarith)] at this
  exact_mod_cast this

/-- **Lemma 3.2(b).** The reduction of `n` linearly independent rows of a balanced code is nearly a uniform matrix. -/
theorem close_reduction : ∀ n, Large n → ∀ k ≤ n, ∀ k₀ : ℕ, (2 : ℝ) ^ (120 * logb 2 n) ^ 16 ≤ k₀ →
    ∀ (ι : Type) [Fintype ι] [Nonempty ι] (A : Matrix ι (Fin k₀) F2), Balanced A →
    ∀ J : Fin n → ι, LinearIndependent F2 (fun j => A (J j)) →
      Close (5 / (n : ℝ) ^ 2 + 3 / 2 ^ k) ((randomBasis A k).map (A.submatrix J id * ·)) (unif _) := by
  intro n hn k le k₀ huge ι _ _ A balanced J independent
  have random := balancedCodesBecomeRandom n hn
  have two : 2 ≤ n := by have := hn.le; omega
  have large := sq_le_of_quasiPolynomial two huge
  have k_le : k ≤ k₀ := le.trans ((Nat.le_mul_self n).trans large)
  refine (close_reduction_of_minor k_le J
    (statDist_le_iff.1 (random k le k₀ huge ι A balanced J independent ∅ (by simp)))).mono ?_
  have dependent := pr_dependent_le_of_sq_le balanced (by omega) large (Nat.sub_add_cancel k_le).le
  exact (add_le_add dependent le_rfl).trans_eq (by ring)

/-- **Randomness without noise.** Draw the `n` positions first. They decide the errors, and as long as their rows are
linearly independent, the reduced rows are uniform whatever the positions are. -/
theorem _root_.RandomShortening.randomnessWithoutNoise : RandomnessWithoutNoise := by
  intro n hn k le k₀ huge ι _ _ A balanced e
  have uniform := close_reduction n hn
  have three : 3 ≤ n := by have := hn.le; omega
  have large := sq_le_of_quasiPolynomial (by omega) huge
  have k_le : k ≤ k₀ := le.trans ((Nat.le_mul_self n).trans large)
  refine ⟨(pr_dependent_le_of_sq_le balanced (by omega) large (Nat.sub_add_cancel k_le).le).trans_eq (by ring), ?_⟩
  have dependent := pr_dependent_le_of_sq_le (b := n) (k := k + 1) balanced (by omega) large
    (by linarith [Nat.mul_le_mul_right n three])
  have real : reducedSample A e k n =
      (unif (Fin n → ι)).bind fun J => ((randomBasis A k).map (A.submatrix J id * ·)).map fun B => (B, e ∘ J) :=
    Law.bind_comm (randomBasis A k) (unif (Fin n → ι)) fun C J => .pure (A.submatrix J id * C, e ∘ J)
  have ideal : (unif (Matrix (Fin n) (Fin k) F2)).prod (bernoulliBits (Fin n) (hammingNorm e / Fintype.card ι)) =
      (unif (Fin n → ι)).bind fun J => (unif _).map fun B => (B, e ∘ J) := by
    rw [← law_eq_bernoulli (ι := Fin n) (X := e) (by rw [pr_unif, card_ones_eq_hammingNorm])]
    exact Law.bind_comm (unif (Matrix (Fin n) (Fin k) F2)) (unif (Fin n → ι)) fun B J => .pure (B, e ∘ J)
  rw [statDist_le_iff, real, ideal]
  refine (Close.bind_of_bad (unif (Fin n → ι)) (ε := 5 / (n : ℝ) ^ 2 + 3 / 2 ^ k)
    (bad := fun J => ¬LinearIndependent F2 fun j => A (J j)) (by positivity) fun J independent => ?_).mono ?_
  · exact (uniform k le k₀ huge ι A balanced J (not_not.1 independent)).map _
  · rw [pow_succ, ← div_div] at dependent
    simp only [div_eq_mul_inv] at dependent ⊢
    linarith [inv_nonneg.2 (sq_nonneg (n : ℝ))]

/-! ## The same, one equation at a time -/

/-- One equation of LPN with noise of rate `t`: a uniform row, and a bit that says whether the equation is wrong. -/
def lpnEquation (k : ℕ) (t : ℝ) : Law (Str k × F2) := (unif (Str k)).prod (bernoulliBit t)

/-- A random equation of the system with rows `A` and errors `e`, reduced by means of the basis `C`. -/
def reducedEquation (A : Matrix ι (Fin k₀) F2) (e : ι → F2) (C : Matrix (Fin k₀) (Fin k) F2) : Law (Str k × F2) :=
  law fun i => ((A * C) i, e i)

theorem lpnEquation_iid (k n : ℕ) (t : ℝ) : (lpnEquation k t).iid (Fin n) =
    (bernoulliBits (Fin n) t).bind fun e => (unif (Matrix (Fin n) (Fin k) F2)).map fun B j => (B j, e j) := by
  rw [Law.iid, lpnEquation, Law.pi_prod, ← unif_pi]
  exact Law.ext' fun φ => Law.ex_prod' _ _ _

/-- Given the basis, the reduced equations are independent draws from one distribution. -/
theorem close_reducedEquations {e : ι → F2} {δ t : ℝ}
    (close : Close δ (reducedSample A e k n) ((unif _).prod (bernoulliBits (Fin n) t))) :
    Close δ ((randomBasis A k).bind fun C => (reducedEquation A e C).iid (Fin n)) ((lpnEquation k t).iid (Fin n)) := by
  simp only [reducedEquation, lpnEquation, Law.iid, ← law_pi_eq_pi]
  rw [Law.pi_prod, ← unif_pi]
  exact close.map fun sample j => (sample.1 j, sample.2 j)

end RandomShortening.LPN
