import PlantedClique.Signs.OperatorNorm
import PlantedClique.TensorPca.HardNetwork.PowerIteration
import PlantedClique.TensorPca.HardNetwork.WarmStart
import Shared.LinearAlgebra.Numerical

/-!
# Finding the secret (Step 4 of Lemma 14.10)

Contract one leg of the last copy with the warm start. This leaves a matrix whose spike is much larger than its noise,
and power iteration finds the secret.
-/

noncomputable section

namespace PlantedClique.Pca.HardNetwork

open CliqueToHypergraph Complexity Finset Matrix

variable {m S : ℕ} {τ : ℝ} {v w : Fin m → ℝ}

theorem sum_triple (f : Triple m → ℝ) : ∑ c, f c = ∑ a, ∑ b, ∑ x, f ![a, b, x] := by
  let legs : Triple m ≃ Fin m × Fin m × Fin m :=
    ⟨fun c => (c 0, c 1, c 2), fun (a, b, x) => ![a, b, x], FinVec.etaExpand_eq, fun _ => rfl⟩
  simp only [← Fintype.sum_prod_type']
  exact (legs.symm.sum_comp f).symm

/-- The tensor `T`, with its third leg contracted with `w`. -/
def contractLeg (w : Fin m → ℝ) (T : Triple m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  .of fun a b => ∑ x, w x * T ![a, b, x]

/-- Contracting the spike leaves a multiple of `v vᵀ`. -/
theorem contractLeg_spike : contractLeg w (spike τ v) = (τ * v ⬝ᵥ w) • vecMulVec v v := Matrix.ext fun a b => by
  simp only [contractLeg, spike, of_apply, Fin.prod_univ_three, Matrix.smul_apply, vecMulVec_apply, dotProduct,
    smul_eq_mul, mul_sum, sum_mul]
  exact sum_congr rfl fun x _ => show w x * (τ * (v a * v b * v x)) = _ by ring

/-- The noise in this matrix seldom has a norm above `20 √m |w|`, by Lemma 13.5. -/
theorem pr_contractLeg_noisy_le {μ : Triple m → ℝ} (flat : ∀ c, |μ c| ≤ 1) (pos : 0 < l2Norm w) :
    ((signs μ).pr fun y =>
      20 * l2Norm w * √m < (contractLeg w (fun c => sgn (y c)) - contractLeg w μ).opNorm) ≤ 0.01 := by
  refine (pr_opNorm_gt_le _ _ pos le_rfl (Fintype.card_fin m).le (Fintype.card_fin m).le fun a b => ?_).trans
    (by numerical)
  -- Each bilinear form in the matrix is a linear form in the signs, with the coefficients `a ⊗ b ⊗ w`.
  let W (c : Triple m) := a (c 0) * b (c 1) * w (c 2)
  have entry (i j x) : W ![i, j, x] = a i * b j * w x := rfl
  have form (T : Triple m → ℝ) : a ⬝ᵥ contractLeg w T *ᵥ b = W ⬝ᵥ T := by
    simp only [dotProduct, mulVec, contractLeg, of_apply, sum_triple, entry, sum_mul, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have length : W ⬝ᵥ W = l2Norm w ^ 2 * (a ⬝ᵥ a * b ⬝ᵥ b) := by
    simp only [l2Norm_sq_real, dotProduct, ← sq, sum_triple, entry, mul_pow, ← mul_sum, ← sum_mul]
    ring
  simp only [sub_mulVec, dotProduct_sub, form, Real.exp_sub, Law.ex_div_const]
  rw [div_le_iff₀' (Real.exp_pos _), ← Real.exp_add, ← length, ← one_mul (W ⬝ᵥ W)]
  exact around_signs flat W

/-! ## The last step -/

/-- What the last step reads: the tosses of the warm start, and one more tensor of signs. -/
abbrev LastInput (m S : ℕ) := (Fin m → Fin S → Bool) × (Triple m → Bool)

/-- That tensor, contracted with the warm start. This is a matrix of integers. -/
def lastMatrix (p : LastInput m S) : Matrix (Fin m) (Fin m) ℤ :=
  .of fun a b => ∑ x, ∑ j, if p.1 x j == p.2 ![a, b, x] then 1 else -1

theorem cast_lastMatrix (p : LastInput m S) (a b : Fin m) :
    (lastMatrix p a b : ℝ) = contractLeg (tally p.1) (fun c => sgn (p.2 c)) a b := by
  simp only [lastMatrix, contractLeg, tally, of_apply, sum_mul, ← sgn_beq]
  push_cast
  rfl

theorem abs_lastMatrix_le (p : LastInput m S) (a b : Fin m) : |lastMatrix p a b| ≤ (m * S : ℕ) := by
  rw [lastMatrix, of_apply, ← Fintype.sum_prod_type']
  exact (abs_sum_le_sum_abs _ _).trans (by simp [apply_ite abs])

theorem easyReal_lastMatrix : ∃ K : ℕ, ∀ (m S Z : ℕ) (a b : Fin m), 2 ≤ Z → m ≤ Z → S ≤ Z →
    EasyReal (Z ^ K) fun p : LastInput m S => (lastMatrix p a b : ℝ) := by
  apply Exists.intro
  intro m S Z a b large side few
  simp only [cast_lastMatrix, contractLeg, tally, of_apply]
  easy

/-- A warm start has length at least 1, because it is a vector of integers and is not zero. -/
theorem Warm.one_le_l2Norm {tosses : Fin m → Fin S → Bool} (warm : Warm τ v (tally tosses)) :
    1 ≤ l2Norm (tally tosses) := by
  obtain ⟨x, nonzero⟩ := Function.ne_iff.1 fun zero : tally tosses = 0 => by simp [Warm, zero] at warm
  obtain ⟨n, integer⟩ : ∃ n : ℤ, tally tosses x = n := ⟨∑ j, if tosses x j then 1 else -1, by push_cast; rfl⟩
  refine le_trans ?_ (abs_apply_le_l2Norm _ x)
  rw [integer] at nonzero ⊢
  exact_mod_cast Int.one_le_abs (Int.cast_ne_zero.1 nonzero)

/-- The solver's answer. -/
def finalAnswer (p : LastInput m S) : Fin m → ℝ := powerIteration (lastMatrix p)

/-- The answer has at most this many places before the point. -/
def answerPlaces (m S : ℕ) : ℕ := (m + m * S) + 2 * (m + m * S) * (m + 3)

/-- A small circuit computes the answer. -/
theorem easyReal_finalAnswer : ∃ K : ℕ, ∀ m S Z : ℕ, 2 ≤ Z → m ≤ Z → S ≤ Z →
    ∀ i, EasyReal (Z ^ K) fun p : LastInput m S => finalAnswer p i := by
  obtain ⟨K, iterate⟩ := easyReal_powerIteration
  obtain ⟨J, entries⟩ := easyReal_lastMatrix
  apply Exists.intro
  intro m S Z large side few i
  exact (iterate (LastInput m S) m (m + 3 + m * S + Z ^ J) lastMatrix (by omega)
    (fun p a b => (abs_lastMatrix_le p a b).trans (Nat.cast_le.2 (by omega)))
    (fun a b => (entries m S Z a b large side few).mono (by omega)) i).mono (by poly_size)

/-- **Step 4.** Given a warm start and one more tensor, the answer is nearly always right. -/
theorem pr_finalAnswer_misses_le [NeZero m] {W : ℕ} {tosses : Fin m → Fin S → Bool} (wide : answerPlaces m S ≤ W)
    (unit : l2Norm v = 1) (flat : ∀ c, |spike τ v c| ≤ 1) (warm : Warm τ v (tally tosses)) :
    ((signs (spike τ v)).pr fun y => ¬WellAligned W v (finalAnswer (tosses, y))) ≤ 0.01 := by
  have long := warm.one_le_l2Norm
  have root := one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.2 (Nat.one_le_cast.2 (NeZero.pos m))) long
  -- It is enough that the noise in the matrix has its usual size.
  refine le_trans (Law.pr_mono _ fun y missed => not_le.1 fun quiet => missed ?_)
    (pr_contractLeg_noisy_le flat (one_pos.trans_le long))
  -- For then it is within one percent of the spike, since the start is warm.
  unfold Warm at warm
  have same : (lastMatrix (tosses, y)).map Int.cast = contractLeg (tally tosses) fun c => sgn (y c) :=
    Matrix.ext (cast_lastMatrix (tosses, y))
  exact (wellAligned_powerIteration (Z := m + m * S) (t := τ * v ⬝ᵥ tally tosses) (by omega)
    (fun a b => (abs_lastMatrix_le _ a b).trans (Nat.cast_le.2 (by omega))) unit (by linarith)
    (by rw [same, ← contractLeg_spike]; linarith)).mono wide

end PlantedClique.Pca.HardNetwork
