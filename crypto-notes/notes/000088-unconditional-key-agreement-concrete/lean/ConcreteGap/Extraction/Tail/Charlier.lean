import Mathlib
import Shared.Algebra.Polynomial.Taylor

/-!
# The best polynomial for a Poisson tail

Markov's inequality bounds a tail by the mean of a nonnegative polynomial that is at least 1 on the tail. Among the
polynomials of degree `2 n`, the best is the square of the Christoffel–Darboux kernel of the Charlier polynomials, which
are orthogonal for the Poisson law. We compute its mean, and show that it lies above its tangent at the end of the
tail, as a convex function would.
-/

namespace ConcreteGap
open Finset Polynomial Nat

/-- The Charlier polynomials with the parameter `ν`, at the point `x`. -/
def charlier {R : Type} [CommRing R] (ν x : R) : ℕ → R
  | 0 => 1
  | 1 => ν - x
  | h + 2 => (ν + (h + 1 : ℕ) - x) * charlier ν x (h + 1) - (h + 1 : ℕ) * ν * charlier ν x h

section
variable {R S : Type} [CommRing R] [CommRing S] (ν x : R)

theorem map_charlier (f : R →+* S) : ∀ h, f (charlier ν x h) = charlier (f ν) (f x) h
  | 0 => by simp [charlier]
  | 1 => by simp [charlier]
  | h + 2 => by simp [charlier, map_charlier f h, map_charlier f (h + 1)]

/-- Taking differences lowers the index. -/
theorem charlier_lower : ∀ h, charlier ν (x + 1) (h + 1) = charlier ν x (h + 1) - (h + 1) * charlier ν x h
  | 0 => by simp only [charlier]; push_cast; ring
  | 1 => by simp only [charlier]; push_cast; ring
  | h + 2 => by
    rw [charlier, charlier_lower (h + 1), charlier_lower h]
    simp only [charlier]
    push_cast
    ring

/-- The adjoint of taking differences raises it. -/
theorem charlier_raise : ∀ h, charlier ν (x + 1) (h + 1) = ν * charlier ν (x + 1) h - (x + 1) * charlier ν x h
  | 0 => by simp [charlier]
  | h + 1 => by
    rw [charlier_lower, charlier_lower, charlier]
    push_cast
    ring

end

noncomputable section Real

/-! ## Orthogonality -/

/-- On the polynomials of degree at most `θ`, the functional `L` is the mean under the Poisson law with parameter `ν`. We
say so by Stein's identity, `E[Z F(Z)] = ν E[F(Z + 1)]`. -/
structure IsPoissonMean (θ : ℕ) (ν : ℝ) (L : ℝ[X] →ₗ[ℝ] ℝ) : Prop where
  one : L 1 = 1
  stein : ∀ F : ℝ[X], F.natDegree < θ → L (X * F) = ν * L (taylor 1 F)

variable {ν : ℝ}

theorem eval_charlier (y : ℝ) (h : ℕ) : (charlier (C ν) X h).eval y = charlier ν y h := by
  simpa using map_charlier (C ν) X (evalRingHom y) h

theorem charlier_succ (h : ℕ) :
    charlier (C ν) X (h + 1) = ν • charlier (C ν) X h - X * taylor (-1) (charlier (C ν) X h) :=
  Polynomial.funext fun y => by simpa [eval_charlier, taylor_eval] using charlier_raise ν (y + -1) h

theorem natDegree_charlier (h : ℕ) : (charlier (C ν) X h).natDegree ≤ h := by
  induction h with
  | zero => simp [charlier]
  | succ h ih =>
    rw [charlier_succ]
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_smul_le _ _).trans (by omega)) (natDegree_mul_le.trans ?_))
    rw [natDegree_taylor, natDegree_X]
    omega

theorem IsPoissonMean.by_parts {θ h : ℕ} {L : ℝ[X] →ₗ[ℝ] ℝ} (poisson : IsPoissonMean θ ν L) {F : ℝ[X]}
    (small : h + F.natDegree < θ) :
    L (charlier (C ν) X (h + 1) * F) = ν * L (charlier (C ν) X h * (F - taylor 1 F)) := by
  have shifted : taylor 1 (taylor (-1) (charlier (C ν) X h) * F) = charlier (C ν) X h * taylor 1 F :=
    Polynomial.funext fun y => by simp [taylor_eval]
  have degree := natDegree_charlier (ν := ν) h
  rw [charlier_succ, sub_mul, map_sub, mul_assoc, poisson.stein, shifted, smul_mul_assoc, map_smul, mul_sub, map_sub,
    smul_eq_mul, mul_sub]
  exact natDegree_mul_le.trans_lt (by rw [natDegree_taylor]; omega)

theorem IsPoissonMean.orthogonal {θ : ℕ} {L : ℝ[X] →ₗ[ℝ] ℝ} (poisson : IsPoissonMean θ ν L) :
    ∀ h k, h + k ≤ θ → L (charlier (C ν) X h * charlier (C ν) X k) = if h = k then h ! * ν ^ h else 0
  | 0, 0, _ => by simp [charlier, poisson.one]
  | h + 1, 0, _ => by rw [charlier, poisson.by_parts (by simpa)]; simp
  | 0, k + 1, _ => by rw [mul_comm, charlier, poisson.by_parts (by simp; omega)]; simp
  | h + 1, k + 1, _ => by
    have lower : charlier (C ν) X (k + 1) - taylor 1 (charlier (C ν) X (k + 1)) = (k + 1 : ℝ) • charlier (C ν) X k :=
      Polynomial.funext fun y => by simp [eval_charlier, taylor_eval, charlier_lower]
    have degree := natDegree_charlier (ν := ν) (k + 1)
    rw [poisson.by_parts (by omega), lower, mul_smul_comm, map_smul, poisson.orthogonal h k (by omega)]
    by_cases same : h = k
    · simp only [same, ite_true, factorial_succ, smul_eq_mul]
      push_cast
      ring
    · simp [same]

/-! ## The kernel lies above its tangent -/

/-- The Christoffel–Darboux kernel. -/
def charlierKernel (ν x y : ℝ) (n : ℕ) : ℝ := ∑ h ∈ range (n + 1), charlier ν x h / (h ! * ν ^ h) * charlier ν y h

theorem christoffel_darboux (pos : 0 < ν) (x y : ℝ) (n : ℕ) : (x - y) * (n ! * ν ^ n) * charlierKernel ν x y n =
    charlier ν y (n + 1) * charlier ν x n - charlier ν y n * charlier ν x (n + 1) := by
  induction n with
  | zero => simp [charlierKernel, charlier]
  | succ n ih =>
    have norm : ((n + 1)! * ν ^ (n + 1) : ℝ) = (n + 1) * ν * (n ! * ν ^ n) := by rw [factorial_succ]; push_cast; ring
    have cancel := div_mul_cancel₀ (charlier ν x (n + 1)) (show ((n + 1)! * ν ^ (n + 1) : ℝ) ≠ 0 by positivity)
    rw [charlierKernel, sum_range_succ, ← charlierKernel, charlier, charlier]
    push_cast
    linear_combination (n + 1) * ν * ih + (x - y) * charlierKernel ν x y n * norm + (x - y) * charlier ν y (n + 1) * cancel

/-- Two sequences of functions that feed each other with nonnegative weights stay above their tangents at 0, as long as
the tangent of `Q` is nonnegative. -/
theorem above_tangents {r Q : ℕ → ℝ → ℝ} (r₀ : ∀ t, r 0 t = 1) (Q₀ : ∀ t, Q 0 t = 1) (n : ℕ)
    (step : ∀ h < n, ∃ c ≥ 0, ∃ w ≥ 0, ∀ t, r (h + 1) t = r h t + c * (t * Q h t) ∧ Q (h + 1) t = Q h t + w * r (h + 1) t) :
    r n 0 = 1 ∧ 0 < Q n 0 ∧ ∃ m ≥ 0, ∃ M ≥ m, ∀ t, 0 ≤ 1 + m * t →
      Q n 0 * (1 + m * t) ≤ Q n t ∧ 1 + M * t ≤ r n t ∧ t ≤ t * r n t ∧ t * Q n 0 ≤ t * Q n t := by
  induction n with
  | zero => exact ⟨r₀ 0, by simp [Q₀], 0, le_rfl, 0, le_rfl, fun t _ => by simp [r₀, Q₀]⟩
  | succ n ih =>
    obtain ⟨one, pos, m, m0, M, mM, ih⟩ := ih fun h lt => step h (by omega)
    obtain ⟨c, c0, w, w0, next⟩ := step n (by omega)
    have one' : r (n + 1) 0 = 1 := by simp [(next 0).1, one]
    have atZero : Q (n + 1) 0 = Q n 0 + w := by simp [(next 0).2, one']
    have grows := mul_nonneg c0 pos.le
    -- The new slope of `Q` is an average of its old slope and the new slope of `r`.
    obtain ⟨m', average⟩ : ∃ m', (Q n 0 + w) * m' = Q n 0 * m + w * (M + c * Q n 0) :=
      ⟨_, mul_div_cancel₀ _ (by positivity)⟩
    have mm' : m ≤ m' := le_of_mul_le_mul_left (by nlinarith) (show 0 < Q n 0 + w by positivity)
    have m'M : m' ≤ M + c * Q n 0 := le_of_mul_le_mul_left (by nlinarith) (show 0 < Q n 0 + w by positivity)
    refine ⟨one', by linarith, m', by linarith, _, m'M, fun t ht => ?_⟩
    have ht' : 0 ≤ 1 + m * t := by rcases le_total 0 t with h | h <;> nlinarith
    obtain ⟨tangentQ, tangentR, growsR, growsQ⟩ := ih t ht'
    have nonneg : 0 ≤ Q n t := (mul_nonneg pos.le ht').trans tangentQ
    have tangentR' : 1 + (M + c * Q n 0) * t ≤ r (n + 1) t := by
      rw [(next t).1]
      linarith [mul_le_mul_of_nonneg_left growsQ c0]
    have growsR' : t ≤ t * r (n + 1) t := by
      rw [(next t).1]
      linarith [mul_nonneg (mul_nonneg c0 (mul_self_nonneg t)) nonneg]
    rw [atZero, (next t).2]
    refine ⟨?_, tangentR', growsR', by linarith [mul_le_mul_of_nonneg_left growsR' w0]⟩
    have := congrArg (· * t) average
    linarith [mul_le_mul_of_nonneg_left tangentR' w0]

variable {s x : ℝ} {n : ℕ}

theorem charlierKernel_above_tangent (pos : 0 < ν) (sign : s * s = 1) (beyond : ∀ h ≤ n, 0 < s ^ h * charlier ν x h) :
    0 < charlierKernel ν x x n ∧ ∃ m ≥ 0, ∀ t, 0 ≤ 1 + m * t →
      charlierKernel ν x x n * (1 + m * t) ≤ charlierKernel ν x (x - s * t) n := by
  obtain ⟨-, positive, m, m0, M, -, above⟩ := above_tangents (r := fun h t => charlier ν (x - s * t) h / charlier ν x h)
    (Q := fun h t => charlierKernel ν x (x - s * t) h) (by simp [charlier]) (by simp [charlierKernel, charlier]) n
    fun h lt => by
      have alternates : 0 < s * (charlier ν x h * charlier ν x (h + 1)) := by
        have square : s ^ h * s ^ h = 1 := by rw [← mul_pow, sign, one_pow]
        refine (mul_pos (beyond h lt.le) (beyond (h + 1) lt)).trans_eq ?_
        linear_combination s * (charlier ν x h * charlier ν x (h + 1)) * square
      have s0 := left_ne_zero_of_mul alternates.ne'
      have this0 := left_ne_zero_of_mul (right_ne_zero_of_mul alternates.ne')
      have next0 := right_ne_zero_of_mul (right_ne_zero_of_mul alternates.ne')
      refine ⟨h ! * ν ^ h / (s * (charlier ν x h * charlier ν x (h + 1))), by positivity,
        charlier ν x (h + 1) ^ 2 / ((h + 1)! * ν ^ (h + 1)), by positivity, fun t => ⟨?_, ?_⟩⟩
      · have identity := christoffel_darboux pos x (x - s * t) h
        field_simp
        linear_combination -s * identity + t * (h ! * ν ^ h) * charlierKernel ν x (x - s * t) h * sign
      · rw [charlierKernel, sum_range_succ, ← charlierKernel]
        field_simp
  simp only [mul_zero, sub_zero] at positive above
  exact ⟨positive, m, m0, fun t ht => (above t ht).1⟩

/-- **The polynomial for the tail.** The sign `s` is `1` for the tail below `x` and `-1` for the tail above it. The hypothesis
`beyond` says that `x` lies beyond all roots of the Charlier polynomials. -/
theorem exists_tail_polynomial (pos : 0 < ν) (sign : s * s = 1) (beyond : ∀ h ≤ n, 0 < s ^ h * charlier ν x h) :
    ∃ F : ℝ[X], F.natDegree ≤ 2 * n ∧ (∀ y, 0 ≤ F.eval y) ∧ (∃ b ≥ 0, ∀ y, 1 + b * (s * (x - y)) ≤ F.eval y) ∧
      ∀ θ ≥ 2 * n, ∀ L, IsPoissonMean θ ν L → L F = (charlierKernel ν x x n)⁻¹ := by
  obtain ⟨positive, m, m0, above⟩ := charlierKernel_above_tangent pos sign beyond
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ h ∈ range (n + 1), (charlier ν x h / (h ! * ν ^ h)) • charlier (C ν) X h := ⟨_, rfl⟩
  have value (y : ℝ) : (((charlierKernel ν x x n)⁻¹ ^ 2) • (Q * Q)).eval y =
      (charlierKernel ν x y n / charlierKernel ν x x n) ^ 2 := by
    have : Q.eval y = charlierKernel ν x y n := by simp [hQ, charlierKernel, eval_finsetSum, eval_charlier]
    rw [eval_smul, eval_mul, this, smul_eq_mul]
    ring
  have degree : Q.natDegree ≤ n := hQ ▸ natDegree_sum_le_of_forall_le _ _ fun h hh =>
    (natDegree_smul_le _ _).trans ((natDegree_charlier h).trans (Nat.le_of_lt_succ (mem_range.1 hh)))
  refine ⟨((charlierKernel ν x x n)⁻¹ ^ 2) • (Q * Q), (natDegree_smul_le _ _).trans (natDegree_mul_le.trans (by omega)),
    fun y => value y ▸ sq_nonneg _, ⟨2 * m, by positivity, fun y => ?_⟩, fun θ large L poisson => ?_⟩
  · rw [value]
    rcases le_total 0 (1 + m * (s * (x - y))) with h | h
    · have := above _ h
      rw [← mul_assoc s s, sign, one_mul, _root_.sub_sub_cancel, ← le_div_iff₀' positive] at this
      nlinarith [sq_nonneg (charlierKernel ν x y n / charlierKernel ν x x n - 1)]
    · linarith [sq_nonneg (charlierKernel ν x y n / charlierKernel ν x x n)]
  · have norm : L (Q * Q) = charlierKernel ν x x n := by
      rw [hQ, sum_mul, map_sum]
      refine sum_congr rfl fun h hh => ?_
      have small := mem_range.1 hh
      rw [mul_sum, map_sum, sum_eq_single_of_mem h hh fun k hk ne => ?_]
      · rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, poisson.orthogonal h h (by omega), ite_eq_left rfl, smul_eq_mul,
          smul_eq_mul, div_mul_cancel₀ _ (by positivity)]
      · have := mem_range.1 hk
        rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, poisson.orthogonal h k (by omega), ite_eq_right ne.symm]
        simp
    rw [map_smul, norm, smul_eq_mul]
    field_simp

end Real
end ConcreteGap
