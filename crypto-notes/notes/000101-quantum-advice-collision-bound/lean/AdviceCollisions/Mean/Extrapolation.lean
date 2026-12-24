import AdviceCollisions.Mean.Analysis
import AdviceCollisions.Mean.MixedMean

/-!
# From real weights to complex ones (Lemma 6.16, Step 2)

The memory estimate is about experiments, in which the cluster sizes have positive weights. The weights that we want are complex.
Reaching them costs only a constant factor in the radius, because the weights do not matter at `θ = 0`.

The paper extrapolates each Taylor coefficient by Bernstein's lemma. We apply the proof of that lemma to the whole mean at once.
Let the setting be proportional to `x`, and let the weights be `centre + conj d * x + d / x`. They are real on the unit circle, and
the mean has no singularity at `x = 0`. So the maximum principle carries the bound inside, where the weights are complex.
-/

noncomputable section
namespace AdviceCollisions
open Finset CollisionMemory ComplexConjugate
variable {X Γ Kind : Type} [Fintype X] [DecidableEq X] [Fintype Kind]

variable (Γ Kind) in
/-- A mixing distribution whose weights may be complex. It has to be a little lighter than a real one. -/
structure ComplexMixture where
  weight : Kind → ℂ
  size : Γ → Kind → ℝ
  sum_weight : ∑ m, weight m = 1
  size_pos : ∀ y m, 0 < size y m
  light : ∀ y, ∑ m, ‖weight m‖ * Real.exp (size y m / 5) ≤ 3 / 2

variable [Nonempty Γ]

/-- The complex weights lie on an analytic disk whose boundary consists of mixing distributions. -/
theorem ComplexMixture.exists_disk (q : ComplexMixture Γ Kind) : ∃ centre d : Kind → ℂ, ∑ m, d m = 0 ∧
    (∀ m, centre m + conj (d m) * (1 / 6) + d m / (1 / 6) = q.weight m) ∧
    ∀ x : ℂ, ‖x‖ = 1 → ∃ p : Mixture Γ Kind, p.size = q.size ∧ ∀ m, centre m + conj (d m) * x + d m / x = p.weight m := by
  have heavy (y : Γ) (m : Kind) : 1 ≤ Real.exp (q.size y m / 5) := Real.one_le_exp (by linarith [q.size_pos y m])
  have total_ge : 1 ≤ ∑ m, ‖q.weight m‖ := by simpa [q.sum_weight] using norm_sum_le univ q.weight
  have total_le : ∑ m, ‖q.weight m‖ ≤ 3 / 2 :=
    (sum_le_sum fun m _ => le_mul_of_one_le_right (norm_nonneg _) (heavy (Classical.arbitrary Γ) m)).trans (q.light _)
  -- The centre is the distribution that is proportional to the moduli of the weights.
  obtain ⟨centre, sum_centre, between⟩ : ∃ centre : Kind → ℝ, ∑ m, centre m = 1 ∧
      ∀ m, 0 ≤ centre m ∧ centre m ≤ ‖q.weight m‖ ∧ ‖q.weight m‖ / (3 / 2) ≤ centre m :=
    ⟨fun m => ‖q.weight m‖ / ∑ m, ‖q.weight m‖, by rw [← sum_div, div_self (by linarith)], fun m =>
      ⟨div_nonneg (norm_nonneg _) (by linarith), div_le_self (norm_nonneg _) total_ge,
        div_le_div_of_nonneg_left (norm_nonneg _) (by linarith) total_le⟩⟩
  obtain ⟨d, hd⟩ : ∃ d : Kind → ℂ, ∀ m, d m = (216 * (q.weight m - centre m) - 6 * conj (q.weight m - centre m)) / 1295 :=
    ⟨_, fun _ => rfl⟩
  have balanced : ∑ m, d m = 0 := by
    have same : ∑ m, (q.weight m - centre m) = 0 := by
      rw [sum_sub_distrib, q.sum_weight, ← Complex.ofReal_sum, sum_centre, Complex.ofReal_one, sub_self]
    simp only [hd]
    rw [← sum_div, sum_sub_distrib, ← mul_sum, ← mul_sum, ← map_sum, same]
    simp
  have short (m : Kind) : 2 * ‖d m‖ ≤ centre m := by
    have outer := norm_sub_le (216 * (q.weight m - centre m)) (6 * conj (q.weight m - centre m))
    have inner := norm_sub_le (q.weight m) (centre m)
    rw [Complex.norm_of_nonneg (between m).1] at inner
    simp only [hd, norm_mul, norm_div, Complex.norm_conj, Complex.norm_ofNat] at outer ⊢
    linarith [(between m).1, (between m).2.2]
  refine ⟨fun m => centre m, d, balanced, fun m => ?_, fun x unit => ?_⟩
  · simp only [hd, map_div₀, map_sub, map_mul, map_ofNat, Complex.conj_conj, Complex.conj_ofReal]
    ring
  have close (m : Kind) := abs_le.1 ((Complex.abs_re_le_norm (conj (d m) * x)).trans_eq (by simp [unit]) : _ ≤ ‖d m‖)
  have total : ∑ m, (centre m + 2 * (conj (d m) * x).re) = 1 := by
    rw [sum_add_distrib, sum_centre, ← mul_sum, ← Complex.re_sum, ← sum_mul, ← map_sum, balanced]
    simp
  refine ⟨⟨fun m => centre m + 2 * (conj (d m) * x).re, q.size, fun m => by linarith [(close m).1, short m], total, q.size_pos,
    fun y => ?_⟩, rfl, fun m => ?_⟩
  · have excess := sum_le_sum fun m (_ : m ∈ univ) => mul_le_mul_of_nonneg_right
      (by linarith [(close m).2, short m, (between m).2.1] : centre m + 2 * (conj (d m) * x).re ≤ 2 * ‖q.weight m‖)
      (sub_nonneg.2 (heavy y m))
    simp only [mul_sub, mul_one, sum_sub_distrib, mul_assoc (2 : ℝ), ← mul_sum] at excess
    linarith [q.light y]
  · rw [Complex.ofReal_add, ← Complex.add_conj, map_mul, Complex.conj_conj, div_eq_mul_inv, Complex.inv_eq_conj unit, add_assoc]

variable [Fintype Γ] [LinearOrder Γ] {c : Clusters Γ} {φ : (X → Γ) → ℂ}

variable (c φ) in
/-- At `θ = 0` all sizes of cluster have the same effect. So the weights may have a simple pole there. -/
theorem exists_entire_mixedMean (size : Γ → Kind → ℝ) (s : ℂ) (centre e : Kind → ℂ) {d : Kind → ℂ} (balanced : ∑ m, d m = 0) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ x ≠ 0, F x = mixedMean c size (fun m => centre m + e m * x + d m / x) (s * x) φ := by
  have exponent (y : Γ) (n : ℂ) : ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      ∀ x ≠ 0, F x = ∑ m, c.rate y * (centre m + e m * x + d m / x) * expSlope (size y m * (s * x)) n := by
    have entire (m : Kind) : Differentiable ℂ fun x => expSlope (size y m * (s * x)) n := by fun_prop
    refine ⟨_, .fun_sum (u := univ) fun m _ => (((by fun_prop : Differentiable ℂ fun x => centre m + e m * x).fun_mul
      (entire m)).fun_add ((differentiable_dslope (entire m) 0).const_mul (d m))).const_mul (c.rate y : ℂ), fun x ne => ?_⟩
    rw [← sub_eq_zero, ← sum_sub_distrib, ← zero_mul (-(c.rate y * n / x))]
    conv_rhs => rw [← balanced, sum_mul]
    refine sum_congr rfl fun m _ => ?_
    simp only [zero_mul, dslope_of_ne _ ne, slope_def_field, mul_zero, expSlope_zero_left]
    ring
  choose F entire eq using exponent
  refine ⟨fun x => ∑ a, hat φ a * (c.prior a * Complex.exp (∑ y, F y (-(exposed a y).card) x)), by fun_prop, fun x ne => ?_⟩
  simp only [mixedMean, eq _ _ x ne]

variable (c φ) in
/-- For every mixing distribution, the mean of `φ` is at most `C` at the settings with `|θ²| = R`. -/
def BoundedOnMixtures (R C : ℝ) : Prop :=
  ∀ (Kind : Type) [Fintype Kind] (p : Mixture Γ Kind) (s : ℂ), ‖s‖ = R → ‖mixedMean c p.size (fun m => p.weight m) s φ‖ ≤ C

/-- **The same bound holds for complex weights,** on a circle that is six times smaller. -/
theorem BoundedOnMixtures.extrapolate {s : ℂ} {C : ℝ} (bounded : BoundedOnMixtures c φ (6 * ‖s‖) C) (q : ComplexMixture Γ Kind) :
    ‖mixedMean c q.size q.weight s φ‖ ≤ C := by
  obtain ⟨centre, d, balanced, inside, boundary⟩ := q.exists_disk
  obtain ⟨F, entire, eq⟩ := exists_entire_mixedMean c φ q.size (6 * s) centre (fun m => conj (d m)) balanced
  have maximum : ‖F (1 / 6)‖ ≤ C := by
    refine norm_le_of_circle (R := 1) entire (fun x unit => ?_) (by norm_num)
    obtain ⟨p, size, weight⟩ := boundary x unit
    simp only [eq x (norm_pos_iff.1 (unit ▸ one_pos)), weight, ← size]
    exact bounded Kind p _ (by simp [unit])
  rw [eq _ (by norm_num), show 6 * s * (1 / 6) = s by ring] at maximum
  simpa only [inside] using maximum

end AdviceCollisions
