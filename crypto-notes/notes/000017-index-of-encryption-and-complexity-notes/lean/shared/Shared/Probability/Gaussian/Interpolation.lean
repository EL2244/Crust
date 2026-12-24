import Shared.Probability.Gaussian.Vector

/-!
# Gaussian interpolation

Integration by parts for a correlated Gaussian vector `A x`, and the rate at which the mean of a smooth function changes
when `A` moves.
-/

noncomputable section

open Set Filter Topology MeasureTheory Real Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- `u` has the partial derivatives `g i`, in the sense that the chain rule holds along every curve. -/
def HasGradient (u : (ι → ℝ) → ℝ) (g : ι → (ι → ℝ) → ℝ) : Prop :=
  ∀ (c : ℝ → ι → ℝ) (c' : ι → ℝ) (t : ℝ), (∀ i, HasDerivAt (fun s => c s i) (c' i) t) →
    HasDerivAt (fun s => u (c s)) (∑ i, c' i * g i (c t)) t

variable {u : (ι → ℝ) → ℝ} {g : ι → (ι → ℝ) → ℝ}

/-- A Fréchet derivative gives the partial derivatives. -/
theorem HasGradient.of_hasFDerivAt [DecidableEq ι] {u' : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ} (h : ∀ x, HasFDerivAt u (u' x) x) :
    HasGradient u fun i x => u' x (Pi.single i 1) := fun c c' t hc => by
  refine ((h (c t)).comp_hasDerivAt t (hasDerivAt_pi.2 hc)).congr_deriv ?_
  conv_lhs => rw [pi_eq_sum_univ' c']
  simp only [map_sum, _root_.map_smul, smul_eq_mul]

/-- Gaussian integration by parts: `E[Y u(G)] = ∑ Cov(Y, Gᵢ) E[∂ᵢu(G)]`, for `Y = ⟨a, x⟩` and `G = A x`. -/
theorem HasGradient.integral_dotProduct_mul (h : HasGradient u g) (mu : Measurable u) (hu : ExpGrowth u)
    (cg : ∀ i, Continuous (g i)) (hg : ∀ i, ExpGrowth (g i)) (a : κ → ℝ) (A : Matrix ι κ ℝ) :
    ∫ x, (a ⬝ᵥ x) * u (A *ᵥ x) ∂stdGaussian κ = ∑ i, (A *ᵥ a) i * ∫ x, g i (A *ᵥ x) ∂stdGaussian κ := by
  classical
  have mg (i : ι) : Measurable (g i) := (cg i).measurable
  have cA : Continuous fun x : κ → ℝ => A *ᵥ x := by fun_prop
  have one (k : κ) : ∫ x, x k * u (A *ᵥ x) ∂stdGaussian κ = ∑ i, A i k * ∫ x, g i (A *ᵥ x) ∂stdGaussian κ := by
    rw [integral_mul_stdGaussian k (f := fun x => u (A *ᵥ x)) (f' := fun x => ∑ i, A i k * g i (A *ᵥ x)) (fun x => ?_) (by fun_prop)
      (continuous_finsetSum _ fun i _ => continuous_const.mul ((cg i).comp cA)) (by fun_prop) (by fun_prop),
      integral_finsetSum _ fun i _ => by integrable_by_growth]
    · simp only [integral_const_mul]
    · have coordinate (l : κ) : HasDerivAt (fun y => Function.update x k y l) (if l = k then 1 else 0) (x k) := by
        rcases eq_or_ne l k with rfl | ne
        · simpa using hasDerivAt_id' (x l)
        · simpa [ne] using hasDerivAt_const (x k) (x l)
      simpa using h (fun y => A *ᵥ Function.update x k y) (A · k) (x k) fun i =>
        (HasDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) => (coordinate l).const_mul (A i l)).congr_deriv (by simp)
  have row (i : ι) : (A *ᵥ a) i = ∑ k, A i k * a k := rfl
  simp only [row, dotProduct, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ fun k _ => by integrable_by_growth, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, one, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

/-- Differentiating a Gaussian mean in a parameter of the matrix. -/
theorem HasGradient.hasDerivAt_integral (h : HasGradient u g) (mu : Measurable u) (hu : ExpGrowth u)
    (mg : ∀ i, Measurable (g i)) (hg : ∀ i, ExpGrowth (g i)) {A A' : ℝ → Matrix ι κ ℝ} {t : ℝ}
    (deriv : ∀ᶠ s in 𝓝 t, ∀ i k, HasDerivAt (A · i k) (A' s i k) s) (cont : ∀ i k, ContinuousAt (A' · i k) t) :
    HasDerivAt (fun s => ∫ x, u (A s *ᵥ x) ∂stdGaussian κ) (∫ x, ∑ i, (A' t i ⬝ᵥ x) * g i (A t *ᵥ x) ∂stdGaussian κ) t := by
  have bounded {B : ℝ → Matrix ι κ ℝ} (cont : ∀ i k, ContinuousAt (B · i k) t) :
      ∃ N : (κ → ℝ) → ℝ, Measurable N ∧ LinearGrowth N ∧ ∀ᶠ s in 𝓝 t, ∀ x, ‖B s *ᵥ x‖ ≤ N x := by
    refine ⟨fun x => ∑ i, ∑ k, (|B t i k| + 1) * |x k|, by fun_prop, by fun_prop, ?_⟩
    filter_upwards [eventually_all.2 fun i => eventually_all.2 fun k =>
      (Tendsto.abs (cont i k)).eventually_lt_const (lt_add_one _)] with s near x
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => le_trans ?_
      (Finset.single_le_sum (f := fun i => ∑ k, (|B t i k| + 1) * |x k|) (fun _ _ => by positivity) (Finset.mem_univ i))
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ =>
      (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right (near i k).le (abs_nonneg _)))
  obtain ⟨N, mN, hN, le⟩ := bounded fun i k => (deriv.self_of_nhds i k).continuousAt
  obtain ⟨N', mN', hN', le'⟩ := bounded cont
  obtain ⟨l, r, mem, near⟩ := mem_nhds_iff_exists_Ioo_subset.1 (deriv.and (le.and le'))
  choose C C0 hC using hg
  refine MeasureTheory.hasDerivAt_integral (F' := fun s x => ∑ i, (A' s i ⬝ᵥ x) * g i (A s *ᵥ x))
    (g := fun x => ∑ i, N' x * exp (C i * (1 + N x))) mem (by fun_prop) (by integrable_by_growth) (by integrable_by_growth)
    (fun s hs x => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_))
    fun s hs x => h (fun s => A s *ᵥ x) _ s fun i => HasDerivAt.fun_sum fun k _ => ((near hs).1 i k).mul_const (x k)
  obtain ⟨-, le, le'⟩ := near hs
  rw [abs_mul]
  exact mul_le_mul ((norm_le_pi_norm (A' s *ᵥ x) i).trans (le' x))
    ((hC i _).trans (exp_le_exp.2 (mul_le_mul_of_nonneg_left (add_le_add le_rfl (le x)) (C0 i)))) (abs_nonneg _)
    ((norm_nonneg _).trans (le' x))

/-- The Gaussian interpolation formula. The symmetric part of `A' Aᵀ` is half the derivative of the covariance `A Aᵀ`. -/
theorem HasGradient.gaussian_interpolation {H : ι → ι → (ι → ℝ) → ℝ} (h : HasGradient u g) (h' : ∀ i, HasGradient (g i) (H i))
    (mu : Measurable u) (hu : ExpGrowth u) (mg : ∀ i, Measurable (g i)) (hg : ∀ i, ExpGrowth (g i))
    (cH : ∀ i j, Continuous (H i j)) (hH : ∀ i j, ExpGrowth (H i j)) {A A' : ℝ → Matrix ι κ ℝ} {t : ℝ}
    (deriv : ∀ᶠ s in 𝓝 t, ∀ i k, HasDerivAt (A · i k) (A' s i k) s) (cont : ∀ i k, ContinuousAt (A' · i k) t) :
    HasDerivAt (fun s => ∫ x, u (A s *ᵥ x) ∂stdGaussian κ)
      (∑ i, ∑ j, (A' t * (A t)ᵀ) i j * ∫ x, H i j (A t *ᵥ x) ∂stdGaussian κ) t := by
  refine (h.hasDerivAt_integral mu hu mg hg deriv cont).congr_deriv ?_
  rw [integral_finsetSum _ fun i _ => by integrable_by_growth]
  refine Finset.sum_congr rfl fun i _ => ((h' i).integral_dotProduct_mul (mg i) (hg i) (cH i) (hH i) _ _).trans ?_
  exact Finset.sum_congr rfl fun j _ => congrArg (· * _) (dotProduct_comm _ _)
