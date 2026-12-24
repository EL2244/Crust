import CircularFlows.Electrical.Determinant
import CircularFlows.Electrical.Limit

/-! # A current of least energy is small on every edge

This is the heart of the paper: Lemmas 3.2 and 3.3, for any integer vectors, as in Section 7. For a graph, the bases are the
spanning trees.

1. Among the currents with a given boundary modulo 1, the one of least energy carries at most half of its share on each edge.
2. Pick a basis at random. If every basis has positive probability, then for some conductances the share of each edge is the
   probability that it is picked.
3. By passing to a limit, this condition is dropped: for any random basis, currents bounded by half of these probabilities attain
   every boundary modulo 1. -/

noncomputable section

namespace CircularFlows
open Finset Matrix Real

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {b : ι → κ → ℤ} {c w : ι → ℝ}

/-! ## 1. Least energy -/

/-- **Lemma 3.2.** Every boundary is attained modulo 1 by a current that carries at most half of its share on each edge. -/
theorem attainsAll_share (hL : (laplacian b c).PosDef) (hc : ∀ i, 0 < c i) : AttainsAll b (share b c) := by
  intro y
  obtain ⟨n, mem, least⟩ := exists_least_energy hL (.span ℤ (Set.range b)) y
  refine ⟨fun i => c i * voltage b c (y + toReal n) i, fun i => ?_, n, mem, sum_current hL _⟩
  -- Sending `t` more units between the ends of the edge keeps the boundary modulo 1, so it saves no energy.
  have no_saving (t : ℤ) : 0 ≤ 2 * t * voltage b c (y + toReal n) i + t ^ 2 * resistance b c i := by
    have := least (n + t • b i) (add_mem mem (Submodule.smul_mem _ t (Submodule.subset_span ⟨i, rfl⟩)))
    rw [show y + toReal (n + t • b i) = y + toReal n + (t : ℝ) • toReal (b i) by ext; simp [toReal, add_assoc],
      energy_add_smul hL] at this
    rw [voltage, resistance]
    linarith
  have small : |voltage b c (y + toReal n) i| ≤ resistance b c i / 2 := by
    have forward := no_saving 1
    have backward := no_saving (-1)
    push_cast at forward backward
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_of_pos (hc i), share, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left small (hc i).le

/-! ## 2. Choosing the conductances -/

/-- The function `F` of Lemma 3.3. The conductances are the exponentials of `x`. -/
def mismatch (b : ι → κ → ℤ) (w x : ι → ℝ) : ℝ := log (laplacian b (exp ∘ x)).det - w ⬝ᵥ x

/-- Where the mismatch is least, its derivatives vanish, and this says that the shares are the numbers `w`. -/
theorem share_eq_of_least [Nonempty (Bases b)] {x : ι → ℝ} (least : ∀ y, mismatch b w x ≤ mismatch b w y) (i : ι) :
    share b (exp ∘ x) i = w i := by
  classical
  have hL (y : ι → ℝ) : (laplacian b (exp ∘ y)).PosDef := laplacian_posDef fun _ => exp_pos _
  -- Adding `t` to `x i` raises the mismatch by `φ t`.
  let φ (t : ℝ) := log (1 + (exp t - 1) * share b (exp ∘ x) i) - w i * t
  have raise (t : ℝ) : mismatch b w (x + Pi.single i t) = mismatch b w x + φ t := by
    have det := det_laplacian_update (hL x) i (exp t)
    rw [show Function.update (exp ∘ x) i (exp t * (exp ∘ x) i) = exp ∘ (x + Pi.single i t) by
      ext j; by_cases h : j = i <;> simp [h, Real.exp_add, mul_comm]] at det
    rw [mismatch, mismatch, det, log_mul (hL x).det_pos.ne' (right_ne_zero_of_mul (det ▸ (hL _).det_pos.ne')), dotProduct_add,
      dotProduct_single]
    ring
  have minimum : IsLocalMin φ 0 := .of_forall fun t => by simpa [φ] using (least _).trans_eq (raise t)
  have derivative := (((((hasDerivAt_exp 0).sub_const 1).mul_const (share b (exp ∘ x) i)).const_add 1).log (by simp)).fun_sub
    ((hasDerivAt_id' (0 : ℝ)).const_mul (w i))
  simpa [sub_eq_zero] using minimum.hasDerivAt_eq_zero derivative

/-- A sum of exponentials attains its minimum on a subspace where some positive combination of the coordinates vanishes. -/
theorem exists_isMinOn_sum_exp {τ : Type} [Fintype τ] (W : Submodule ℝ (τ → ℝ)) {p D : τ → ℝ} (hp : ∀ t, 0 < p t)
    (hD : ∀ t, 0 < D t) (zero : ∀ a ∈ W, ∑ t, p t * a t = 0) : ∃ a ∈ W, IsMinOn (fun a => ∑ t, D t * exp (a t)) W a := by
  let U (t : τ) := (∑ s, D s) / D t
  refine ContinuousOn.exists_isMinOn' (by fun_prop) W.closed_of_finiteDimensional W.zero_mem
    (Filter.eventually_inf_principal.2 ?_)
  filter_upwards [(isCompact_Icc (a := fun t => U t - (∑ s, p s * U s) / p t) (b := U)).compl_mem_cocompact] with a outside mem
  by_contra! small
  simp only [Pi.zero_apply, Real.exp_zero, mul_one] at small
  -- Where the sum is smaller than at zero, the coordinates are bounded above, and so also below.
  have above (t) : a t ≤ U t := (le_div_iff₀' (hD t)).2 <|
    calc D t * a t ≤ D t * exp (a t) := mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (a t)]) (hD t).le
      _ ≤ ∑ s, D s * exp (a s) := single_le_sum (fun s _ => (mul_pos (hD s) (exp_pos (a s))).le) (mem_univ t)
      _ ≤ ∑ s, D s := small.le
  refine outside ⟨fun t => sub_le_comm.1 ((le_div_iff₀' (hp t)).2 ?_), above⟩
  calc p t * (U t - a t) ≤ ∑ s, p s * (U s - a s) :=
        single_le_sum (fun s _ => mul_nonneg (hp s).le (sub_nonneg.2 (above s))) (mem_univ t)
    _ = ∑ s, p s * U s := by simp [mul_sub, zero a mem]

/-- The probability that `i` lies in a random basis with the distribution `p`. -/
def marginals (p : Bases b → ℝ) : ι → ℝ := ∑ T, p T • Set.indicator T.1 1

/-- The mismatch attains its minimum. By the matrix-tree theorem it is the logarithm of a sum of exponentials, one for each basis,
and under `p` the exponents have mean zero. -/
theorem exists_least_mismatch [Nonempty (Bases b)] {p : Bases b → ℝ} (pos : ∀ T, 0 < p T) (one : ∑ T, p T = 1) :
    ∃ x, ∀ y, mismatch b (marginals p) x ≤ mismatch b (marginals p) y := by
  classical
  obtain ⟨Δ, ne, det⟩ := exists_det_laplacian_eq b
  -- `A *ᵥ x` lists the exponents a_T = x(T) - w · x.
  let A : Matrix (Bases b) ι ℝ := of fun T => Set.indicator T.1 1 - marginals p
  have form (x : ι → ℝ) : exp (mismatch b (marginals p) x) = ∑ T, Δ T ^ 2 * exp ((A *ᵥ x) T) := by
    have exponent (T) : (A *ᵥ x) T = ∑ i ∈ T.1, x i - marginals p ⬝ᵥ x := by
      simp [A, mulVec, dotProduct, sub_mul, Set.indicator_apply]
    rw [mismatch, exp_sub, exp_log (laplacian_posDef (c := exp ∘ x) fun _ => exp_pos _).det_pos, det, sum_div]
    simp only [exponent, exp_sub, Real.exp_sum, mul_div_assoc, Function.comp_apply]
  have zero : p ᵥ* A = 0 := by
    rw [vecMul_eq_sum]
    change ∑ T, p T • (Set.indicator T.1 1 - marginals p) = 0
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, one, one_smul]
    exact sub_self _
  obtain ⟨_, ⟨x, rfl⟩, least⟩ := exists_isMinOn_sum_exp (LinearMap.range A.mulVecLin) pos (fun T => sq_pos_of_ne_zero (ne T))
    (by rintro _ ⟨x, rfl⟩; exact (dotProduct_mulVec p A x).trans (by simp [zero]))
  exact ⟨x, fun y => by rw [← exp_le_exp, form, form]; exact least ⟨y, rfl⟩⟩

/-- **Lemma 3.3.** If every basis has positive probability, then for some conductances the shares are the marginals. -/
theorem exists_conductances {p : Bases b → ℝ} (pos : ∀ T, 0 < p T) (one : ∑ T, p T = 1) :
    ∃ c : ι → ℝ, (∀ i, 0 < c i) ∧ share b c = marginals p := by
  have : Nonempty (Bases b) := univ_nonempty_iff.1 (nonempty_of_sum_ne_zero (ne_zero_of_eq_one one))
  obtain ⟨x, least⟩ := exists_least_mismatch pos one
  exact ⟨exp ∘ x, fun _ => exp_pos _, funext (share_eq_of_least least)⟩

/-! ## 3. The limit -/

omit [Fintype κ] [DecidableEq κ] in
/-- The points of the base polytope are the marginals of the random bases. -/
theorem basePolytope_subset : basePolytope b ⊆ marginals '' stdSimplex ℝ (Bases b) := by
  classical
  refine convexHull_min ?_ ((convex_stdSimplex ℝ _).linear_image (Fintype.linearCombination ℝ _))
  rintro _ ⟨T, hT, rfl⟩
  exact ⟨_, single_mem_stdSimplex ℝ ⟨T, hT⟩, by simp [marginals, Pi.single_apply]⟩

/-- **Intervals whose lengths form a point of the base polytope attain every boundary modulo 1.** -/
theorem attainsAll_of_mem_basePolytope (hw : w ∈ basePolytope b) : AttainsAll b w := by
  obtain ⟨p, ⟨nonneg, one⟩, rfl⟩ := basePolytope_subset hw
  have : Nonempty (Bases b) := univ_nonempty_iff.1 (nonempty_of_sum_ne_zero (ne_zero_of_eq_one one))
  refine .of_forall_add fun ε hε => ?_
  -- Spread an extra weight ε evenly over all the bases.
  obtain ⟨δ, pos, total⟩ : ∃ δ > 0, ∑ _ : Bases b, δ = ε :=
    ⟨ε / Fintype.card (Bases b), by positivity, by rw [sum_const, card_univ, nsmul_eq_mul]; field_simp⟩
  obtain ⟨c, hc, shares⟩ := exists_conductances (p := fun T => (p T + δ) / (1 + ε))
    (fun T => by have := nonneg T; positivity) (by rw [← sum_div, sum_add_distrib, one, total]; field_simp)
  refine (attainsAll_share (laplacian_posDef hc) hc).mono fun i => ?_
  have term (T : Bases b) : (p T + δ) / (1 + ε) * Set.indicator T.1 1 i ≤ p T * Set.indicator T.1 1 i + δ := by
    by_cases h : i ∈ T.1
    · simpa [h] using div_le_self (add_nonneg (nonneg T) pos.le) (le_add_of_nonneg_right hε.le)
    · simpa [h] using pos.le
  simpa only [shares, marginals, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, total]
    using sum_le_sum (s := univ) fun T _ => term T

end CircularFlows
