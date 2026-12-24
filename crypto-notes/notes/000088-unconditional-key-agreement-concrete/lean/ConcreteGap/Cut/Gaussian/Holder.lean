import ConcreteGap.Cut.Gaussian.Drift

/-!
# A Hölder inequality from the heat flow

Suppose that whatever one shift `u` gains for all the functions `F v` together, separate shifts `h v` gain for each of them, at
`Λ` times the price in total. Then the `F v` behave as if each Gaussian entered only `Λ` of them. In each short step of the
flow, the best drift for the sum is exchanged for the separate drifts.
-/

noncomputable section
namespace ConcreteGap.Gaussian
open MeasureTheory Real Matrix Filter Topology

variable {ι V : Type*} [Fintype ι] [Fintype V] {F : V → (ι → ℝ) → ℝ} {B : V → ℝ} {Λ κ s : ℝ}

/-- Every common shift `u` is matched by separate shifts `h v` and payments `k v`, at `Λ` times its price plus `κ`. -/
def ShiftsMatched (Λ κ : ℝ) (F : V → (ι → ℝ) → ℝ) : Prop :=
  ∀ u : ι → ℝ, ∃ (h : V → ι → ℝ) (k : V → ℝ), ∑ v, (h v ⬝ᵥ h v / 2 + k v) ≤ Λ * (u ⬝ᵥ u / 2 + κ) ∧
    ∀ v z (s : ℝ), 0 ≤ s → F v (z + s • u) ≤ F v (z + s • h v) + s * k v

namespace ShiftsMatched

theorem after_flow (matched : ShiftsMatched Λ κ F) (hF : ∀ v, Bounded (B v) (F v)) (t : ℝ) :
    ShiftsMatched Λ κ fun v => flow exp t (F v) := fun u => by
  obtain ⟨h, k, price, gain⟩ := matched u
  refine ⟨h, k, price, fun v z s hs => flow_exp_le_add (hF v) (hF v) (fun w => ?_) t⟩
  simpa only [add_right_comm z w] using gain v (z + w) s hs

/-- A common drift gains no more than the separate exponential means. -/
theorem drift_le (matched : ShiftsMatched Λ κ F) (hF : ∀ v, Bounded (B v) (F v)) (hΛ : 0 < Λ) {δ : ℝ} (hδ : 0 ≤ δ)
    (x u : ι → ℝ) :
    ∫ z, Λ⁻¹ * ∑ v, F v (x + √δ • z + δ • u) ∂stdGaussian ι ≤
      Λ⁻¹ * ∑ v, flow exp δ (F v) x + δ * (u ⬝ᵥ u / 2 + κ) := by
  obtain ⟨h, k, price, gain⟩ := matched u
  have int (v : V) (u : ι → ℝ) := ((hF v).comp fun z : ι → ℝ => x + √δ • z + δ • u).integrable (μ := stdGaussian ι)
  have each (v : V) : ∫ z, F v (x + √δ • z + δ • u) ∂stdGaussian ι ≤ flow exp δ (F v) x + δ * (h v ⬝ᵥ h v / 2 + k v) := by
    have := integral_mono (int v u) ((int v (h v)).fun_add (integrable_const (δ * k v))) fun z => gain v _ δ hδ
    rw [integral_add (int v (h v)) (integrable_const _), integral_const, probReal_univ, one_smul] at this
    linarith [drift_le_flow (hF v) hδ x (h v)]
  have total := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => each v
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at total
  rw [integral_const_mul, integral_finsetSum _ fun v _ => int v u, inv_mul_le_iff₀ hΛ, mul_add, mul_inv_cancel_left₀ hΛ.ne']
  linarith [mul_le_mul_of_nonneg_left price hδ]

/-- One short step, once the flow has run for a time `s`. -/
theorem short_step (matched : ShiftsMatched Λ κ F) (hF : ∀ v, Bounded (B v) (F v)) (hΛ : 0 < Λ) (hs : 0 < s) :
    ∃ M C : ℝ, ∀ δ t x, 0 ≤ δ → M * δ ≤ 1 → s ≤ t →
      flow exp δ (fun x => Λ⁻¹ * ∑ v, flow exp t (F v) x) x ≤ Λ⁻¹ * ∑ v, flow exp (δ + t) (F v) x + δ * (κ + C * δ) := by
  obtain ⟨M, M0, smooth⟩ : ∃ M, 0 < M ∧ ∀ t, s ≤ t → Smooth M fun x => Λ⁻¹ * ∑ v, flow exp t (F v) x := by
    refine ⟨max 1 (|Λ⁻¹| * ∑ v, (exp (2 * B v) + 4 * B v + 1) / s), one_pos.trans_le (le_max_left _ _), fun t ht => ?_⟩
    refine ((Smooth.sum fun v => (smooth_flow (hF v) (hs.trans_le ht)).mono ?_).const_mul _).mono (le_max_right _ _)
    exact div_le_div_of_nonneg_left (by linarith [(hF v).nonneg, exp_pos (2 * B v)]) hs ht
  refine ⟨24 * M, (24 * M) ^ 2 * ∫ z, exp ((z ⬝ᵥ z + |Λ⁻¹| * ∑ v, B v) / 4) ∂stdGaussian ι, fun δ t x hδ short ht => ?_⟩
  have bounded := fun v => bounded_flow exp (hF v) t
  obtain ⟨u, best⟩ := flow_le_drift ((Bounded.sum bounded).const_mul Λ⁻¹) (smooth t ht) M0 hδ short x
  have exchange := (matched.after_flow hF t).drift_le bounded hΛ hδ x u
  simp only [flow_flow (g := exp) (hF _) hδ (hs.le.trans ht)] at exchange
  linarith

/-- Many short steps, whose errors add up to nothing. -/
theorem from_positive_time (matched : ShiftsMatched Λ κ F) (hF : ∀ v, Bounded (B v) (F v)) (hΛ : 0 < Λ) (hs : 0 < s) :
    flow exp 1 (fun x => Λ⁻¹ * ∑ v, flow exp s (F v) x) 0 ≤ Λ⁻¹ * ∑ v, flow exp 1 (flow exp s (F v)) 0 + κ := by
  obtain ⟨M, C, step⟩ := matched.short_step hF hΛ hs
  have bounded (t : ℝ) := (Bounded.sum fun v => bounded_flow exp (hF v) t).const_mul Λ⁻¹
  have steps {δ : ℝ} (hδ : 0 ≤ δ) (short : M * δ ≤ 1) (n : ℕ) (x : ι → ℝ) :
      flow exp (n * δ) (fun x => Λ⁻¹ * ∑ v, flow exp s (F v) x) x ≤
        Λ⁻¹ * ∑ v, flow exp (n * δ + s) (F v) x + n * δ * (κ + C * δ) := by
    induction n generalizing x with
    | zero => simp [flow_zero (g := exp) (bounded s)]
    | succ n ih =>
      have time : 0 ≤ n * δ := by positivity
      rw [show (n + 1 : ℕ) * δ = δ + n * δ by push_cast; ring, ← flow_flow (bounded s) hδ time, add_assoc δ]
      linarith [flow_exp_le_add (bounded_flow exp (bounded s) _) (bounded _) (fun w => ih (x + w)) δ,
        step δ (n * δ + s) x hδ short (by linarith)]
  simp only [flow_flow (g := exp) (hF _) zero_le_one hs.le]
  rw [← sub_nonpos]
  refine ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat C) ?_
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat M).eventually_lt_const one_pos, eventually_gt_atTop 0] with n short n0
  have := steps (δ := (n : ℝ)⁻¹) (by positivity) ((div_eq_mul_inv _ _).ge.trans short.le) n 0
  rw [mul_inv_cancel₀ (Nat.cast_ne_zero.2 n0.ne')] at this
  rw [div_eq_mul_inv]
  linarith

/-- **The Hölder inequality,** for functions that are continuous almost everywhere. -/
theorem holder (matched : ShiftsMatched Λ κ F) (hF : ∀ v, Bounded (B v) (F v)) (hΛ : 0 < Λ)
    (continuous : ∀ v, ∀ᵐ z ∂stdGaussian ι, ContinuousAt (F v) z) :
    ∫ z, exp (Λ⁻¹ * ∑ v, F v z) ∂stdGaussian ι ≤ exp (Λ⁻¹ * ∑ v, log (∫ z, exp (F v z) ∂stdGaussian ι) + κ) := by
  have start (v : V) : ∀ᵐ z ∂stdGaussian ι, Tendsto (fun n : ℕ => flow exp (1 / n) (F v) z) atTop (𝓝 (F v z)) := by
    refine (continuous v).mono fun z hz => ?_
    conv => enter [3]; rw [← flow_zero (g := exp) (hF v)]
    refine tendsto_flow_exp (fun _ => hF v) (hF v) (ae_of_all _ fun y => ?_)
    have path : Continuous fun t : ℝ => z + √t • y := by fun_prop
    have hz' : ContinuousAt (F v) (z + √0 • y) := by simpa using hz
    exact hz'.tendsto.comp ((path.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat 1))
  have left := tendsto_flow_exp (s := fun _ => 1) (t := 1) (x := 0)
    (fun n : ℕ => (Bounded.sum fun v => bounded_flow exp (hF v) (1 / n)).const_mul Λ⁻¹) ((Bounded.sum hF).const_mul Λ⁻¹)
    ((eventually_all.2 start).mono fun z hz => by
      simpa only [sqrt_one, one_smul, zero_add] using (tendsto_finsetSum Finset.univ fun v _ => hz v).const_mul Λ⁻¹)
  have right (v : V) := tendsto_flow_exp (s := fun _ => 1) (t := 1) (x := 0) (fun n : ℕ => bounded_flow exp (hF v) (1 / n))
    (hF v) (by simpa only [sqrt_one, one_smul, zero_add] using start v)
  rw [← apply_flow_one (g := exp) ((Bounded.sum hF).const_mul Λ⁻¹), exp_le_exp]
  simp only [fun v => (apply_flow_one (g := exp) (hF v)).symm, log_exp]
  exact le_of_tendsto_of_tendsto left (((tendsto_finsetSum _ fun v _ => right v).const_mul Λ⁻¹).add_const κ)
    ((eventually_gt_atTop 0).mono fun n n0 => matched.from_positive_time hF hΛ (one_div_pos.2 (Nat.cast_pos.2 n0)))

end ShiftsMatched
end ConcreteGap.Gaussian
