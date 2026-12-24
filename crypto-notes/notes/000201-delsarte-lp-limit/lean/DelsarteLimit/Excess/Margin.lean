import DelsarteLimit.Excess.Terms
import DelsarteLimit.Excess.Uniformity

/-! # Near the real axis, `1 + t` outweighs `1 - t` by a fixed margin

A folded term has a right half and a left half, and we need to know which of them decides its sign at a saddle. On the
real axis this comes down to a few strict inequalities. By compactness they hold within a distance `a` of the axis, with
`a` to spare. This one constant serves for all the estimates of Sections 10 and 11. -/

open Set Real Filter Topology Metric

namespace DelsarteLimit.Sheet

variable (U : Sheet)

/-- The inequalities that hold on the quarter disc and continue to hold a little beyond its corners. -/
structure Tame (a : ℝ) (q : ℂ) : Prop where
  pos : ∀ e, 0 < ‖U.P₁ e q‖
  le : ∀ e, ‖U.P₁ e q‖ ≤ ‖U.P₀ e q‖
  bounded : ∀ ν ∈ Icc (-1) 1, a * ‖U.right ν q‖ ≤ 1 / 2

/-- The inequalities that hold near the real axis, where `0 < z < 1`. -/
structure NearlyReal (a : ℝ) (q : ℂ) : Prop extends U.Tame a q where
  /-- `|z|` is bounded away from `1`. -/
  ratio : ‖U.P₁ .outer q‖ ≤ exp (-a) * ‖U.P₀ .outer q‖
  /-- The factor of the right half outweighs that of the left. -/
  right : ∀ ν ∈ Icc (-1) 1, a + ‖U.left ν q‖ ≤ (U.right ν q).re
  /-- The factor of the left half outweighs `z` times itself. -/
  left : ∀ ν ∈ Icc (-1) 1, a + ‖U.left ν q‖ * (‖U.P₁ .outer q‖ / ‖U.P₀ .outer q‖) ≤ (U.left ν q).re

/-- The constant `a` is small enough. -/
structure Margin (a : ℝ) : Prop where
  pos : 0 < a
  le_ρ : a ≤ U.ρ
  tame : ∀ q ∈ quarter, U.Tame a q
  nearlyReal : ∀ x ∈ Icc (0 : ℝ) 1, ∀ q ∈ ball (x : ℂ) a, U.NearlyReal a q

theorem norm_P₁_lt (e : Edge) {x : ℝ} (hx : x ∈ Icc 0 1) : ‖U.P₁ e x‖ < ‖U.P₀ e x‖ := by
  have pos := U.norm_P₁_pos e.other (ofReal_mem_quarter hx)
  rw [(U.norm_P₀_other e hx).2] at pos
  nlinarith [rpow_pos_of_pos two_pos (-U.rate e)]

theorem ofReal_norm_P₀ (e : Edge) {x : ℝ} (hx : x ∈ Icc 0 1) : (‖U.P₀ e x‖ : ℂ) = U.P₀ e x := by
  have h := U.ofReal_norm_P₁ e.other hx
  rw [(U.norm_P₀_other e hx).2, U.P₁_other, Complex.ofReal_mul, Complex.ofReal_sub, U.ofReal_norm_P₁ e hx] at h
  simpa using mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by positivity)) h

/-- On the real axis both factors are positive. -/
theorem re_right {x : ℝ} (hx : x ∈ Icc 0 1) (ν : ℝ) :
    (U.right ν x).re = ‖U.right ν x‖ ∧ (U.left ν x).re = ‖U.left ν x‖ := by
  rw [right, left, ← U.regular_turn.ofReal_re U.ρ_pos hx, ← U.ofReal_norm_P₀ _ hx, ← U.ofReal_norm_P₁ _ hx]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.ofReal_re, Complex.norm_real]
  exact ⟨(norm_of_nonneg (by positivity)).symm, (norm_of_nonneg (by positivity)).symm⟩

/-- The inequalities are strict at a real point, and so they hold near it. -/
theorem eventually_nearlyReal {ι : Type} {l : Filter ι} {a : ι → ℝ} {q : ι → ℂ} {x : ℝ} (hx : x ∈ Icc 0 1)
    (ha : Tendsto a l (𝓝 0)) (hq : Tendsto q l (𝓝 x)) : ∀ᶠ i in l, U.NearlyReal (a i) (q i) := by
  have mem := ofReal_mem_quarter hx
  have lim₀ (e) := ((U.regular₀ e).continuousAt U.ρ_pos hx).tendsto.comp hq
  have lim₁ (e) := ((U.regular₁ e).continuousAt U.ρ_pos hx).tendsto.comp hq
  have pos (e) := tendsto_const_nhds.eventually_lt (lim₁ e).norm (U.norm_P₁_pos e mem)
  have lt (e) := (lim₁ e).norm.eventually_lt (lim₀ e).norm (U.norm_P₁_lt e hx)
  have ratio := (lim₁ .outer).norm.eventually_lt (((continuous_exp.tendsto _).comp ha.neg).mul (lim₀ .outer).norm)
    (by simpa using U.norm_P₁_lt _ hx)
  -- Those that involve `ν` hold uniformly, as `ν` ranges over a compact set.
  have uniform : ∀ᶠ i in l, ∀ ν ∈ Icc (-1) 1, a i * ‖U.right ν (q i)‖ < 1 / 2 ∧
      a i + ‖U.left ν (q i)‖ < (U.right ν (q i)).re ∧
      a i + ‖U.left ν (q i)‖ * (‖U.P₁ .outer (q i)‖ / ‖U.P₀ .outer (q i)‖) < (U.left ν (q i)).re := by
    refine eventually_forall_of_local isCompact_Icc fun ν _ => ?_
    have fst : Tendsto Prod.fst (l ×ˢ 𝓝 ν) l := tendsto_fst
    have power := (Complex.continuous_exp.tendsto _).comp (((Complex.continuous_ofReal.tendsto ν).comp tendsto_snd).mul
      ((U.regular_turn.continuousAt U.ρ_pos hx).tendsto.comp (hq.comp fst)))
    have r : Tendsto (fun z : ι × ℝ => U.right z.2 (q z.1)) _ (𝓝 (U.right ν x)) := power.mul ((lim₀ .outer).comp fst)
    have s : Tendsto (fun z : ι × ℝ => U.left z.2 (q z.1)) _ (𝓝 (U.left ν x)) := power.mul ((lim₁ .outer).comp fst)
    have ha := ha.comp fst
    have power_pos := norm_pos_iff.2 (Complex.exp_ne_zero (ν * U.turn x))
    refine ((ha.mul r.norm).eventually_lt tendsto_const_nhds (by simp)).and
      (((ha.add s.norm).eventually_lt ((Complex.continuous_re.tendsto _).comp r) ?_).and
      ((ha.add (s.norm.mul
        (((lim₁ .outer).norm.div (lim₀ .outer).norm (U.norm_P₀_pos _ mem).ne').comp fst))).eventually_lt
        ((Complex.continuous_re.tendsto _).comp s) ?_))
    · rw [zero_add, (U.re_right hx ν).1, left, right, norm_mul, norm_mul]
      exact mul_lt_mul_of_pos_left (U.norm_P₁_lt _ hx) power_pos
    · rw [zero_add, (U.re_right hx ν).2, left, norm_mul]
      exact mul_lt_of_lt_one_right (mul_pos power_pos (U.norm_P₁_pos _ mem))
        ((div_lt_one (U.norm_P₀_pos _ mem)).2 (U.norm_P₁_lt _ hx))
  filter_upwards [pos .inner, pos .outer, lt .inner, lt .outer, ratio, uniform] with i p₁ p₂ l₁ l₂ ratio h
  exact ⟨⟨fun e => by cases e; exacts [p₁, p₂], fun e => by cases e; exacts [l₁.le, l₂.le], fun ν hν => (h ν hν).1.le⟩,
    ratio.le, fun ν hν => (h ν hν).2.1.le, fun ν hν => (h ν hν).2.2.le⟩

theorem eventually_tame : ∀ᶠ a in 𝓝[>] 0, ∀ q ∈ quarter, U.Tame a q := by
  obtain ⟨C, hC⟩ := isCompact_quarter.exists_bound_of_continuousOn U.regular_turn.1
  obtain ⟨D, hD⟩ := isCompact_quarter.exists_bound_of_continuousOn (U.regular₀ .outer).1
  have small :=
    ((tendsto_id (x := 𝓝 (0 : ℝ))).mul_const (exp C * D)).eventually_lt (tendsto_const_nhds (x := 1 / 2)) (by simp)
  filter_upwards [nhdsWithin_le_nhds small, self_mem_nhdsWithin] with a small (pos : 0 < a) q hq
  refine ⟨fun e => U.norm_P₁_pos e hq, fun e => U.norm_le e q hq, fun ν hν => le_trans ?_ small.le⟩
  have : (ν * U.turn q).re ≤ C := (Complex.re_le_norm _).trans (by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (by simpa using abs_le.2 hν)).trans (hC q hq))
  have := hD q hq
  rw [right, norm_mul, Complex.norm_exp, id]
  gcongr

/-- Some constant is small enough. -/
theorem exists_margin : ∃ a, U.Margin a := by
  have near : ∀ᶠ z : ℝ × ℂ in 𝓝 0 ×ˢ 𝓝 0, ∀ x ∈ Icc (0 : ℝ) 1, U.NearlyReal z.1 (z.2 + x) :=
    eventually_forall_of_local isCompact_Icc fun x hx => U.eventually_nearlyReal hx (tendsto_fst.comp tendsto_fst) (by
      simpa using ((tendsto_snd (f := 𝓝 (0 : ℝ)) (g := 𝓝 (0 : ℂ))).comp tendsto_fst).add
        ((Complex.continuous_ofReal.tendsto x).comp tendsto_snd))
  obtain ⟨p, hp, p', hp', good⟩ := eventually_prod_iff.1 near
  obtain ⟨ε, hε, ball⟩ := Metric.eventually_nhds_iff.1 hp'
  obtain ⟨a, ⟨tame, pos⟩, hp, lt, le⟩ := ((U.eventually_tame.and self_mem_nhdsWithin).and
    (nhdsWithin_le_nhds (hp.and ((gt_mem_nhds hε).and (gt_mem_nhds U.ρ_pos))))).exists
  refine ⟨a, pos, le.le, tame, fun x hx q hq => ?_⟩
  simpa using good hp (ball (y := q - x) (by simpa [dist_eq_norm] using lt_trans (mem_ball.1 hq) lt)) x hx

end DelsarteLimit.Sheet
