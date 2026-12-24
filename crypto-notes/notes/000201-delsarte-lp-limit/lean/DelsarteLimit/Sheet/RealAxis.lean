import DelsarteLimit.Sheet.Properties
import DelsarteLimit.Sheet.Regular
import Shared.ComplexAnalysis.Derivative
import Shared.LinearAlgebra.MeanValue
import Shared.Probability.Divergence.Binary
import Shared.Probability.Entropy.Binary

/-! # Heights on the real axis and on the edges

These are the first consequences of the properties listed in `Sheet`. The saddle weight is monotone, so every light
monomial has exactly one saddle on the real axis, and along that axis it is lowest there. On its own edge a bulk
monomial never rises above its level, by Pinsker's inequality. -/

open Set Real Filter Topology

namespace DelsarteLimit

/-- Pinsker's inequality (6.2). -/
theorem pinsker {x ξ : ℝ} (hx : x ∈ Icc 0 1) (hξ : ξ ∈ Ioo 0 1) :
    (1 - x) * log (1 - ξ) + x * log ξ ≤ x * log x + (1 - x) * log (1 - x) - 2 * (x - ξ) ^ 2 := by
  have := two_mul_sq_le_binaryKL hx.1 hx.2 hξ.1 hξ.2
  rw [binaryKL_eq_sub_binaryEntropy x hξ.1 hξ.2] at this
  linarith [binaryEntropy_mul_log_two x]

/-- A function with positive derivative in the direction of an edge increases in that direction. -/
theorem Edge.lt_of_hasDerivAt (e : Edge) {f f' : ℝ → ℝ} (hf : ∀ s ∈ Icc 0 1, HasDerivAt f (f' s) s) {a b : ℝ}
    (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (hab : e.dir * a < e.dir * b)
    (pos : ∀ s ∈ Ioo 0 1, e.dir * a < e.dir * s → e.dir * s < e.dir * b → 0 < e.dir * f' s) : f a < f b := by
  cases e <;> simp only [Edge.dir, one_mul, neg_mul, neg_lt_neg_iff] at hab pos
  · exact lt_of_hasDerivAt_pos hab (fun s hs => hf s (Icc_subset_Icc ha.1 hb.2 hs))
      fun s hs => pos s (Ioo_subset_Ioo ha.1 hb.2 hs) hs.1 hs.2
  · exact neg_lt_neg_iff.1 (lt_of_hasDerivAt_pos (f := fun s => -f s) hab
      (fun s hs => (hf s (Icc_subset_Icc hb.1 ha.2 hs)).neg) fun s hs => pos s (Ioo_subset_Ioo hb.1 ha.2 hs) hs.2 hs.1)

namespace Sheet

variable (U : Sheet) (e : Edge) {a b s x θ : ℝ} {q : ℂ}

theorem norm_P₁_pos (hq : q ∈ quarter) : 0 < ‖U.P₁ e q‖ := norm_pos_iff.2 (U.P₁_ne_zero e q hq)

theorem norm_P₀_pos (hq : q ∈ quarter) : 0 < ‖U.P₀ e q‖ := (U.norm_P₁_pos e hq).trans_le (U.norm_le e q hq)

theorem P₀_ne_zero (hq : q ∈ quarter) : U.P₀ e q ≠ 0 := norm_pos_iff.1 (U.norm_P₀_pos e hq)

/-! ## The saddles -/

theorem exists_deriv_saddleWeight (hs : s ∈ Icc 0 1) :
    ∃ d, HasDerivAt (U.saddleWeight e) d s ∧ (s ≠ e.corner → 0 < e.dir * d) := by
  by_cases h : s = e.corner
  · exact ⟨0, h ▸ U.saddleWeight_deriv_corner e, fun ne => (ne h).elim⟩
  · exact (U.saddleWeight_deriv e s hs h).imp fun d hd => ⟨hd.1, fun _ => hd.2⟩

theorem continuousAt_saddleWeight (hs : s ∈ Icc 0 1) : ContinuousAt (U.saddleWeight e) s :=
  (U.exists_deriv_saddleWeight e hs).choose_spec.1.continuousAt

/-- The saddle weight rises strictly towards its own edge. -/
theorem saddleWeight_lt (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (h : e.dir * a < e.dir * b) :
    U.saddleWeight e a < U.saddleWeight e b := by
  refine e.lt_of_hasDerivAt (f' := deriv (U.saddleWeight e)) (fun s hs => ?_) ha hb h fun s hs _ _ => ?_
  · obtain ⟨d, hd, -⟩ := U.exists_deriv_saddleWeight e hs
    rwa [hd.deriv]
  · obtain ⟨d, hd, pos⟩ := U.exists_deriv_saddleWeight e (Ioo_subset_Icc_self hs)
    rw [hd.deriv]
    exact pos (by cases e; exacts [hs.2.ne, hs.1.ne'])

theorem saddleWeight_lt_iff (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    U.saddleWeight e a < U.saddleWeight e b ↔ e.dir * a < e.dir * b := by
  refine ⟨fun h => ?_, U.saddleWeight_lt e ha hb⟩
  rcases lt_trichotomy (e.dir * a) (e.dir * b) with lt | eq | gt
  · exact lt
  · obtain rfl : a = b := by cases e <;> simpa [Edge.dir] using eq
    exact (lt_irrefl _ h).elim
  · exact (lt_asymm h (U.saddleWeight_lt e hb ha gt)).elim

theorem injOn_saddleWeight : InjOn (U.saddleWeight e) (Icc 0 1) := fun a ha b hb h => by
  have eq : e.dir * a = e.dir * b := le_antisymm (not_lt.1 fun lt => (U.saddleWeight_lt e hb ha lt).ne' h)
    (not_lt.1 fun lt => (U.saddleWeight_lt e ha hb lt).ne h)
  cases e <;> simpa [Edge.dir] using eq

theorem saddleWeight_mem (hs : s ∈ Icc 0 1) : U.saddleWeight e s ∈ Icc 0 (U.dist e) := by
  constructor
  · rw [← U.saddleWeight_other e, ← not_lt, U.saddleWeight_lt_iff e hs e.other.corner_mem]
    cases e <;> simp [Edge.dir, Edge.other, Edge.corner, hs.1, hs.2]
  · rw [← U.saddleWeight_corner e, ← not_lt, U.saddleWeight_lt_iff e e.corner_mem hs]
    cases e <;> simp [Edge.dir, Edge.corner, hs.1, hs.2]

theorem saddleWeight_lt_dist (hs : s ∈ Icc 0 1) (ne : s ≠ e.corner) : U.saddleWeight e s < U.dist e :=
  (U.saddleWeight_mem e hs).2.lt_of_ne fun h =>
    ne (U.injOn_saddleWeight e hs e.corner_mem (h.trans (U.saddleWeight_corner e).symm))

/-- Every light monomial has a saddle. -/
theorem exists_saddle (hx : x ∈ Icc 0 (U.dist e)) : ∃ s ∈ Icc 0 1, U.saddleWeight e s = x :=
  isPreconnected_Icc.intermediate_value e.other.corner_mem e.corner_mem
    (fun s hs => (U.continuousAt_saddleWeight e hs).continuousWithinAt)
    (by rwa [U.saddleWeight_other, U.saddleWeight_corner])

theorem saddle_mem (hx : x ∈ Icc 0 (U.dist e)) : U.saddle e x ∈ Icc 0 1 := Function.invFunOn_mem (U.exists_saddle e hx)

theorem saddleWeight_saddle (hx : x ∈ Icc 0 (U.dist e)) : U.saddleWeight e (U.saddle e x) = x :=
  Function.invFunOn_eq (U.exists_saddle e hx)

theorem saddle_saddleWeight (hs : s ∈ Icc 0 1) : U.saddle e (U.saddleWeight e s) = s :=
  have mem := U.saddleWeight_mem e hs
  U.injOn_saddleWeight e (U.saddle_mem e mem) hs (U.saddleWeight_saddle e mem)

/-- The zeroth term has its saddle at the corner of the opposite edge. -/
theorem saddle_zero : U.saddle e 0 = e.other.corner := by
  rw [← U.saddle_saddleWeight e e.other.corner_mem, U.saddleWeight_other]

/-- At the limiting distance, the saddle arrives at the corner of the term's own edge. -/
theorem saddle_dist : U.saddle e (U.dist e) = e.corner := by
  rw [← U.saddle_saddleWeight e e.corner_mem, U.saddleWeight_corner]

theorem continuousOn_saddle : ContinuousOn (U.saddle e) (Icc 0 (U.dist e)) := by
  -- The weights whose saddles lie in a closed set form a compact set.
  refine continuousOn_iff_isClosed.2 fun t ht => ⟨_, ((isCompact_Icc.inter_right ht).image_of_continuousOn
    fun s hs => (U.continuousAt_saddleWeight e hs.1).continuousWithinAt).isClosed, Set.ext fun x => ?_⟩
  refine and_congr_left fun hx => ⟨fun h => ⟨_, ⟨U.saddle_mem e hx, h⟩, U.saddleWeight_saddle e hx⟩, ?_⟩
  rintro ⟨s, hs, rfl⟩
  simpa [U.saddle_saddleWeight e hs.1] using hs.2

/-! ## Heights on the real axis -/

theorem hasDerivAt_height (x : ℝ) (hs : s ∈ Icc 0 1) :
    HasDerivAt (fun s : ℝ => U.height e x s) ((x - U.saddleWeight e s) * U.slope e s) s := by
  have ne₀ := U.P₀_ne_zero e (ofReal_mem_quarter hs)
  have ne₁ := U.P₁_ne_zero e _ (ofReal_mem_quarter hs)
  refine ((((U.hasDerivAt₀ e s hs).log_norm ne₀).const_mul (1 - x)).add
    (((U.hasDerivAt₁ e s hs).log_norm ne₁).const_mul x)).congr_deriv ?_
  rw [mul_div_cancel_right₀ _ ne₀, mul_div_cancel_right₀ _ ne₁, Complex.ofReal_re, Complex.ofReal_re]
  ring

/-- Beyond its saddle, on the way towards its own edge, a monomial increases. -/
theorem height_lt (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (hx : x ≤ U.saddleWeight e a)
    (h : U.saddleWeight e a < U.saddleWeight e b) : U.height e x a < U.height e x b :=
  e.lt_of_hasDerivAt (fun s => U.hasDerivAt_height e x) ha hb ((U.saddleWeight_lt_iff e ha hb).1 h) fun s hs lt _ => by
    have hs := Ioo_subset_Icc_self hs
    nlinarith [U.saddleWeight_lt e ha hs lt, U.slope_neg e s hs]

/-- Before its saddle a monomial decreases. -/
theorem height_gt (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (h : U.saddleWeight e a < U.saddleWeight e b)
    (hx : U.saddleWeight e b ≤ x) : U.height e x b < U.height e x a :=
  neg_lt_neg_iff.1 <| e.lt_of_hasDerivAt (fun s hs => (U.hasDerivAt_height e x hs).fun_neg) ha hb
    ((U.saddleWeight_lt_iff e ha hb).1 h) fun s hs _ lt => by
      have hs := Ioo_subset_Icc_self hs
      nlinarith [U.saddleWeight_lt e hs hb lt, U.slope_neg e s hs]

theorem height_le (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (hx : x ≤ U.saddleWeight e a)
    (h : U.saddleWeight e a ≤ U.saddleWeight e b) : U.height e x a ≤ U.height e x b :=
  h.eq_or_lt.elim (fun h => by rw [U.injOn_saddleWeight e ha hb h]) fun h => (U.height_lt e ha hb hx h).le

theorem height_ge (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (h : U.saddleWeight e a ≤ U.saddleWeight e b)
    (hx : U.saddleWeight e b ≤ x) : U.height e x b ≤ U.height e x a :=
  h.eq_or_lt.elim (fun h => by rw [U.injOn_saddleWeight e ha hb h]) fun h => (U.height_gt e ha hb h hx).le

/-! ## Heights on a monomial's own edge, and levels -/

theorem zero_mem_freq : (0 : ℝ) ∈ Icc 0 (e.maxFreq U.σ) := ⟨le_rfl, (e.maxFreq_pos U.σ_mem.1).le⟩

theorem edgeWeight_mem (hθ : θ ∈ Icc 0 (e.maxFreq U.σ)) : U.edgeWeight e θ ∈ Icc (U.dist e) (1 / 2) :=
  have mono := (U.edgeWeight_strictMonoOn e).monotoneOn
  ⟨U.edgeWeight_zero e ▸ mono (U.zero_mem_freq e) hθ hθ.1,
    (mono hθ ⟨(U.zero_mem_freq e).2, le_rfl⟩ hθ.2).trans (U.edgeWeight_le e)⟩

theorem edgeWeight_mem_Ioo (hθ : θ ∈ Icc 0 (e.maxFreq U.σ)) : U.edgeWeight e θ ∈ Ioo 0 1 :=
  ⟨(U.dist_mem e).1.trans_le (U.edgeWeight_mem e hθ).1, by linarith [(U.edgeWeight_mem e hθ).2]⟩

theorem norm_P₁_on_edge (hθ : θ ∈ Icc 0 (e.maxFreq U.σ)) : ‖U.P₁ e (e.path θ)‖ = U.edgeWeight e θ := by
  obtain ⟨h₀, h₁⟩ := U.edgeWeight_mem_Ioo e hθ
  have pos : 0 < 1 - U.edgeWeight e θ := by linarith
  rw [U.ratio_on_edge e θ hθ, norm_mul, norm_mul, U.norm_on_edge e θ hθ, Complex.norm_real,
    norm_of_nonneg (by positivity), Complex.norm_exp]
  simp [pos.ne']

/-- On its own edge, a monomial is as large as the probability of one word under a biased coin. -/
theorem height_path (x : ℝ) (hθ : θ ∈ Icc 0 (e.maxFreq U.σ)) :
    U.height e x (e.path θ) = (1 - x) * log (1 - U.edgeWeight e θ) + x * log (U.edgeWeight e θ) := by
  rw [height, U.norm_on_edge e θ hθ, U.norm_P₁_on_edge e hθ]

theorem norm_P₀_corner : ‖U.P₀ e e.corner‖ = 1 - U.dist e := by
  simpa [U.edgeWeight_zero] using U.norm_on_edge e 0 (U.zero_mem_freq e)

theorem norm_P₁_corner : ‖U.P₁ e e.corner‖ = U.dist e := by
  simpa [U.edgeWeight_zero] using U.norm_P₁_on_edge e (U.zero_mem_freq e)

theorem level_bulk (hx : U.dist e ≤ x) : U.level e x = x * log x + (1 - x) * log (1 - x) := ite_eq_right (not_lt.2 hx)

/-- The two formulas for the level agree at the limiting distance. -/
theorem level_light (hx : x ≤ U.dist e) : U.level e x = U.height e x (U.saddle e x) := by
  rcases hx.eq_or_lt with rfl | lt
  · rw [U.level_bulk e le_rfl, saddle_dist, height, norm_P₀_corner, norm_P₁_corner, add_comm]
  · exact ite_eq_left lt

/-- A bulk monomial stays below its level all along its edge, which can therefore serve as its contour. -/
theorem height_path_le_level (hx : x ∈ Icc (U.dist e) (1 / 2)) (hθ : θ ∈ Icc 0 (e.maxFreq U.σ)) :
    U.height e x (e.path θ) ≤ U.level e x := by
  rw [U.height_path e x hθ, U.level_bulk e hx.1]
  linarith [pinsker (x := x) ⟨(U.dist_mem e).1.le.trans hx.1, by linarith [hx.2]⟩ (U.edgeWeight_mem_Ioo e hθ),
    sq_nonneg (x - U.edgeWeight e θ)]

/-- On the real axis a light monomial is above its level, except at its saddle. -/
theorem level_lt_height (hx : x ∈ Icc 0 (U.dist e)) (hs : s ∈ Icc 0 1) (ne : U.saddleWeight e s ≠ x) :
    U.level e x < U.height e x s := by
  have eq := U.saddleWeight_saddle e hx
  rw [U.level_light e hx.2]
  rcases lt_or_gt_of_ne ne with h | h
  · exact U.height_gt e hs (U.saddle_mem e hx) (h.trans_eq eq.symm) eq.le
  · exact U.height_lt e (U.saddle_mem e hx) hs eq.ge (eq.trans_lt h)

theorem level_le_height (hx : x ∈ Icc 0 (U.dist e)) (hs : s ∈ Icc 0 1) : U.level e x ≤ U.height e x s := by
  by_cases h : U.saddleWeight e s = x
  · rw [U.level_light e hx.2, ← h, U.saddle_saddleWeight e hs]
  · exact (U.level_lt_height e hx hs h).le

theorem continuousOn_height (x : ℝ) : ContinuousOn (U.height e x) quarter :=
  (continuousOn_const.mul ((U.regular₀ e).1.norm.log fun _ hq => (U.norm_P₀_pos e hq).ne')).add
    (continuousOn_const.mul ((U.regular₁ e).1.norm.log fun _ hq => (U.norm_P₁_pos e hq).ne'))

/-- The height is an affine function of the weight. -/
theorem height_eq (x : ℝ) (q : ℂ) : U.height e x q = (1 - x) * U.height e 0 q + x * U.height e 1 q := by simp [height]

theorem continuousOn_level : ContinuousOn (U.level e) (Icc 0 (U.dist e)) := by
  have at_saddle (y : ℝ) : ContinuousOn (fun x => U.height e y (U.saddle e x)) (Icc 0 (U.dist e)) := fun x hx =>
    (U.hasDerivAt_height e y (U.saddle_mem e hx)).continuousAt.tendsto.comp (U.continuousOn_saddle e x hx)
  exact (((continuousOn_const.sub continuousOn_id).mul (at_saddle 0)).add (continuousOn_id.mul (at_saddle 1))).congr
    fun x hx => (U.level_light e hx.2).trans (U.height_eq e x _)

end Sheet

end DelsarteLimit
