import PlantedClique.Gaussians.Random
import Shared.LinearAlgebra.VectorNorm

/-!
# Gaussian concentration

Two sets at distance r have Gaussian measures whose product is at most exp(-r²/4), in any dimension. We follow Maurey.
An inequality for two functions holds on the line, by comparing their level sets as Prékopa and Leindler do, and it
passes to higher dimensions one coordinate at a time.

It follows that a function hardly fluctuates if it is Lipschitz on a likely event. Lemma 14.8(d) uses this.
-/

noncomputable section

namespace PlantedClique

open Finset Function Matrix MeasureTheory Real

/-! ## On the line -/

/-- The inequality of Brunn and Minkowski, for two sets whose midpoints lie in an interval. -/
private theorem volume_add_le_of_midpoints {A B : Set ℝ} {r : ℝ} (hA : A.Nonempty) (hB : B.Nonempty)
    (inside : ∀ x ∈ A, ∀ y ∈ B, |(x + y) / 2| ≤ r) : volume A + volume B ≤ 2 * volume (Set.Ioo (-r) r) := by
  obtain ⟨y₀, hy₀⟩ := hB
  have high (y) (hy : y ∈ B) (x) (hx : x ∈ A) : x ≤ 2 * r - y := by linarith [(abs_le.1 (inside x hx y hy)).2]
  have low (y) (hy : y ∈ B) (x) (hx : x ∈ A) : -2 * r - y ≤ x := by linarith [(abs_le.1 (inside x hx y hy)).1]
  have first : A ⊆ Set.Icc (sInf A) (sSup A) := subset_Icc_csInf_csSup ⟨_, low y₀ hy₀⟩ ⟨_, high y₀ hy₀⟩
  have second : B ⊆ Set.Icc (-2 * r - sInf A) (2 * r - sSup A) := fun y hy =>
    ⟨by linarith [le_csInf hA (low y hy)], by linarith [csSup_le hA (high y hy)]⟩
  obtain ⟨_, _⟩ := first hA.some_mem
  obtain ⟨_, _⟩ := second hy₀
  refine (add_le_add (measure_mono first) (measure_mono second)).trans_eq ?_
  rw [two_mul (volume _), Real.volume_Icc, Real.volume_Icc, Real.volume_Ioo,
    ← ENNReal.ofReal_add (by linarith) (by linarith), ← ENNReal.ofReal_add (by linarith) (by linarith)]
  ring_nf

/-- A nonnegative integrable function with supremum 1. -/
private structure Normalized (F : ℝ → ℝ) : Prop where
  integrable : Integrable F
  nonneg : ∀ x, 0 ≤ F x
  sup : IsLUB (Set.range F) 1

/-- Let a bell curve at each midpoint be at least the geometric mean of `F` and `G`. Then at each height its section is
an interval that contains the midpoints of their sections, so it is at least as long as these are on average. -/
private theorem levels_add_le {F G : ℝ → ℝ} {K s : ℝ} (hK : 0 < K) (hF : Normalized F) (hG : Normalized G)
    (midpoint : ∀ x y, F x * G y ≤ (K * normalPDF ((x + y) / 2)) ^ 2) (pos : 0 < s) :
    volume {x | s < F x} + volume {y | s < G y} ≤ 2 * volume {z | s < K * normalPDF z} := by
  -- The sections of `F` and `G` are both empty unless `s < 1`, and then neither is.
  obtain high | low := le_or_gt 1 s
  · simp [fun x => ((hF.sup.1 ⟨x, rfl⟩).trans high).not_gt, fun x => ((hG.sup.1 ⟨x, rfl⟩).trans high).not_gt]
  obtain ⟨_, ⟨x₀, rfl⟩, hx₀⟩ := (lt_isLUB_iff hF.sup).1 low
  obtain ⟨_, ⟨y₀, rfl⟩, hy₀⟩ := (lt_isLUB_iff hG.sup).1 low
  obtain ⟨r, interval⟩ : ∃ r, ∀ z, s < K * normalPDF z ↔ |z| < r := by
    refine ⟨√(-2 * log (s / K * √(2 * π))), fun z => ?_⟩
    rw [← div_lt_iff₀' hK, normalPDF_def, lt_div_iff₀ (by positivity), ← log_lt_iff_lt_exp (by positivity),
      lt_sqrt (abs_nonneg z), sq_abs]
    constructor <;> intro <;> linarith
  simp only [interval, abs_lt]
  refine volume_add_le_of_midpoints ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩ fun x hx y hy => ((interval _).1 ?_).le
  have square : s ^ 2 < F x * G y := (sq s).trans_lt (mul_lt_mul'' hx hy pos.le pos.le)
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity [normalPDF_pos ((x + y) / 2)]) (square.trans_le (midpoint x y))

/-- The inequality of Prékopa and Leindler follows by integrating over the height, with the layer cake formula. -/
private theorem integral_add_le_of_midpoints {F G : ℝ → ℝ} {K : ℝ} (hK : 0 < K) (hF : Normalized F) (hG : Normalized G)
    (midpoint : ∀ x y, F x * G y ≤ (K * normalPDF ((x + y) / 2)) ^ 2) : (∫ x, F x) + ∫ x, G x ≤ 2 * K := by
  have layers {F : ℝ → ℝ} (integrable : Integrable F) (nonneg : ∀ x, 0 ≤ F x) :
      ∫⁻ s in Set.Ioi 0, volume {x | s < F x} = .ofReal (∫ x, F x) := by
    rw [integrable.ofReal_integral nonneg, lintegral_eq_lintegral_meas_lt _ (.of_forall nonneg) integrable.aemeasurable]
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
  calc _ ≤ ∫⁻ s in Set.Ioi 0, volume {x | s < F x} + volume {y | s < G y} := by
        grw [← le_lintegral_add, layers hF.integrable hF.nonneg, layers hG.integrable hG.nonneg, ENNReal.ofReal_add_le]
    _ ≤ ∫⁻ s in Set.Ioi 0, 2 * volume {z | s < K * normalPDF z} :=
        setLIntegral_mono' measurableSet_Ioi fun _ => levels_add_le hK hF hG midpoint
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
          layers (integrable_normalPDF.const_mul K) fun z => (mul_pos hK (normalPDF_pos z)).le]
        simp [integral_const_mul, integral_normalPDF]

/-- A weight that is not zero, times the Gaussian density, can be scaled to have supremum 1. -/
private theorem exists_normalization {f : ℝ → ℝ} (measurable : Measurable f) (range : ∀ x, 0 ≤ f x ∧ f x ≤ 1) {x₀ : ℝ}
    (pos : 0 < f x₀) : ∃ a > 0, Normalized fun x => normalPDF x * f x / a := by
  have bounded : BddAbove (Set.range fun x => normalPDF x * f x) := ⟨1 / 2, Set.forall_mem_range.2 fun x =>
    (mul_le_of_le_one_right (normalPDF_pos x).le (range x).2).trans (normalPDF_le_half x)⟩
  have top : 0 < ⨆ x, normalPDF x * f x := (mul_pos (normalPDF_pos x₀) pos).trans_le (le_ciSup bounded x₀)
  have small (x : ℝ) : |f x| ≤ 1 := (abs_of_nonneg (range x).1).trans_le (range x).2
  exact ⟨_, top, {
    integrable := (integrable_normalPDF.mul_bounded measurable small).div_const _
    nonneg := fun x => by positivity [normalPDF_pos x, (range x).1]
    sup := ⟨Set.forall_mem_range.2 fun x => (div_le_one top).2 (le_ciSup bounded x),
      fun b above => (le_mul_iff_one_le_left top).1 (ciSup_le fun x => (div_le_iff₀ top).1 (above ⟨x, rfl⟩))⟩ }⟩

/-- By the parallelogram law, the density at the midpoint makes up for a factor `exp ((x - y)² / 4)`. -/
private theorem normalPDF_mul_normalPDF (x y : ℝ) :
    normalPDF x * normalPDF y * exp ((x - y) ^ 2 / 4) = normalPDF ((x + y) / 2) ^ 2 := by
  simp only [normalPDF_def]
  field_simp
  rw [sq (exp _), ← exp_add, ← exp_add, ← exp_add]
  ring_nf

/-- Maurey's inequality on the line. -/
private theorem integral_mul_integral_le {f g : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (mf : Measurable f) (mg : Measurable g)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (cost : ∀ x y, f x * g y ≤ c * exp ((x - y) ^ 2 / 4)) :
    (∫ x, f x ∂stdNormal) * ∫ x, g x ∂stdNormal ≤ c := by
  by_cases! zero : (∀ x, f x = 0) ∨ ∀ x, g x = 0
  · rcases zero with zero | zero <;> simp [zero, hc.le]
  obtain ⟨⟨x₀, hx₀⟩, y₀, hy₀⟩ := zero
  -- Multiply by the density and normalize. Then `K` times the density is large enough at the midpoints.
  obtain ⟨a, ha, hF⟩ := exists_normalization mf hf ((hf x₀).1.lt_of_ne' hx₀)
  obtain ⟨b, hb, hG⟩ := exists_normalization mg hg ((hg y₀).1.lt_of_ne' hy₀)
  obtain ⟨K, hK, scale⟩ : ∃ K > 0, K ^ 2 = c / (a * b) := ⟨√(c / (a * b)), by positivity, sq_sqrt (by positivity)⟩
  have midpoint (x y : ℝ) : normalPDF x * f x / a * (normalPDF y * g y / b) ≤ (K * normalPDF ((x + y) / 2)) ^ 2 :=
    calc _ = normalPDF x * normalPDF y / (a * b) * (f x * g y) := by ring
      _ ≤ normalPDF x * normalPDF y / (a * b) * (c * exp ((x - y) ^ 2 / 4)) :=
          mul_le_mul_of_nonneg_left (cost x y) (by positivity [normalPDF_pos x, normalPDF_pos y])
      _ = _ := by rw [mul_pow, scale, ← normalPDF_mul_normalPDF]; ring
  have sum := integral_add_le_of_midpoints hK hF hG midpoint
  -- A bound on the arithmetic mean of the two integrals is a bound on their geometric mean.
  have product : (∫ x, normalPDF x * f x / a) * ∫ x, normalPDF x * g x / b ≤ K ^ 2 := by
    linarith [four_mul_le_sq_add (∫ x, normalPDF x * f x / a) (∫ x, normalPDF x * g x / b),
      pow_le_pow_left₀ (add_nonneg (integral_nonneg hF.nonneg) (integral_nonneg hG.nonneg)) sum 2]
  rwa [integral_div, integral_div, ← integral_stdNormal mf, ← integral_stdNormal mg, div_mul_div_comm, scale,
    div_le_div_iff_of_pos_right (mul_pos ha hb)] at product

/-! ## In any dimension -/

variable {I : Type} [Fintype I]

/-- Maurey's inequality, when only the coordinates in `S` count towards the distance. -/
theorem ex_gaussian_mul_ex_le (S : Finset I) {f g : (I → ℝ) → ℝ} {c : ℝ} (hc : 0 < c) (mf : Measurable f)
    (mg : Measurable g) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (cost : ∀ x y, f x * g y ≤ c * exp (∑ i ∈ S, (x i - y i) ^ 2 / 4)) :
    (gaussian I).ex f * (gaussian I).ex g ≤ c := by
  classical
  induction S using Finset.induction_on generalizing f g with
  | empty =>
    rw [← Random.ex_mul_const]
    simp only [← Random.ex_const_mul]
    exact le_of_abs_le <| Random.abs_ex_le_const _ fun x => Random.abs_ex_le_const _ fun y =>
      (abs_of_nonneg (mul_nonneg (hf x).1 (hg y).1)).trans_le (by simpa using cost x y)
  | insert i S fresh ih =>
    -- Average both functions over the coordinate `i`. By the inequality on the line, it then no longer counts.
    have average {f : (I → ℝ) → ℝ} (mf : Measurable f) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
        ((gaussian I).ex f = (gaussian I).ex fun x => ∫ s, f (update x i s) ∂stdNormal) ∧
          ∀ x, 0 ≤ ∫ s, f (update x i s) ∂stdNormal ∧ ∫ s, f (update x i s) ∂stdNormal ≤ 1 :=
      have bounded (x) : |f x| ≤ 1 := (abs_of_nonneg (hf x).1).trans_le (hf x).2
      ⟨integral_pi_update i mf (.of_bounded mf bounded), fun x =>
        ⟨integral_nonneg fun _ => (hf _).1, le_of_abs_le (abs_integral_le_const fun _ => bounded _)⟩⟩
    rw [(average mf hf).1, (average mg hg).1]
    refine ih (by fun_prop) (by fun_prop) (average mf hf).2 (average mg hg).2 fun x y =>
      integral_mul_integral_le (by positivity) (by fun_prop) (by fun_prop) (fun _ => hf _) (fun _ => hg _)
        fun s t => (cost _ _).trans_eq ?_
    rw [sum_insert fresh, update_self, update_self, add_comm, exp_add, mul_assoc]
    congr 3
    exact sum_congr rfl fun j hj => by simp only [update_of_ne (ne_of_mem_of_not_mem hj fresh)]

/-- Two events that are far apart cannot both be likely. -/
theorem pr_gaussian_mul_pr_le {A B : (I → ℝ) → Prop} {r : ℝ} (hr : 0 ≤ r) (far : ∀ x y, A x → B y → r ≤ l2Norm (x - y))
    (hA : Measurable A := by fun_prop) (hB : Measurable B := by fun_prop) :
    (gaussian I).pr A * (gaussian I).pr B ≤ exp (-r ^ 2 / 4) := by
  classical
  rw [Random.pr_eq _ hA, Random.pr_eq _ hB]
  refine ex_gaussian_mul_ex_le univ (exp_pos _) (by fun_prop) (by fun_prop) (fun _ => by split_ifs <;> simp)
    (fun _ => by split_ifs <;> simp) fun x y => ?_
  rw [ite_zero_mul_ite_zero, ← exp_add, ← sum_div]
  split_ifs with both
  · have square := (pow_le_pow_left₀ hr (far x y both.1 both.2) 2).trans_eq (l2Norm_sq_real _)
    simp only [Pi.sub_apply] at square
    exact (mul_one 1).trans_le (one_le_exp (by linarith))
  · exact (exp_pos _).le

/-! ## Lipschitz functions -/

/-- A likely event has much weight on either side of some quantile `m`, give or take 1. -/
private theorem exists_quantile {α : Type} [MeasurableSpace α] {μ : Random α} {f : α → ℝ} {good : α → Prop} {a b : ℝ}
    (likely : (μ.pr fun x => ¬good x) ≤ 1 / 4) (range : ∀ x, good x → a < f x ∧ f x ≤ b) : ∃ m, a ≤ m ∧ m ≤ b ∧
      1 / 4 ≤ (μ.pr fun x => good x ∧ f x ≤ m + 1) ∧ 1 / 4 ≤ μ.pr fun x => good x ∧ m - 1 < f x := by
  let below (t : ℝ) : ℝ := μ.pr fun x => good x ∧ f x ≤ t
  let above (t : ℝ) : ℝ := μ.pr fun x => good x ∧ t < f x
  have sides (t : ℝ) : 1 - 1 / 4 ≤ below t + above t :=
    (Random.one_sub_le_pr likely fun x h => and_or_left.1 ⟨not_not.1 h, le_or_gt (f x) t⟩).trans (μ.pr_or_le _ _)
  have never {E : α → Prop} (h : ∀ x, ¬E x) : μ.pr E = 0 := by simp [Random.pr, h]
  -- The quantile is the supremum of the points that have little weight below them.
  let low := {t | below t < 1 / 4}
  have start : a ∈ low := (never fun x h => (range x h.1).1.not_ge h.2).trans_lt (by norm_num)
  have bound (t) (ht : below t < 1 / 4) : t ≤ b := not_lt.1 fun beyond => by
    have : above t = 0 := never fun x h => (beyond.trans h.2).not_ge (range x h.1).2
    linarith [sides t]
  refine ⟨sSup low, le_csSup ⟨b, bound⟩ start, csSup_le ⟨a, start⟩ bound, ?_, ?_⟩
  · exact not_lt.1 fun h => (lt_add_one _).not_ge (le_csSup (s := low) ⟨b, bound⟩ h)
  · obtain ⟨t, ht : below t < 1 / 4, near⟩ := exists_lt_of_lt_csSup ⟨a, start⟩ (sub_one_lt (sSup low))
    calc 1 / 4 ≤ above t := by linarith [sides t]
      _ ≤ above (sSup low - 1) := μ.pr_mono fun x h => ⟨h.1, near.trans h.2⟩

/-- **Gaussian concentration.** On a likely event, let `f` be Lipschitz and lie between `a` and `b`. Then on that event
it has Gaussian tails around some point `m` of this interval, give or take 1. -/
theorem gaussian_concentration {f : (I → ℝ) → ℝ} {good : (I → ℝ) → Prop} {L a b : ℝ} (hL : 0 < L)
    (lipschitz : ∀ x y, good x → good y → f x - f y ≤ L * l2Norm (x - y))
    (likely : ((gaussian I).pr fun x => ¬good x) ≤ 1 / 4) (range : ∀ x, good x → a < f x ∧ f x ≤ b)
    (mf : Measurable f := by fun_prop) (mgood : Measurable good := by fun_prop) :
    ∃ m, a ≤ m ∧ m ≤ b ∧ ∀ r, 0 ≤ r →
      ((gaussian I).pr fun x => L * r + 1 < |f x - m|) ≤ ((gaussian I).pr fun x => ¬good x) + 8 * exp (-r ^ 2 / 4) := by
  obtain ⟨m, low, high, below, above⟩ := exists_quantile likely range
  refine ⟨m, low, high, fun r hr => ?_⟩
  -- Good points whose values differ by `L r` are at distance `r`. So each tail is far from an event of weight 1/4.
  have apart {s t : ℝ} (gap : s + L * r ≤ t) :
      ((gaussian I).pr fun x => good x ∧ t < f x) * ((gaussian I).pr fun x => good x ∧ f x ≤ s) ≤ exp (-r ^ 2 / 4) :=
    pr_gaussian_mul_pr_le hr fun x y hx hy =>
      le_of_mul_le_mul_left (by linarith [lipschitz x y hx.1 hy.1, hx.2, hy.2]) hL
  let large (x : I → ℝ) : Prop := good x ∧ m + 1 + L * r < f x
  let small (x : I → ℝ) : Prop := good x ∧ f x ≤ m - 1 - L * r
  have upper : (gaussian I).pr large * (1 / 4) ≤ exp (-r ^ 2 / 4) :=
    (mul_le_mul_of_nonneg_left below (Random.pr_nonneg _ _)).trans (apart le_rfl)
  have lower : 1 / 4 * (gaussian I).pr small ≤ exp (-r ^ 2 / 4) :=
    (mul_le_mul_of_nonneg_right above (Random.pr_nonneg _ _)).trans (apart (by linarith))
  have cases (x) (far : L * r + 1 < |f x - m|) : ¬good x ∨ large x ∨ small x :=
    (em' (good x)).imp_right fun h => (lt_abs.1 far).imp (fun _ => ⟨h, by linarith⟩) fun _ => ⟨h, by linarith⟩
  grw [Random.pr_mono _ cases, Random.pr_or_le, Random.pr_or_le]
  linarith

end PlantedClique
