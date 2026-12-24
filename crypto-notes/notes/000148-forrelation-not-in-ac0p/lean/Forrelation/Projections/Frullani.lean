import Forrelation.Pairs.GeneratingFunction
import Forrelation.Projections.Tents
import Shared.LinearAlgebra.Estimates

/-!
# Writing one value as an average (equation (11.5))

Our bounds hold only on average over the parameters, and we want the value of a function `ψ` at the one point `q = 1`. If
`ψ(q) - ψ(q²) ≤ (q - 1) J(q)`, then the means of `ψ` over ever shorter intervals next to 1 telescope, and the intervals on
which `J` is sampled fit together end to end. So `ψ(1)` is at most an average of `ψ` plus a small multiple of an average of
`J`.
-/

noncomputable section
namespace Forrelation.Projections
open MeasureTheory Finset

/-! ## One parameter -/

/-- The argument of Frullani's integral, on dyadic intervals. The mean of `f` over `[a, 2 a]`, plus the integral of `φ` up to
`a`, can only grow when `a` is doubled. -/
theorem frullani {f φ : ℝ → ℝ} (hf : Continuous f) (hφ : Continuous φ) (nonneg : ∀ v, 0 ≤ φ v) {δ : ℝ} (pos : 0 < δ)
    (value : ∀ v ∈ Set.Icc δ (2 * δ), f v ≤ δ * φ v) (step : ∀ v ∈ Set.Icc 0 δ, f v - f (2 * v) ≤ v / 2 * φ v) :
    f 0 ≤ ∫ v in 0..2 * δ, φ v := by
  let G (a : ℝ) := (∫ v in a..2 * a, f v) / a + ∫ v in 0..a, φ v
  have join (a : ℝ) : (∫ v in 0..a, φ v) + ∫ v in a..2 * a, φ v = ∫ v in 0..2 * a, φ v :=
    intervalIntegral.integral_add_adjacent_intervals (hφ.intervalIntegrable _ _) (hφ.intervalIntegrable _ _)
  have double {a : ℝ} (ha : 0 < a) (le : 2 * a ≤ δ) : G a ≤ G (2 * a) := by
    have twice : Continuous fun v => f (2 * v) := by fun_prop
    have bound : ∫ v in a..2 * a, f v - f (2 * v) ≤ ∫ v in a..2 * a, a * φ v :=
      intervalIntegral.integral_mono_on (by linarith) ((hf.sub twice).intervalIntegrable _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun v ⟨_, _⟩ =>
        (step v ⟨by linarith, by linarith⟩).trans (mul_le_mul_of_nonneg_right (by linarith) (nonneg v))
    have scale : 2 * ∫ v in a..2 * a, f (2 * v) = _ := intervalIntegral.mul_integral_comp_mul_left 2
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (twice.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, ← div_le_iff₀' ha, sub_div] at bound
    simp only [G, ← scale, ← join a, mul_div_mul_left _ a two_ne_zero]
    linarith
  have all (k : ℕ) : G (δ * (1 / 2) ^ k) ≤ ∫ v in 0..2 * δ, φ v := by
    induction k with
    | zero =>
      rw [pow_zero, mul_one, ← join δ, add_comm]
      refine add_le_add ((div_le_iff₀' pos).2 ?_) le_rfl
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on (by linarith) (hf.intervalIntegrable _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) value
    | succ k ih =>
      have e : 2 * (δ * (1 / 2) ^ (k + 1)) = δ * (1 / 2) ^ k := by ring
      exact (double (by positivity)
        (e.trans_le (mul_le_of_le_one_right pos.le (pow_le_one₀ (by norm_num) (by norm_num))))).trans (e ▸ ih)
  -- On a short enough interval, the mean of `f` is close to `f 0`.
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨width, wide, near⟩ := Metric.continuous_iff.1 hf 0 η hη
  obtain ⟨k, small⟩ := exists_pow_lt_of_lt_one (div_pos (half_pos wide) pos) one_half_lt_one
  rw [lt_div_iff₀' pos] at small
  have ha : 0 < δ * (1 / 2) ^ k := by positivity
  specialize all k
  generalize δ * (1 / 2) ^ k = a at *
  have mean := const_le_integral (c := f 0 - η) hf (show a ≤ 2 * a by linarith) fun v ⟨_, _⟩ => by
    have := near v (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq, abs_lt] at this
    linarith
  rw [show 2 * a - a = a by ring, ← le_div_iff₀' ha] at mean
  linarith [const_le_integral hφ ha.le fun v _ => nonneg v, show G a = _ + _ from rfl]

/-! ## Three parameters -/

/-- Each pair `(y, m)` gives a segment in the direction of `x` that starts where `x + y = 0`. If a nonnegative function has a
large integral over the segments of `(y, m)` and `(-y, m)` together, then it has a large mean. -/
theorem le_integral_tents {Φ : Params → ℝ} (hΦ : Continuous Φ) (nonneg : ∀ s, 0 ≤ Φ s) {L c : ℝ} (hc : |c| ≤ 2 / 5)
    (segments : ∀ y m, |y| ≤ 1 / 4 → |m| ≤ 2 / 5 →
      2 * L ≤ ∫ v in 0..1 / 4, Φ ![v + -y, y, m + c * y] + Φ ![v + - -y, -y, m + c * -y]) :
    L ≤ 40 / 3 * ∫ s, Φ s ∂tents := by
  let U (y z : ℝ) := ∫ x, Φ ![x, y, z] ∂tent
  let V (y : ℝ) := ∫ z, U y z ∂tent
  have line (y z : ℝ) : Continuous fun x => Φ ![x, y, z] := by fun_prop
  have slice (y : ℝ) : Continuous (U y) := continuous_integral_tent (by fun_prop)
  have hV : Continuous V := continuous_integral_tent (continuous_integral_tent (by fun_prop))
  have U_nonneg (y z : ℝ) : 0 ≤ U y z := integral_nonneg fun _ => nonneg _
  have over_x (y m : ℝ) (hy : |y| ≤ 1 / 4) (hm : |m| ≤ 2 / 5) : L ≤ U y (m + c * y) + U (-y) (m + -(c * y)) := by
    have := (segments y m hy hm).trans
      (windows_le (line _ _) (line _ _) (fun _ => nonneg _) (fun _ => nonneg _) (by norm_num)
      (by rw [abs_neg]; linarith) (by rw [abs_neg]; linarith))
    rw [mul_neg] at this
    exact le_of_mul_le_mul_left this two_pos
  have over_z (y : ℝ) (hy : |y| ≤ 1 / 4) : 2 / 5 * L ≤ V y + V (-y) := by
    have shift : |c * y| ≤ 2 / 5 * (1 / 4) := (abs_mul c y).trans_le (mul_le_mul hc hy (abs_nonneg y) (by norm_num))
    have : _ ≤ 2 * (V y + V (-y)) := (const_le_integral (a := -(2 / 5)) (b := 2 / 5)
      (((slice y).comp (by fun_prop)).add ((slice (-y)).comp (by fun_prop))) (by norm_num)
      fun m hm => over_x y m hy (abs_le.2 hm)).trans
      (windows_le (slice y) (slice (-y)) (U_nonneg _) (U_nonneg _) (by norm_num) (by linarith) (by linarith))
    linarith
  have over_y := const_le_integral (f := fun y => V y + V (-y)) (a := -(1 / 4)) (b := 1 / 4)
    (hV.add (hV.comp continuous_neg)) (by norm_num) fun y hy => over_z y (abs_le.2 hy)
  have window := window_le hV (fun y => integral_nonneg (U_nonneg y)) (a := -(1 / 4)) (b := 1 / 4) (s := 0) (1 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  rw [intervalIntegral.integral_add (g := fun y => V (-y)) (hV.intervalIntegrable _ _)
    ((hV.comp continuous_neg).intervalIntegrable _ _), intervalIntegral.integral_comp_neg V, neg_neg] at over_y
  simp only [add_zero] at window
  rw [show ∫ s, Φ s ∂tents = ∫ y, V y ∂tent from integral_tents hΦ]
  linarith

/-! ## The range of the parameters -/

/-- At degree `d`, the parameters `x` and `y` stay this close to 0, so that `q ^ d` is bounded. -/
def radius (d : ℕ) : ℝ := 1 / (8 * d)

variable (d : ℕ) [NeZero d]

theorem radius_pos : 0 < radius d := by
  have := NeZero.pos d
  unfold radius
  positivity

theorem radius_le : radius d ≤ 1 / 8 :=
  one_div_le_one_div_of_le (by norm_num) (le_mul_of_one_le_right (by norm_num) (Nat.one_le_cast.2 (NeZero.pos d)))

/-- **Definition 10.4.** The box of parameters, which is centred at `q = 1`. -/
def box : Box where
  center := 0
  radius := ![radius d, radius d, 1 / 2]
  radius_pos k := by fin_cases k <;> simp [radius_pos]

/-- The part of the box that is sampled. Here `q ≥ 1`, and the density is large. -/
structure Central (t : Params) : Prop where
  log_q : t 0 + t 1 ∈ Set.Icc 0 (radius d / 4)
  y : |t 1| ≤ radius d / 4
  z : |t 2| ≤ 1 / 4

/-- On the central part of the box, `f` is below a nonnegative function whose mean over the box is at most `B`. -/
def AverageLE (f : Params → ℝ) (B : ℝ) : Prop :=
  ∃ Φ : Params → ℝ, Continuous Φ ∧ (∀ t, 0 ≤ Φ t) ∧ (box d).mean Φ ≤ B ∧ ∀ t, Central d t → f t ≤ Φ t

variable {d} {f f' : Params → ℝ} {B B' : ℝ} {t : Params}

theorem mem_box : t ∈ box d ↔
    t 0 ∈ Set.Icc (-radius d) (radius d) ∧ t 1 ∈ Set.Icc (-radius d) (radius d) ∧ t 2 ∈ Set.Icc (-(1 / 2)) (1 / 2) := by
  change (∀ k, _) ↔ _
  simp [box, abs_le, Fin.forall_fin_succ]

theorem Central.mem (h : Central d t) : t ∈ box d := by
  obtain ⟨⟨_, _⟩, y, z⟩ := h
  rw [abs_le] at y z
  refine mem_box.2 ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem Central.one_le_q (h : Central d t) : 1 ≤ t.q := Real.one_le_exp h.log_q.1

theorem AverageLE.of_mean (cont : Continuous f) (nonneg : ∀ t ∈ box d, 0 ≤ f t) (mean : (box d).mean f ≤ B) :
    AverageLE d f B :=
  ⟨fun t => |f t|, cont.abs, fun _ => abs_nonneg _,
    ((box d).mean_mono cont.abs cont fun t mem => (abs_of_nonneg (nonneg t mem)).le).trans mean, fun _ _ => le_abs_self _⟩

theorem AverageLE.const_mul {c : ℝ} (hc : 0 ≤ c) : AverageLE d f B → AverageLE d (fun t => c * f t) (c * B)
  | ⟨Φ, cont, nonneg, mean, bound⟩ => ⟨fun t => c * Φ t, by fun_prop, fun t => mul_nonneg hc (nonneg t),
    ((box d).mean_const_mul c Φ).trans_le (by gcongr), fun t ht => mul_le_mul_of_nonneg_left (bound t ht) hc⟩

theorem AverageLE.mono (h : AverageLE d f B) (le : ∀ t, Central d t → f' t ≤ f t) (hB : B ≤ B') : AverageLE d f' B' :=
  h.imp fun _ ⟨cont, nonneg, mean, bound⟩ => ⟨cont, nonneg, mean.trans hB, fun t ht => (le t ht).trans (bound t ht)⟩

theorem AverageLE.add : AverageLE d f B → AverageLE d f' B' → AverageLE d (fun t => f t + f' t) (B + B')
  | ⟨Φ, cont, nonneg, mean, bound⟩, ⟨Φ', cont', nonneg', mean', bound'⟩ =>
    ⟨fun t => Φ t + Φ' t, cont.add cont', fun t => add_nonneg (nonneg t) (nonneg' t),
      ((box d).mean_add cont cont').trans_le (add_le_add mean mean'), fun t ht => add_le_add (bound t ht) (bound' t ht)⟩

theorem AverageLE.sum {A : Type} (s : Finset A) {f : A → Params → ℝ} (h : ∀ a ∈ s, AverageLE d (f a) B) :
    AverageLE d (fun t => ∑ a ∈ s, f a t) (#s * B) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨fun _ => 0, continuous_const, by simp⟩
  | cons a s new ih =>
    exact ((h a (mem_cons_self a s)).add (ih fun a ha => h a (mem_cons_of_mem ha))).mono (fun t _ => (sum_cons new).le)
      (le_of_eq (by rw [card_cons]; push_cast; ring))

theorem AverageLE.ex {Ω : Type} [Fintype Ω] [Nonempty Ω] {f : Ω → Params → ℝ} (h : ∀ ω, AverageLE d (f ω) B) :
    AverageLE d (fun t => (unif Ω).ex (f · t)) B := by
  have pos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.2 Fintype.card_pos
  exact ((AverageLE.sum univ fun ω _ => h ω).const_mul (inv_pos.2 pos).le).mono (fun t _ => by rw [ex_unif, inv_mul_eq_div])
    (inv_mul_cancel_left₀ pos.ne' B).le

/-- Equation (11.5), as an inequality. The first argument of `ψ` is the logarithm of `α`, which is `z - y` at weight 1 and
`z - 2 y` at weight 2. Pairing `y` with `-y` exchanges the two, so they have the same distribution. -/
theorem value_le_average {ψ : ℝ → ℝ → ℝ} {J : Params → ℝ} {L : ℝ} (cont : ∀ a, Continuous fun v => ψ a (Real.exp v))
    (value : ∀ a, ψ a 1 = L) (hψ : AverageLE d (fun t => ψ (t 2 - t 1) t.q) B) (hJ : AverageLE d J B')
    (scales : ∀ t, Central d t → ψ (t 2 - t 1) t.q - ψ (t 2 - 2 * t 1) (t.q ^ 2) ≤ (t.q - 1) * J t) :
    L ≤ 40 / 3 * (8 * B + 5 / 2 * radius d * B') := by
  obtain ⟨Φ, cΦ, nonneg, mean, bound⟩ := hψ
  obtain ⟨Φ', cΦ', nonneg', mean', bound'⟩ := hJ
  have pos := radius_pos d
  have small := radius_le d
  let both (s : Params) := 8 * Φ ((box d).point s) + 5 / 2 * radius d * Φ' ((box d).point s)
  have first (s : Params) : 0 ≤ Φ ((box d).point s) := nonneg _
  have second (s : Params) : 0 ≤ 5 / 2 * radius d * Φ' ((box d).point s) := mul_nonneg (by positivity) (nonneg' _)
  have continuous : Continuous both := by fun_prop
  have both_nonneg (s : Params) : 0 ≤ both s := add_nonneg (mul_nonneg (by norm_num) (first s)) (second s)
  -- Along the segment with the coordinates `(y, m)`, only `q = exp (radius d * v)` changes.
  let f (y m v : ℝ) := ψ ((m + radius d * y) / 2) (Real.exp (radius d * v))
  have along (y m v : ℝ) (hy : |y| ≤ 1 / 4) (hm : |m| ≤ 2 / 5) (lower : 0 ≤ v) (upper : v ≤ 1 / 4) :
      f y m v ≤ 1 / 8 * both ![v + -y, y, m + 3 * radius d * y] ∧
      f y m v - f (-y) m (2 * v) ≤ v / 2 * both ![v + -y, y, m + 3 * radius d * y] := by
    simp only [both]
    specialize first ![v + -y, y, m + 3 * radius d * y]
    specialize second ![v + -y, y, m + 3 * radius d * y]
    generalize ht : (box d).point _ = t at first second ⊢
    obtain ⟨log_q, ty, tz⟩ : t 0 + t 1 = radius d * v ∧ t 1 = radius d * y ∧ t 2 = (m + 3 * (radius d * y)) / 2 := by
      refine ⟨?_, ?_, ?_⟩ <;> simp [← ht, Box.point, box] <;> ring
    have scaled : |radius d * y| ≤ radius d / 4 := by
      rw [abs_mul, abs_of_pos pos]
      linarith [mul_le_mul_of_nonneg_left hy pos.le]
    have range : 0 ≤ radius d * v ∧ radius d * v ≤ radius d / 4 :=
      ⟨by positivity, by linarith [mul_le_mul_of_nonneg_left upper pos.le]⟩
    have central : Central d t := ⟨log_q ▸ range, ty ▸ scaled, by rw [abs_le] at scaled hm ⊢; constructor <;> linarith⟩
    have single : f y m v = ψ (t 2 - t 1) t.q := congrArg₂ ψ (by linarith) (congrArg _ log_q.symm)
    have double : f (-y) m (2 * v) = ψ (t 2 - 2 * t 1) (t.q ^ 2) :=
      congrArg₂ ψ (by linarith) (by rw [Params.q, sq, ← Real.exp_add]; exact congrArg _ (by linarith))
    have slope : t.q - 1 ≤ 5 / 4 * (radius d * v) := by
      rw [Params.q, log_q]
      linarith [Real.exp_le_one_add_add_sq (x := radius d * v) (by linarith),
        mul_le_mul_of_nonneg_left (show radius d * v ≤ 1 / 4 by linarith) range.1]
    rw [single, double]
    refine ⟨by linarith [bound t central], ?_⟩
    linarith [scales t central, mul_le_mul_of_nonneg_left (bound' t central) (sub_nonneg.2 central.one_le_q),
      mul_le_mul_of_nonneg_right slope (nonneg' t), mul_nonneg lower first]
  refine (le_integral_tents continuous both_nonneg (c := 3 * radius d) (abs_le.2 ⟨by linarith, by linarith⟩)
    fun y m hy hm => ?_).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  · have segment (y z : ℝ) : Continuous fun v => both ![v + -y, y, z] := continuous.comp (by fun_prop)
    have pair (v : ℝ) (lower : 0 ≤ v) (upper : v ≤ 1 / 4) :=
      And.intro (along y m v hy hm lower upper) (along (-y) m v (by rwa [abs_neg]) hm lower upper)
    rw [show 2 * L = f y m 0 + f (-y) m 0 by simp [f, value, two_mul], show (1 / 4 : ℝ) = 2 * (1 / 8) by norm_num]
    have hf (y : ℝ) : Continuous (f y m) := (cont _).comp (f := (radius d * ·)) (by fun_prop)
    refine frullani (f := fun v => f y m v + f (-y) m v) (φ := fun v => _ + _) ((hf _).add (hf _))
      ((segment _ _).add (segment _ _)) (fun _ => add_nonneg (both_nonneg _) (both_nonneg _)) (by norm_num) ?_ ?_
    all_goals
      rintro v ⟨lower, upper⟩
      have := pair v (by linarith) (by linarith)
      simp only [neg_neg] at this ⊢
      linarith
  · refine ((box d).mean_add (f := fun t => 8 * Φ t) (f' := fun t => 5 / 2 * radius d * Φ' t)
      (by fun_prop) (by fun_prop)).trans_le ?_
    rw [Box.mean_const_mul, Box.mean_const_mul]
    gcongr

end Forrelation.Projections
