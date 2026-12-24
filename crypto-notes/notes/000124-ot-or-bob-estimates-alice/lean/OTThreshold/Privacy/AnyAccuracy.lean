import OTThreshold.Headline
import OTThreshold.Privacy.OneBit

/-! # AND with any accuracy above that of plain communication (Proposition 15.5)

Give each party a *slack*, a function of its input and of the output, such that privacy makes the other party's estimate of
it nonnegative. In plain communication the two slacks are independent given the transcript, so their product has a
nonnegative mean. Written out, that is the bound of Goyal, Mironov, Pandey and Sahai on the accuracy.

Without io-OT, Alice's estimate of Bob's slack takes the place of the transcript. It is nonnegative, and since Bob can
compute it too, her own slack has a nonnegative mean against it. (The paper uses the whole common value of Theorem 12.4, and
convexity in place of the slacks.) -/

noncomputable section
namespace OTThreshold.Privacy
open Complexity Cryptography Filter Headline

/-! ## Two numbers that look nonnegative -/

section
variable {A B : Type} [Coded A] [Coded B] {μ : ℕ → Law (A × B)}

/-- Bob's number `y` has a nonnegative mean against every nonnegative number that Alice computes. -/
def LooksNonneg (μ : ℕ → Law (A × B)) (y : Predictor B) : Prop := ∀ f : Predictor A,
  LimsupLE .univ (fun κ => (μ κ).ex fun v => (f.run κ v.1).ex fun t => -(y.mean κ v.2 * max (t.val : ℝ) 0)) 0

/-- The positive part of the estimate `f`, moved by `η` against `x`. -/
def improved (f x : Predictor A) (η : ℚ) : Predictor A :=
  ⟨fun κ v => (f.run κ v).bind fun t => (x.run κ v).map fun s => .clip (max t.val 0 - η * s.val), by efficient⟩

/-- The argument for one execution, in which `g` is Bob's copy of `f`. Of the terms after the new gain, the first is the
correlation of the two numbers, the next two have no positive mean since those look nonnegative, and the rest are small. -/
theorem gain_le_gain_improved {y : ℝ} (hy : |y| ≤ 1) (η : ℚ) (f x g : Estimate) :
    let f' : ℝ := (Estimate.clip (max f.val 0 - η * x.val)).val
    2 * y * f.val - f.val ^ 2 ≤ (2 * y * f' - f' ^ 2) + 2 * η * (x.val * y) + 2 * -(y * max ((-f.val : ℚ) : ℝ) 0) +
      2 * η * -(x.val * max (g.val : ℝ) 0) + (f.val - g.val) ^ 2 + 2 * η ^ 2 := by
  intro f'
  have clipped : (y - f') ^ 2 ≤ _ := sq_le_sq.2 (Estimate.abs_sub_clip_le hy _)
  have closer := sq_le_sq.2 (abs_max_sub_max_le_abs (f.val : ℝ) g.val 0)
  have shorter := sq_le_sq.2 (abs_max_sub_max_le_abs (f.val : ℝ) 0 0)
  have small := mul_le_of_le_one_right (sq_nonneg (η : ℝ)) ((sq_le_one_iff_abs_le_one _).2 x.abs_cast_le)
  have parts : max (-f.val : ℝ) 0 = max (f.val : ℝ) 0 - f.val := by rcases le_total (f.val : ℝ) 0 with h | h <;> simp [h]
  push_cast at clipped ⊢
  rw [max_self] at shorter
  rw [parts]
  linarith [sq_nonneg (η * x.val + (max (f.val : ℝ) 0 - max (g.val : ℝ) 0))]

/-- Without io-OT, two numbers that each look nonnegative to the other party are not negatively correlated. If they were,
Alice could improve her best estimate `f` of Bob's number by moving it against her own. -/
theorem correlation_nonneg (below : BelowThreshold μ) {x : Predictor A} {y : Predictor B} (hx : LooksNonneg (swapped μ) x)
    (hy : LooksNonneg μ y) {c : ℝ} (le : LimsupLE .univ (correlation μ x y) c) : 0 ≤ c := by
  by_contra! negative
  obtain ⟨η, pos, small⟩ := exists_rat_btwn (show 0 < -c / 3 by linarith)
  have hδ : (0 : ℝ) < η ^ 2 := by positivity
  obtain ⟨J, -, hJ, f, g, best, close⟩ := below.exists_common_estimate y hδ Set.infinite_univ
  have rest := ((le.const_mul (c := 2 * η) (by positivity)).add
    ((hy (f.apply (-·.val) fun t => (abs_neg _).trans_le t.abs_le_one)).const_mul zero_le_two)).add
    ((hx g).const_mul (c := 2 * η) (by positivity))
  obtain ⟨κ, hκ, best, rest⟩ :=
    exists_of_eventually hJ ((best (improved f x η)).and ((rest.subset J.subset_univ).eventually_le_add hδ))
  have close := close κ hκ
  have total := (μ κ).ex_mono fun v => (f.run κ v.1).ex_mono fun t => (x.run κ v.1).ex_mono fun s =>
    (g.run κ v.2).ex_mono (gain_le_gain_improved (y.abs_mean_le κ v.2) η t s)
  simp only [gain, correlation, bothRun, swapped, improved, Predictor.apply, Predictor.mean, Law.ex_bind, Law.ex_map,
    Law.ex_prod, Law.ex_add, Law.ex_neg, Law.ex_const, Law.ex_const_mul, Law.ex_mul_const, Prod.fst_swap, Prod.snd_swap]
    at best rest close total
  linarith [mul_lt_mul_of_pos_left small pos]

end

/-! ## The slacks -/

variable {V : Type} [Coded V] {l : ℚ} {ρ : ℝ} {u : Estimate}

/-- The slack of a party with the input `x` and the output `c`, where `u = 1 / l`. -/
def slack (u : Estimate) (x c : F2) : Estimate :=
  ⟨(if c = 0 then 1 else u.val) * if x = c then -u.val else 1, abs_le.1 <| (abs_mul _ _).trans_le <|
    mul_le_one₀ (by split_ifs <;> simp [u.abs_le_one]) (abs_nonneg _) (by split_ifs <;> simp [u.abs_le_one])⟩

theorem IsPrivate.slack_nonneg {view : ℕ → F2 → Law V} (hview : IsPrivate l view) (hl : 0 ≤ l) (hu : u.val * l = 1)
    {out : ℕ → V → F2} (hout : Efficient out) (f : Predictor V) :
    LimsupLE .univ (fun κ => (inputs 1).ex fun y => (view κ y).ex fun v => (f.run κ v).ex fun t =>
      -((slack u y (out κ v)).val * max (t.val : ℝ) 0)) 0 := by
  have nonneg : 0 ≤ u.val := (pos_of_mul_pos_left (one_pos.trans_eq hu.symm) hl).le
  refine hview.payoff_le hl hout f (K := u.val) (mod_cast nonneg)
    (payoff := fun y c t => -((slack u y c).val * max (t.val : ℝ) 0))
    (fun y c t => (if y = c then if c = 0 then 1 else u.val else 0) * max t.val 0) (fun _ => by ptime)
    (fun y c t => ⟨mul_nonneg (by split_ifs <;> simp [nonneg]) (le_max_right _ _), mul_le_one₀
      (by split_ifs <;> simp [u.2.2]) (le_max_right _ _) (max_le t.2.2 zero_le_one)⟩)
    fun y c t => le_of_eq ?_
  have other : y + 1 = c ↔ ¬y = c := by clear * -; decide +revert
  have hu : (u.val * l : ℝ) = 1 := mod_cast hu
  simp only [slack, other]
  generalize (if c = 0 then 1 else u.val) = weight
  split_ifs <;> push_cast
  · ring
  · linear_combination weight * max (t.val : ℝ) 0 * hu

namespace OneBit
variable (P : OneBit V l ρ (· * ·))

/-- The product of the slacks is least when the output is right. -/
theorem correlation_slack (nonneg : (0 : ℝ) ≤ u.val) :
    LimsupLE .univ (fun κ => P.mean 1 κ fun x y v => (slack u x (P.outA κ v.1)).val * (slack u y (P.outA κ v.1)).val)
      ((1 - u.val) / 4 * (1 + u.val + 2 * u.val ^ 2 - (1 + u.val) ^ 3 * ρ)) := by
  let product (x y c : F2) : ℝ := (slack u x c).val * (slack u y c).val
  let penalty (x y : F2) : ℝ := product x y (x * y + 1) - product x y (x * y)
  have split (x y c : F2) : product x y c = product x y (x * y) + penalty x y * if c ≠ x * y then 1 else 0 := by
    obtain rfl | rfl : c = x * y ∨ c = x * y + 1 := by clear * -; decide +revert
    all_goals simp [penalty]
  have le_one := (abs_le.1 u.abs_cast_le).2
  have penalty_nonneg (x y : F2) : 0 ≤ penalty x y := by
    have square := sub_nonneg.2 (pow_le_one₀ (n := 2) nonneg le_one)
    rcases F2.eq_zero_or_one x with rfl | rfl <;> rcases F2.eq_zero_or_one y with rfl | rfl <;>
      simp [penalty, product, slack, CharTwo.add_self_eq_zero] <;>
      linarith [mul_nonneg nonneg square, pow_le_one₀ (n := 4) nonneg le_one]
  refine (LimsupLE.ex (inputs 1) fun x => .ex (inputs 1) fun y =>
    (LimsupLE.const (product x y (x * y))).add ((P.accurateA x y).const_mul (penalty_nonneg x y))).mono
    (fun κ => Law.ex_mono _ fun x => Law.ex_mono _ fun y => ((P.views κ x y).ex_congr fun v => split x y _).trans_le ?_) ?_
  · rw [Law.ex_add, Law.ex_const, Law.ex_const_mul, ← Law.pr_eq]
  · simp [ex_inputs, penalty, product, slack, CharTwo.add_self_eq_zero]
    linarith

include P in
/-- **Proposition 15.5.** -/
theorem ioOTExists_and (hl : 1 < l) (accurate : andAccuracy l < ρ) : IoOTExists := by
  by_contra noOT
  have pos : 0 < l := one_pos.trans hl
  have hl' : (1 : ℝ) < l := mod_cast hl
  have pos' : (0 : ℝ) < l := mod_cast pos
  let u : Estimate := ⟨l⁻¹, by linarith [inv_pos.2 pos], inv_le_one_of_one_le₀ hl.le⟩
  have hu : u.val * l = 1 := inv_mul_cancel₀ pos.ne'
  have value : (u.val : ℝ) = (l : ℝ)⁻¹ := Rat.cast_inv l
  let payoff (s : ℝ) (t : Estimate) : ℝ := -(s * max (t.val : ℝ) 0)
  have bounded (s t : Estimate) : |payoff s.val t| ≤ 3 := by
    rcases le_total (t.val : ℝ) 0 with h | h
    · simp [payoff, h]
    · simpa only [payoff, max_eq_left h, abs_neg] using (s.abs_mul_le t).trans (by norm_num)
  let given (h : Predictor (Str 1 × V)) (r : Str 1) : Predictor V := ⟨fun κ v => h.run κ (r, v), by efficient⟩
  have bound := correlation_nonneg ((P.generated 1).belowThreshold noOT)
    (fun g => (P.bob_payoff_le (fun _ => 0) (slack u) payoff bounded g.run fun r =>
      (P.bob (input r)).slack_nonneg pos.le hu P.efficientB (given g r)).mono (fun _ => le_rfl) (Law.ex_const ..).le)
    (fun f => (P.alice_payoff_le (fun _ => 0) (slack u) payoff bounded f.run fun r =>
      (P.alice (input r)).slack_nonneg pos.le hu P.efficientA (given f r)).mono (fun _ => le_rfl) (Law.ex_const ..).le)
    ((P.correlation_le (slack u) (slack u) 1
      (by simpa only [one_mul] using P.correlation_slack (u := u) (value ▸ (inv_pos.2 pos').le))).mono
      (fun _ => (one_mul _).ge) le_rfl)
  have factor : 0 < (l - 1 : ℝ) * (l + 1) ^ 3 / (4 * l ^ 4) := by have := sub_pos.2 hl'; positivity
  refine (bound.trans_eq ?_).not_gt (mul_neg_of_pos_of_neg factor (sub_neg.2 accurate))
  rw [value, andAccuracy]
  field_simp

end OneBit
end OTThreshold.Privacy
