import OTThreshold.Background.Coupling
import OTThreshold.Criterion

/-! # Private protocols with inputs of one bit

The parties run such a protocol on random inputs, and each turns its input and the common output into a sign. This file says
what has to be checked for those signs to be past the threshold. The privacy factor `l` is rational, at the price of a slight
increase. -/

noncomputable section
namespace OTThreshold.Privacy
open Complexity Cryptography Filter

variable {V W : Type} [Coded V] [Coded W] {l : ℚ}

/-- An input that is `0` with probability `2⁻ᵏ`. -/
def input {k : ℕ} (r : Str k) : F2 := if r = 0 then 0 else 1

def inputs (k : ℕ) : Law F2 := law fun r : Str k => input r

theorem ex_inputs (k : ℕ) (φ : F2 → ℝ) : (inputs k).ex φ = 1 / 2 ^ k * φ 0 + (1 - 1 / 2 ^ k) * φ 1 := by
  simp only [inputs, input, ex_law, apply_ite φ]
  rw [Law.ex_ite, pr_unif_eq]
  simp

/-! ## One party -/

/-- `view κ y` is a party's view when the other party's input is `y`. No efficient test changes the odds on `y` by more than
a factor `l`. -/
def IsPrivate (l : ℚ) (view : ℕ → F2 → Law V) : Prop :=
  ∀ D : ℕ → V → Law F2, PPT D → ∀ y y',
    LimsupLE .univ (fun κ => ((view κ y).bind (D κ)).pr (· = 1) - l * ((view κ y').bind (D κ)).pr (· = 1)) 0

namespace IsPrivate
variable {view : ℕ → F2 → Law V}

theorem bind (h : IsPrivate l view) {f : ℕ → V → Law W} (hf : PPT f) : IsPrivate l fun κ y => (view κ y).bind (f κ) :=
  fun D hD => h (fun κ v => (f κ v).bind (D κ)) (by efficient [hf.call, hD.call])

/-- Tests may have values in `[0, 1]`, as in the paper's equation 15.1. -/
theorem test (h : IsPrivate l view) (hl : 0 ≤ l) {q : V → ℚ} (hq : BTime enc q) (nonneg : ∀ v, 0 ≤ q v) (le : ∀ v, q v ≤ 1)
    (y y' : F2) : LimsupLE .univ (fun κ => ((view κ y).ex fun v => q v) - l * (view κ y').ex fun v => q v) 0 := by
  let D (κ : ℕ) (v : V) : Law F2 := (Estimate.clip (1 - 2 * q v)).randomSign κ
  have call ⦃α : Type⦄ ⦃e : α → Tree⦄ ⦃v : α → V⦄ (hv : PTime e v) : BTime e fun a => q (v a) := hq.pull v hv
  have close (κ : ℕ) (μ : Law V) : |(μ.bind (D κ)).pr (· = 1) - μ.ex fun v => q v| ≤ 2 / 2 ^ κ :=
    μ.abs_ex_sub_le_const (φ := fun v => (D κ v).pr (· = 1)) fun v => by
      have lo : (0 : ℝ) ≤ q v := mod_cast nonneg v
      have hi : (q v : ℝ) ≤ 1 := mod_cast le v
      have sign := Estimate.abs_ex_randomSign_sub_le κ (.clip (1 - 2 * q v))
      rw [Estimate.cast_clip_of_abs_le (by push_cast; exact abs_le.2 ⟨by linarith, by linarith⟩),
        Law.ex_bitSign (D κ v) fun b => b] at sign
      push_cast at sign
      obtain ⟨below, above⟩ := abs_le.1 sign
      exact abs_le.2 ⟨by linarith, by linarith⟩
  have hl : (0 : ℝ) ≤ l := mod_cast hl
  have rounding : LimsupLE .univ (fun κ => 2 / 2 ^ κ) 0 := (NegligibleOn.div_two_pow 2).limsupLE
  refine (((h D (by unfold D; efficient [call]) y y').add rounding).add (rounding.const_mul hl)).mono (fun κ => ?_) (by simp)
  linarith [(abs_le.1 (close κ (view κ y))).1, mul_le_mul_of_nonneg_left (abs_le.1 (close κ (view κ y'))).2 hl]

/-- A test that looks at the common output and at the value of a predictor. -/
theorem test_predictor (h : IsPrivate l view) (hl : 0 ≤ l) {out : ℕ → V → F2} (hout : Efficient out) (f : Predictor V)
    (q : F2 → Estimate → ℚ) (hq : BTime enc fun p : F2 × Estimate => q p.1 p.2)
    (range : ∀ c t, 0 ≤ q c t ∧ q c t ≤ 1) (y y' : F2) :
    LimsupLE .univ (fun κ => ((view κ y).ex fun v => (f.run κ v).ex fun t => q (out κ v) t) -
      l * (view κ y').ex fun v => (f.run κ v).ex fun t => q (out κ v) t) 0 :=
  (h.bind (f := fun κ v => (f.run κ v).map fun t => (out κ v, t)) (by efficient [hout.call])).test hl hq
    (fun _ => (range _ _).1) (fun _ => (range _ _).2) y y'

/-- A payoff that is at most `a`, but for terms that privacy keeps below zero, is at most `a` on a uniform input. -/
theorem payoff_le (h : IsPrivate l view) (hl : 0 ≤ l) {out : ℕ → V → F2} (hout : Efficient out) (f : Predictor V)
    {payoff : F2 → F2 → Estimate → ℝ} {a K : ℝ} (hK : 0 ≤ K) (q : F2 → F2 → Estimate → ℚ)
    (hq : ∀ y, BTime enc fun p : F2 × Estimate => q y p.1 p.2) (range : ∀ y c t, 0 ≤ q y c t ∧ q y c t ≤ 1)
    (le : ∀ y c t, payoff y c t ≤ a + K * (q y c t - l * q (y + 1) c t)) :
    LimsupLE .univ (fun κ => (inputs 1).ex fun y => (view κ y).ex fun v => (f.run κ v).ex (payoff y (out κ v))) a := by
  have privacy (y : F2) := h.test_predictor hl hout f (q y) (hq y) (range y) y
  refine ((LimsupLE.const a).add (((privacy 0 1).add (privacy 1 0)).const_mul (c := K / 2) (by positivity))).mono
    (fun κ => ?_) (by simp)
  refine ((inputs 1).ex_mono fun y => (view κ y).ex_mono fun v => (f.run κ v).ex_mono (le y (out κ v))).trans_eq ?_
  simp only [ex_inputs, Law.ex_add, Law.ex_sub, Law.ex_const_mul, Law.ex_const, zero_add, CharTwo.add_self_eq_zero]
  ring

end IsPrivate

/-- The other party draws its input `y` from `inputs`, and when the common output is `c` it outputs a sign of mean `g y c`.
This party's mean-square advantage in estimating that sign is at most `a`. -/
def GainLE (inputs : Law F2) (view : ℕ → F2 → Law V) (out : ℕ → V → F2) (g : F2 → F2 → Estimate) (a : ℝ) : Prop :=
  ∀ h : Predictor V, LimsupLE .univ (fun κ => inputs.ex fun y => (view κ y).ex fun v => (h.run κ v).ex fun t =>
    2 * (g y (out κ v)).val * t.val - t.val ^ 2) a

/-! ## Two parties -/

/-- Two copies `C` and `C'` of the output, which nearly always agree, may stand for each other. -/
theorem _root_.OTThreshold.LimsupLE.of_agree {ι Ω : Type} (w : Law ι) {μ : ι → ℕ → Law Ω} {C C' : ℕ → Ω → F2} {a M : ℝ}
    (agree : ∀ i, LimsupLE .univ (fun κ => (μ i κ).pr fun ω => C κ ω ≠ C' κ ω) 0) (F : ℕ → ι → Ω → F2 → ℝ) (hM : 0 ≤ M)
    (bounded : ∀ κ i ω c, |F κ i ω c| ≤ M)
    (h : LimsupLE .univ (fun κ => w.ex fun i => (μ i κ).ex fun ω => F κ i ω (C κ ω)) a) :
    LimsupLE .univ (fun κ => w.ex fun i => (μ i κ).ex fun ω => F κ i ω (C' κ ω)) a := by
  refine (h.add (.ex w fun i => (agree i).const_mul (c := 2 * M) (by positivity))).mono (fun κ => ?_) (by simp)
  simp only [← Law.ex_add, ne_comm (a := C _ _)]
  exact w.ex_mono fun i => ex_le_ex_add_pr_ne _ _ _ (F κ i) (bounded κ i)

/-- The views when the parties draw their own inputs. -/
def onRandomInputs (views : ℕ → F2 → F2 → Law (V × V)) (k κ : ℕ) : Law ((Str k × V) × Str k × V) :=
  ((unif (Str k)).prod (unif (Str k))).bind fun r => (views κ (input r.1) (input r.2)).map fun v => ((r.1, v.1), (r.2, v.2))

/-- A party computes the number `f x c` from its input `x` and the output `c`. -/
def tabulated {out : ℕ → V → F2} (hout : Efficient out) (k : ℕ) (f : F2 → F2 → Estimate) : Predictor (Str k × V) :=
  ⟨fun κ v => .pure (f (input v.1) (out κ v.2)), ppt_iff.2 <| .pure <|
    ptime_table (fun p : Str k × F2 => f (input p.1) p.2) (x := fun p : Σ _, Str k × V => (p.2.1, out p.1 p.2.2))
      (by ptime [hout.call])⟩

/-- A protocol for `φ` with accuracy `ρ` and privacy factor `l`. -/
structure OneBit (V : Type) [Coded V] (l : ℚ) (ρ : ℝ) (φ : F2 → F2 → F2) where
  views : ℕ → F2 → F2 → Law (V × V)
  outA : ℕ → V → F2
  outB : ℕ → V → F2
  efficientA : Efficient outA
  efficientB : Efficient outB
  generated : ∀ k, Generated (onRandomInputs views k)
  common : ∀ x y, LimsupLE .univ (fun κ => (views κ x y).pr fun v => outA κ v.1 ≠ outB κ v.2) 0
  accurateA : ∀ x y, LimsupLE .univ (fun κ => (views κ x y).pr fun v => outA κ v.1 ≠ φ x y) (1 - ρ)
  alice : ∀ x, IsPrivate l fun κ y => (views κ x y).map Prod.fst
  bob : ∀ y, IsPrivate l fun κ x => (views κ x y).map Prod.snd

namespace OneBit
variable {ρ : ℝ} {φ : F2 → F2 → F2} (P : OneBit V l ρ φ)

theorem accurateB (x y : F2) : LimsupLE .univ (fun κ => (P.views κ x y).pr fun v => P.outB κ v.2 ≠ φ x y) (1 - ρ) :=
  ((P.accurateA x y).add (P.common x y)).mono (fun _ => Law.pr_le_add _ fun _ => by grind) (add_zero _).le

/-- The mean of a function of the two inputs and the two views. -/
def mean (k κ : ℕ) (F : F2 → F2 → V × V → ℝ) : ℝ := (inputs k).ex fun x => (inputs k).ex fun y => (P.views κ x y).ex (F x y)

/-- The correlation of the parties' numbers may be computed from Alice's copy of the output. -/
theorem correlation_le {k : ℕ} {a : ℝ} (f g : F2 → F2 → Estimate) (s : ℝ)
    (h : LimsupLE .univ (fun κ => P.mean k κ fun x y v => s * ((f x (P.outA κ v.1)).val * (g y (P.outA κ v.1)).val)) a) :
    LimsupLE .univ (fun κ => s * (onRandomInputs P.views k κ).ex fun v =>
      (tabulated P.efficientA k f).mean κ v.1 * (tabulated P.efficientB k g).mean κ v.2) a := by
  simp only [← Law.ex_const_mul]
  exact LimsupLE.of_agree ((inputs k).prod (inputs k)) (fun p => P.common p.1 p.2)
    (fun κ p v c => s * ((f p.1 (P.outA κ v.1)).val * (g p.2 c).val)) (abs_nonneg s)
    (fun _ _ _ _ => (abs_mul _ _).trans_le (mul_le_of_le_one_right (abs_nonneg s) (Estimate.abs_mul_le _ _))) h

section
variable {k : ℕ} (a : F2 → ℝ) (g : F2 → F2 → Estimate) (payoff : ℝ → Estimate → ℝ)
  (bounded : ∀ s t : Estimate, |payoff s.val t| ≤ 3) (h : ℕ → Str k × V → Law Estimate)
include bounded

/-- What Alice earns by her estimate `h` of Bob's number is the average of what she earns with each of her inputs. -/
theorem alice_payoff_le (le : ∀ r, LimsupLE .univ (fun κ => (inputs k).ex fun y =>
      (P.views κ (input r) y).ex fun v => (h κ (r, v.1)).ex (payoff (g y (P.outA κ v.1)).val)) (a (input r))) :
    LimsupLE .univ (fun κ => (onRandomInputs P.views k κ).ex fun v =>
      (h κ v.1).ex (payoff ((tabulated P.efficientB k g).mean κ v.2))) ((inputs k).ex a) :=
  .ex (unif (Str k)) fun r => .of_agree (inputs k) (P.common (input r))
    (fun κ y v c => (h κ (r, v.1)).ex (payoff (g y c).val)) zero_le_three
    (fun _ _ _ _ => Law.abs_ex_le_const _ (bounded _)) (le r)

theorem bob_payoff_le (le : ∀ r, LimsupLE .univ (fun κ => (inputs k).ex fun x =>
      (P.views κ x (input r)).ex fun v => (h κ (r, v.2)).ex (payoff (g x (P.outB κ v.2)).val)) (a (input r))) :
    LimsupLE .univ (fun κ => (onRandomInputs P.views k κ).ex fun v =>
      (h κ v.2).ex (payoff ((tabulated P.efficientA k g).mean κ v.1))) ((inputs k).ex a) :=
  (LimsupLE.ex (unif (Str k)) fun r => .of_agree (inputs k)
    (fun x => (P.common x (input r)).mono (fun _ => Law.pr_mono _ fun _ => Ne.symm) le_rfl)
    (fun κ x v c => (h κ (r, v.2)).ex (payoff (g x c).val)) zero_le_three
    (fun _ _ _ _ => Law.abs_ex_le_const _ (bounded _)) (le r)).mono
    (fun _ => ((unif (Str k)).ex_comm (unif (Str k)) _).le) le_rfl

end

/-- The protocol stays private against tests with the advice `z`. -/
structure Resists (z : ℕ → Advice) : Prop where
  alice : ∀ x, IsPrivate l fun κ y => (P.views κ x y).map fun v => (v.1, z κ)
  bob : ∀ y, IsPrivate l fun κ x => (P.views κ x y).map fun v => (v.2, z κ)

/-- Let Alice output a sign of mean `f x c` and Bob one of mean `g y c`. If the correlation is at least `α`, and a party with
the input `x` has mean-square advantage at most `a x`, which on average is less than `α`, then there is OT. -/
theorem otExists {Z : Set (ℕ → Advice)} (k : ℕ) (f g : F2 → F2 → Estimate) (a : F2 → ℝ) {α : ℝ}
    (margin : |(inputs k).ex a| < α)
    (correlation : LimsupLE .univ
      (fun κ => P.mean k κ fun x y v => -((f x (P.outA κ v.1)).val * (g y (P.outA κ v.1)).val)) (-α))
    (alice : ∀ z ∈ Z, ∀ x,
      GainLE (inputs k) (fun κ y => (P.views κ x y).map fun v => (v.1, z κ)) (fun κ v => P.outA κ v.1) g (a x))
    (bob : ∀ z ∈ Z, ∀ y,
      GainLE (inputs k) (fun κ x => (P.views κ x y).map fun v => (v.2, z κ)) (fun κ v => P.outB κ v.1) f (a y)) :
    OTExistsAgainst Z .univ := by
  obtain ⟨α', above, below⟩ := exists_between margin
  let gain (s : ℝ) (t : Estimate) : ℝ := 2 * s * t.val - t.val ^ 2
  have bounded (s t : Estimate) : |gain s.val t| ≤ 3 := by
    obtain ⟨_, _⟩ := abs_le.1 (s.abs_mul_le t)
    obtain ⟨_, _⟩ := abs_le.1 (t.abs_mul_le t)
    exact abs_le.2 ⟨by simp only [gain]; linarith, by simp only [gain]; linarith⟩
  let given (h : Predictor ((Str k × V) × Advice)) (r : Str k) : Predictor (V × Advice) :=
    ⟨fun κ v => h.run κ ((r, v.1), v.2), by efficient⟩
  refine (P.generated k).threshold_signs (tabulated P.efficientA k f) (tabulated P.efficientB k g)
    ((Real.sqrt_mul_self_eq_abs _).trans_lt above) ?_ (fun z hz h => ?_) fun z hz h => ?_
  · exact ((P.correlation_le f g (-1) (by simpa only [neg_one_mul] using correlation)).eventually_le (neg_lt_neg below)).mono
      fun κ le => by linarith
  · exact P.alice_payoff_le a g gain bounded (fun κ v => h.run κ (v, z κ)) fun r => alice z hz (input r) (given h r)
  · exact P.bob_payoff_le a f gain bounded (fun κ v => h.run κ (v, z κ)) fun r => bob z hz (input r) (given h r)

end OneBit
end OTThreshold.Privacy
