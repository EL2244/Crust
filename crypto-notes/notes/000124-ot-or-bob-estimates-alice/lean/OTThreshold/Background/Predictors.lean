import Shared.Complexity.PolyTime
import Shared.Cryptography.Efficient
import Shared.Cryptography.Noise.Sampling
import OTThreshold.Background.Advantage
import OTThreshold.Background.Limits

/-! # Building predictors

With the rules of this file, the tactic `efficient` proves `PPT` for an algorithm that runs predictors, computes with their
values in `ℚ`, clips the result and draws signs with given means. -/

noncomputable section
namespace OTThreshold
open Complexity Cryptography

variable {α V : Type} [Coded V] {e : α → Tree}

/-! ## Estimates -/

namespace Estimate

theorem abs_le_one (t : Estimate) : |t.val| ≤ 1 := abs_le.2 t.2

theorem abs_cast_le (t : Estimate) : |(t.val : ℝ)| ≤ 1 := mod_cast t.abs_le_one

theorem abs_mul_le (s t : Estimate) : |(s.val * t.val : ℝ)| ≤ 1 :=
  (abs_mul _ _).trans_le (mul_le_one₀ s.abs_cast_le (abs_nonneg _) t.abs_cast_le)

/-- The point of `[-1, 1]` that is nearest to `q`. -/
def clip (q : ℚ) : Estimate := Set.projIcc (-1) 1 (by norm_num) q

theorem cast_clip (q : ℚ) : ((clip q).val : ℝ) = max (-1) (min 1 (q : ℝ)) := by simp [clip, Set.coe_projIcc]

theorem cast_clip_of_abs_le {q : ℚ} (h : |(q : ℝ)| ≤ 1) : ((clip q).val : ℝ) = q := by
  rw [cast_clip, min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

/-- Clipping does not move an estimate away from any point of `[-1, 1]`. -/
theorem abs_sub_clip_le {y : ℝ} (hy : |y| ≤ 1) (q : ℚ) : |y - (clip q).val| ≤ |y - q| := by
  have contracts := Set.abs_projIcc_sub_projIcc (by norm_num : (-1 : ℝ) ≤ 1) (c := y) (d := q)
  rwa [Set.projIcc_of_mem _ (abs_le.1 hy), Set.coe_projIcc, ← cast_clip] at contracts

/-- The sign of a bit, as an estimate. -/
def ofBit (b : F2) : Estimate := ⟨if b = 1 then -1 else 1, by split_ifs <;> norm_num⟩

@[simp] theorem cast_ofBit (b : F2) : ((ofBit b).val : ℝ) = bitSign b := by
  rcases F2.eq_zero_or_one b with rfl | rfl <;> simp [ofBit]

/-- A random sign with mean `t`, as nearly as `k` fair coins allow. -/
def randomSign (k : ℕ) (t : Estimate) : Law F2 := bernoulliBit (⌊(1 - t.val) / 2 * 2 ^ k⌋.toNat / 2 ^ k)

theorem abs_ex_randomSign_sub_le (k : ℕ) (t : Estimate) : |(randomSign k t).ex bitSign - t.val| ≤ 2 / 2 ^ k := by
  obtain ⟨lo, hi⟩ := abs_le.1 t.abs_cast_le
  have pos : (0 : ℝ) < 2 ^ k := by positivity
  have nonneg : (0 : ℚ) ≤ (1 - t.val) / 2 * 2 ^ k := mul_nonneg (by linarith [t.2.2]) (by positivity)
  rw [randomSign, Int.floor_toNat]
  have below := (Rat.cast_le (K := ℝ)).2 (Nat.floor_le nonneg)
  have above := (Rat.cast_lt (K := ℝ)).2 (Nat.lt_floor_add_one ((1 - t.val) / 2 * 2 ^ k))
  generalize ⌊(1 - t.val) / 2 * 2 ^ k⌋₊ = n at below above
  push_cast at below above
  rw [← div_le_iff₀ pos] at below
  rw [← lt_div_iff₀ pos, add_div] at above
  rw [ex_bernoulliBit (by positivity) (by linarith), bitSign_one, bitSign_zero, abs_le, ← mul_one_div 2]
  constructor <;> linarith

@[ptime] theorem btime_val {t : α → Estimate} (h : PTime e t) : BTime e fun a => (t a).val := h

@[ptime] theorem ptime_clip {q : α → ℚ} (h : BTime e q) : PTime e fun a => clip (q a) :=
  (BTime.const (-1 : ℚ)).maxRat ((BTime.const (1 : ℚ)).minRat h)

@[ptime] theorem ptime_ofBit {b : α → F2} (h : PTime e b) : PTime e fun a => ofBit (b a) :=
  .app (fun _ => ofBit) b (.const ofBit) h

@[ptime] theorem psample_randomSign {k : α → ℕ} {t : α → Estimate} (hk : PTime e k) (ht : PTime e t) :
    PSample e fun a => randomSign (k a) (t a) := psample_dyadic (by ptime) hk

end Estimate

/-! ## Predictors -/

/-- A function on a fixed finite type is a table, which an algorithm can contain. This form can be handed to the tactics. -/
theorem ptime_table {X Y : Type} [Coded X] [Finite X] [Coded Y] (table : X → Y) ⦃α : Type⦄ ⦃e : α → Tree⦄ ⦃x : α → X⦄
    (hx : PTime e x) : PTime e fun a => table (x a) := .app (fun _ => table) x (.const table) hx

theorem efficient_table {X Y : Type} [Coded X] [Finite X] [Coded Y] (table : X → Y) : Efficient fun _ : ℕ => table :=
  efficient_iff.2 (ptime_table table .var)

namespace Predictor

@[ptime] theorem psample_run (f : Predictor V) {κ : α → ℕ} {v : α → V} (hκ : PTime e κ) (hv : PTime e v) :
    PSample e fun a => f.run (κ a) (v a) := f.ppt.call hκ hv

/-- The mean of the predictor's output over its coins. -/
def mean (f : Predictor V) (κ : ℕ) (v : V) : ℝ := (f.run κ v).ex fun t => t.val

theorem abs_mean_le (f : Predictor V) (κ : ℕ) (v : V) : |f.mean κ v| ≤ 1 :=
  Law.abs_ex_le_const _ Estimate.abs_cast_le

theorem ex_mul (f : Predictor V) (κ : ℕ) (μ : Law (V × F2)) :
    (f.ex κ μ fun y t => y * t) = μ.ex fun p => bitSign p.2 * f.mean κ p.1 :=
  μ.ex_congr fun _ => Law.ex_const_mul _ _ _

/-- The predictor that outputs `q` of the value of `f`. -/
def apply (f : Predictor V) (q : Estimate → ℚ) (bounded : ∀ t, |q t| ≤ 1) (hq : BTime enc q := by ptime) : Predictor V :=
  ⟨fun κ v => (f.run κ v).map fun t => ⟨q t, abs_le.1 (bounded t)⟩,
    ppt_iff.2 (.map (ppt_iff.1 f.ppt) (hq.pull _ PTime.var))⟩

/-- The predictor that outputs the sign of a test's answer. -/
def ofTest {D : ℕ → V → Law F2} (hD : PPT D) : Predictor V :=
  ⟨fun κ v => (D κ v).map fun b => .ofBit b, by efficient [hD.call]⟩

@[simp] theorem mean_ofTest {D : ℕ → V → Law F2} (hD : PPT D) (κ : ℕ) (v : V) :
    (ofTest hD).mean κ v = (D κ v).ex bitSign := (D κ v).ex_congr Estimate.cast_ofBit

/-- The predictor that outputs the sign of a bit computed from the view. -/
def ofBit {X : ℕ → V → F2} (hX : Efficient X) : Predictor V :=
  ofTest (D := fun κ v => .pure (X κ v)) (by efficient [hX.call])

@[simp] theorem mean_ofBit {X : ℕ → V → F2} (hX : Efficient X) (κ : ℕ) (v : V) : (ofBit hX).mean κ v = bitSign (X κ v) :=
  mean_ofTest ..

/-- The test that outputs a sign whose mean is the predictor's value. -/
def toTest (f : Predictor V) (κ : ℕ) (v : V) : Law F2 := (f.run κ v).bind fun t => t.randomSign κ

theorem ppt_toTest (f : Predictor V) : PPT f.toTest := by
  unfold toTest
  efficient

theorem abs_ex_toTest_sub_le (f : Predictor V) (κ : ℕ) (v : V) : |(f.toTest κ v).ex bitSign - f.mean κ v| ≤ 2 / 2 ^ κ :=
  Law.abs_ex_sub_le_const _ (Estimate.abs_ex_randomSign_sub_le κ)

end Predictor

/-! ## Views -/

section
variable {A : Type} [Coded A] {v : α → View A}

@[ptime] theorem View.ptime_input (h : PTime e v) : PTime e fun a => (v a).input := PTree.fst h

@[ptime] theorem View.ptime_tape (h : PTime e v) : PTime e fun a => (v a).tape := (PTree.snd h).fst

@[ptime] theorem View.ptime_messages (h : PTime e v) : PTime e fun a => (v a).messages := (PTree.snd h).snd

@[ptime] theorem View.ptime_mk {x : α → A} {r : α → Tape} {t : α → List Message} (hx : PTime e x) (hr : PTime e r)
    (ht : PTime e t) : PTime e fun a => View.mk (x a) (r a) (t a) := hx.pair (hr.pair ht)

@[ptime] theorem psample_randomTape {n : α → ℕ} (hn : PTime e n) : PSample e fun a => randomTape (n a) := by
  unfold randomTape
  ptime

end
end OTThreshold
