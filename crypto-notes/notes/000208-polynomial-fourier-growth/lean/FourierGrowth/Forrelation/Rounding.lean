import Shared.Complexity.Definitions.DecisionTree
import Shared.Probability.Basic
import Shared.Probability.Fourier.Cube
import Shared.LinearAlgebra.Estimates
/-!
# Rounding real numbers to bits

A vector `w` with entries in [-1, 1] is rounded to independent bits whose signs have the means 0.999 w. The rounding can
be done in two stages: a random restriction leaves a few of the bits free, and these are then filled in uniformly.
This is how Fourier growth enters. The derivative of the mean of a test with respect to `w a` is a constant times the mean of the Fourier
coefficient at `{a}` of the restricted test (`ex_rounding_update`).
-/
noncomputable section
namespace FourierGrowth.Forrelation
open Finset Function
open Complexity (Restriction)

variable {α : Type} {w w' : α → ℝ} {t δ : ℝ}

/-- All entries lie in [-1, 1]. -/
def InBox (w : α → ℝ) : Prop := ∀ a, |w a| ≤ 1

theorem InBox.mul (h : InBox w) (h' : InBox w') : InBox (w * w') := fun a => by
  rw [Pi.mul_apply, abs_mul]
  exact mul_le_one₀ (h a) (abs_nonneg _) (h' a)

theorem InBox.update [DecidableEq α] (h : InBox w) (a : α) (ht : |t| ≤ 1) : InBox (update w a t) := fun b => by
  rw [update_apply]
  split_ifs
  exacts [ht, h b]

/-! ## One bit -/

/-- A bit whose sign has the mean 0.999 t. -/
def roundBit (t : ℝ) : Law Bool := coin ((1000 - 999 * t) / 2000)

/-- A bit that is free with probability 1/2000, and otherwise fixed to a sign of mean 1998 t / 1999. -/
def restrictBit (t : ℝ) : Law (Option Bool) :=
  (coin (1 / 2000)).bind fun free => if free then Law.pure none else (coin ((1999 - 1998 * t) / 3998)).map some

theorem ex_roundBit (ht : |t| ≤ 1) (φ : Bool → ℝ) :
    (roundBit t).ex φ = (1000 + 999 * t) / 2000 * φ false + (1000 - 999 * t) / 2000 * φ true := by
  obtain ⟨lo, hi⟩ := abs_le.1 ht
  rw [roundBit, ex_coin (by linarith) (by linarith)]
  ring

theorem ex_restrictBit (ht : |t| ≤ 1) (φ : Option Bool → ℝ) :
    (restrictBit t).ex φ =
      φ none / 2000 + (1999 + 1998 * t) / 4000 * φ (some false) + (1999 - 1998 * t) / 4000 * φ (some true) := by
  obtain ⟨lo, hi⟩ := abs_le.1 ht
  rw [restrictBit, Law.ex_bind, ex_coin (by norm_num) (by norm_num), ite_eq_left rfl, ite_eq_right Bool.false_ne_true,
    Law.ex_pure, Law.ex_map, ex_coin (by linarith) (by linarith)]
  ring

theorem ex_roundBit_bitSign (ht : |t| ≤ 1) : ((roundBit t).ex fun b => bitSign b) = 999 / 1000 * t := by
  rw [ex_roundBit ht, bitSign_true, bitSign_false]
  ring

/-! ## A string of bits -/

variable [Fintype α]

/-- Independent bits whose signs have the means 0.999 w. -/
def rounding (w : α → ℝ) : Law (α → Bool) := Law.pi fun a => roundBit (w a)

/-- The first stage of the rounding. -/
def restriction (w : α → ℝ) : Law (Restriction α) := Law.pi fun a => restrictBit (w a)

/-- The Fourier coefficient at `{a}` of the restriction of `g`. -/
def coeffOne (g : (α → Bool) → ℝ) (fixed : Restriction α) (a : α) : ℝ :=
  (unif (α → Bool)).ex fun x => g (fixed.fill x) * bitSign (x a)

/-- The mean of this coefficient. -/
def slope (g : (α → Bool) → ℝ) (a : α) (w : α → ℝ) : ℝ := (restriction w).ex fun fixed => coeffOne g fixed a

theorem ex_rounding_bitSign (hw : InBox w) (a : α) : ((rounding w).ex fun z => bitSign (z a)) = 999 / 1000 * w a :=
  (Law.ex_pi_apply (fun a => roundBit (w a)) a fun b => bitSign b).trans (ex_roundBit_bitSign (hw a))

variable [DecidableEq α]

/-- A test is a combination of products of tests of single bits. -/
private theorem eq_sum_prod (g : (α → Bool) → ℝ) (y : α → Bool) :
    g y = ∑ z : α → Bool, g z * ∏ c, if y c = z c then (1 : ℝ) else 0 := by
  rw [sum_eq_single_of_mem y (mem_univ y)]
  · simp
  · intro z _ ne
    obtain ⟨c, hc⟩ := Function.ne_iff.1 ne
    rw [prod_eq_zero (mem_univ c) (ite_eq_right hc.symm), mul_zero]

private theorem ex_rounding_eq_sum (hw : InBox w) (g : (α → Bool) → ℝ) (a : α) :
    (rounding w).ex g = ∑ z : α → Bool, g z * ((1000 + 999 * w a * bitSign (z a)) / 2000 *
      ∏ c ∈ univ.erase a, (1000 + 999 * w c * bitSign (z c)) / 2000) := by
  rw [Law.ex_eq_sum_mass]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_prod_erase _ (fun c => (1000 + 999 * w c * bitSign (z c)) / 2000) (mem_univ a), rounding,
    Law.mass_pi, mul_comm]
  refine congrArg _ (prod_congr rfl fun c _ => ?_)
  cases z c <;> simp [Law.mass, Law.pr, ex_roundBit (hw c), sub_eq_add_neg]

private theorem slope_eq_sum (hw : InBox w) (g : (α → Bool) → ℝ) (a : α) :
    slope g a w = ∑ z : α → Bool,
      g z * (bitSign (z a) / 4000 * ∏ c ∈ univ.erase a, (1000 + 999 * w c * bitSign (z c)) / 2000) := by
  let φ (z : α → Bool) (c : α) (r : Option Bool) (b : Bool) : ℝ :=
    (if r.getD b = z c then 1 else 0) * if c = a then bitSign b else 1
  have product (fixed : Restriction α) :
      coeffOne g fixed a = ∑ z : α → Bool, g z * ∏ c, (unif Bool).ex (φ z c (fixed c)) := by
    simp only [← Law.ex_pi_prod, ← Law.ex_const_mul, ← Law.ex_sum]
    rw [coeffOne, unif_pi]
    refine Law.ex_congr _ fun x => ?_
    rw [eq_sum_prod g, sum_mul]
    simp only [φ, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true, mul_assoc, Restriction.fill]
    rfl
  simp only [slope, product, Law.ex_sum, Law.ex_const_mul]
  refine sum_congr rfl fun z _ => congrArg _ ?_
  rw [restriction, Law.ex_pi_prod _ fun c r => (unif Bool).ex (φ z c r), ← mul_prod_erase _ _ (mem_univ a)]
  simp only [ex_unif, Fintype.sum_bool]
  refine congrArg₂ _ ?_ (prod_congr rfl fun c hc => ?_)
  · cases h : z a <;> simp [φ, h, ex_restrictBit (hw a)] <;> ring
  · cases h : z c <;> simp [φ, h, ex_restrictBit (hw c), ne_of_mem_erase hc] <;> ring

private theorem prod_erase_update (w : α → ℝ) (a : α) (t : ℝ) (z : α → Bool) :
    ∏ c ∈ univ.erase a, (1000 + 999 * update w a t c * bitSign (z c)) / 2000 =
      ∏ c ∈ univ.erase a, (1000 + 999 * w c * bitSign (z c)) / 2000 :=
  prod_congr rfl fun c hc => by rw [update_of_ne (ne_of_mem_erase hc)]

/-- The mean of a test is an affine function of each entry of `w`, with a slope proportional to `slope`. -/
theorem ex_rounding_update (hw : InBox w) (ht : |t| ≤ 1) (g : (α → Bool) → ℝ) (a : α) :
    (rounding (update w a t)).ex g - (rounding w).ex g = (t - w a) * (1998 * slope g a w) := by
  rw [ex_rounding_eq_sum (hw.update a ht) g a, ex_rounding_eq_sum hw g a, slope_eq_sum hw, ← sum_sub_distrib, mul_sum,
    mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [prod_erase_update, update_self]
  ring

/-- The slope in an entry does not depend on that entry. -/
theorem slope_update (hw : InBox w) (ht : |t| ≤ 1) (g : (α → Bool) → ℝ) (a : α) :
    slope g a (update w a t) = slope g a w := by
  simp only [slope_eq_sum (hw.update a ht), slope_eq_sum hw, prod_erase_update]

/-! ## Small steps -/

/-- One over the size of a small step. -/
def fine (α : Type) [Fintype α] : ℕ := Fintype.card α * 2000

omit [DecidableEq α] in
theorem fine_pos (a : α) : 0 < fine α := Nat.mul_pos (Fintype.card_pos_iff.2 ⟨a⟩) (by norm_num)

omit [DecidableEq α]

/-- Two points of the box differ by at most δ ≤ 1/(2000 N) in each of their N entries. -/
structure Step (δ : ℝ) (w w' : α → ℝ) : Prop where
  source : InBox w
  target : InBox w'
  nonneg : 0 ≤ δ
  small : fine α * δ ≤ 1
  close : ∀ a, |w' a - w a| ≤ δ

theorem Step.mul (h : Step δ w w') {s : α → ℝ} (hs : InBox s) : Step δ (w * s) (w' * s) :=
  ⟨h.source.mul hs, h.target.mul hs, h.nonneg, h.small, fun a => by
    rw [Pi.mul_apply, Pi.mul_apply, ← sub_mul, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hs a)).trans (h.close a)⟩

/-- A small step at most triples the probability of each restriction, because (1 + 1/N)^N ≤ 3. -/
theorem Step.ex_restriction_le (h : Step δ w w') {G : Restriction α → ℝ} (hG : ∀ r, 0 ≤ G r) :
    (restriction w').ex G ≤ 3 * (restriction w).ex G := by
  classical
  have one (a : α) (r : Option Bool) : (restrictBit (w' a)).mass r ≤ (1 + 2000 * δ) * (restrictBit (w a)).mass r := by
    obtain ⟨lo, hi⟩ := abs_le.1 (h.close a)
    obtain ⟨lo', hi'⟩ := abs_le.1 (h.source a)
    have := h.nonneg
    rcases r with _ | _ | _ <;>
      simp [Law.mass, Law.pr, ex_restrictBit (h.source a), ex_restrictBit (h.target a)] <;> nlinarith
  have all : (1 + 2000 * δ) ^ Fintype.card α ≤ 3 :=
    (Real.one_add_pow_le_exp_mul (by linarith [h.nonneg]) _).trans
      ((Real.exp_le_exp.2 (le_of_eq_of_le (by rw [fine]; push_cast; ring) h.small)).trans Real.exp_one_lt_three.le)
  rw [Law.ex_eq_sum_mass, Law.ex_eq_sum_mass, mul_sum]
  refine sum_le_sum fun r _ => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (mul_le_mul_of_nonneg_right all (Law.mass_nonneg _ _))) (hG r)
  rw [restriction, restriction, Law.mass_pi, Law.mass_pi, ← card_univ, ← prod_const, ← prod_mul_distrib]
  exact prod_le_prod₀ (fun a _ => Law.mass_nonneg _ _) fun a _ => one a (r a)

/-- To bound the change of `Φ` in a small step, change the entries one at a time. -/
theorem Step.abs_sub_le [DecidableEq α] (h : Step δ w w') {Φ : (α → ℝ) → ℝ} {L : α → ℝ}
    (each : ∀ v a t, Step δ w v → |t| ≤ 1 → ∃ D, Φ (update v a t) - Φ v = (t - v a) * D ∧ |D| ≤ L a) :
    |Φ w' - Φ w| ≤ δ * ∑ a, L a := by
  suffices ∀ s : Finset α, |Φ (s.piecewise w' w) - Φ w| ≤ δ * ∑ a ∈ s, L a by simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have between : Step δ w (s.piecewise w' w) := by
      refine ⟨h.source, fun b => ?_, h.nonneg, h.small, fun b => ?_⟩ <;> by_cases hb : b ∈ s <;>
        simp [hb, h.source b, h.target b, h.close b, h.nonneg]
    obtain ⟨D, change, hD⟩ := each _ a _ between (h.target a)
    rw [piecewise_insert, sum_insert ha, mul_add]
    refine (_root_.abs_sub_le _ _ _).trans (add_le_add ?_ ih)
    rw [change, abs_mul, piecewise_eq_of_notMem _ _ _ ha]
    exact mul_le_mul (h.close a) hD (abs_nonneg _) h.nonneg

end FourierGrowth.Forrelation
