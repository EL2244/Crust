import Shared.Complexity.Machines.SpaceCounting
import Shared.Complexity.PolyTime
import Shared.Probability.Fourier.CharacterSums

/-!
# Adding exponentially many eighth roots of unity in polynomial space

The real part of such a sum is `A + B / √2`. The integers `A` and `B` are differences of counts, and counting takes only
polynomial space. So the real part can be compared exactly with a threshold.
-/

noncomputable section
namespace QuantumOracleQueries.Paths
open Complexity

/-! ## The eighth roots of unity -/

/-- `ω d` is `exp (i d π / 4)`. -/
def ω : AddChar (ZMod 8) ℂ := ZMod.stdAddChar

theorem ω_natCast (k : ℕ) : ω k = Complex.exp ((k * Real.pi / 4 : ℝ) * Complex.I) := by
  rw [ω, ← Int.cast_natCast, ZMod.stdAddChar_coe]
  push_cast
  ring_nf

theorem ω_one : ω 1 = ⟨√2 / 2, √2 / 2⟩ := by
  rw [← Nat.cast_one, ω_natCast, Complex.ext_iff, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  simp [Real.cos_pi_div_four, Real.sin_pi_div_four]

theorem ω_eq (d : ZMod 8) : ω d = Complex.I ^ (d.val / 2) * ⟨√2 / 2, √2 / 2⟩ ^ (d.val % 2) := by
  have two := Real.mul_self_sqrt (zero_le_two (α := ℝ))
  have square : ω 1 ^ 2 = Complex.I := by
    rw [ω_one, sq]
    exact Complex.ext (by simp) (by simp; linarith)
  rw [← ω_one, ← square, ← pow_mul, ← pow_add, Nat.div_add_mod, ← AddChar.map_nsmul_eq_pow]
  simp

/-- The real part of `ω d` is `rationalPart d + irrationalPart d / √2`. -/
def rationalPart (d : ZMod 8) : ℤ := if d.val = 0 then 1 else if d.val = 4 then -1 else 0

@[inherit_doc rationalPart] def irrationalPart (d : ZMod 8) : ℤ :=
  if d.val = 1 ∨ d.val = 7 then 1 else if d.val = 3 ∨ d.val = 5 then -1 else 0

theorem re_ω (d : ZMod 8) : (ω d).re = rationalPart d + irrationalPart d * (√2 / 2) := by
  have small := d.val_lt
  rw [ω_eq, rationalPart, irrationalPart]
  interval_cases d.val <;> simp [pow_succ]

/-! ## Long sums -/

variable {α : Type} {e : α → Tree} {m : α → ℕ}

/-- A sum of signs is the difference of two counts. -/
theorem spaceFun_sum_signs {f : α → List Bool → ℤ} (hf : PTime (ext e fun _ => List Bool) fun p => f p.1 p.2)
    (hm : PTime e m) (sign : ∀ a w, |f a w| ≤ 1) :
    SpaceFun e fun a => Binary.mk (∑ w : Fin (m a) → Bool, f a (List.ofFn w)) := by
  have count (s : ℤ) := SpaceDec.count (r := fun a w => f a w = s) (PDec.space (by ptime)) hm
  refine (((count 1).pair (count (-1))).map (fun _ c => Binary.mk ((c.1.val : ℤ) - c.2.val)) (by ptime)).congr fun a => ?_
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine congrArg Binary.mk (Finset.sum_congr rfl fun w _ => ?_)
  have := abs_le.1 (sign a (List.ofFn w))
  split_ifs <;> omega

/-- Squaring while keeping the sign preserves order. This removes the square root from a comparison. -/
theorem mul_abs_le_mul_abs {x y : ℝ} : x * |x| ≤ y * |y| ↔ x ≤ y := by
  refine StrictMono.le_iff_le (f := fun x : ℝ => x * |x|) fun x y less => ?_
  rcases abs_cases x with ⟨hx, _⟩ | ⟨hx, _⟩ <;> rcases abs_cases y with ⟨hy, _⟩ | ⟨hy, _⟩ <;> simp only [hx, hy] <;> nlinarith

/-- In polynomial space, the real part of a sum of `2 ^ m` roots of unity can be compared with a half-integer. -/
theorem spaceDec_le_sum_re {d : α → List Bool → ZMod 8} {t : α → ℤ}
    (hd : PTime (ext e fun _ => List Bool) fun p => d p.1 p.2) (hm : PTime e m) (ht : BTime e t) :
    SpaceDec e fun a => (t a : ℝ) / 2 ≤ ∑ w : Fin (m a) → Bool, (ω (d a (List.ofFn w))).re := by
  have A := spaceFun_sum_signs (f := fun a w => rationalPart (d a w)) (by unfold rationalPart; ptime) hm
    fun _ _ => by unfold rationalPart; split_ifs <;> simp
  have B := spaceFun_sum_signs (f := fun a w => irrationalPart (d a w)) (by unfold irrationalPart; ptime) hm
    fun _ _ => by unfold irrationalPart; split_ifs <;> simp
  have compare (t A B : ℤ) : (t : ℝ) / 2 ≤ A + B * (√2 / 2) ↔ (t - 2 * A) * |t - 2 * A| ≤ 2 * (B * |B|) := by
    have square : 2 * ((B : ℝ) * |(B : ℝ)|) = √2 * B * |√2 * B| := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2), mul_mul_mul_comm, Real.mul_self_sqrt zero_le_two]
    rw [← Int.cast_le (R := ℝ)]
    push_cast
    rw [square, mul_abs_le_mul_abs]
    constructor <;> intro <;> linarith
  refine ((A.pair B).test (fun a s => (t a - 2 * s.1.val) * |t a - 2 * s.1.val| ≤ 2 * (s.2.val * |s.2.val|))
    (by polytime)).congr fun a => ?_
  rw [← compare]
  simp only [re_ω, Finset.sum_add_distrib, Finset.sum_mul, Int.cast_sum]

end QuantumOracleQueries.Paths
