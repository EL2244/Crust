import OwnKey.Background.Blocks
import OwnKey.Background.Depth

/-! # Addition is shallow

This is carry lookahead. The carry out of a segment of positions is an affine function of the carry into it, and the
coefficients for a segment come from those for its two halves in two levels of gates. -/

namespace OwnKey
open Complexity Cryptography

/-- The carry into position i when a and b are added. -/
def carryInto (a b i : ℕ) : F2 := binDigit (a + b) i + (binDigit a i + binDigit b i)

private theorem binDigit_eq_cast (a i : ℕ) : binDigit a i = (a / 2 ^ i : ℕ) := by
  rw [binDigit, Nat.testBit_eq_decide_div_mod_eq, ← ZMod.natCast_mod]
  rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ i) with parity | parity <;> rw [parity] <;> rfl

theorem carryInto_zero (a b : ℕ) : carryInto a b 0 = 0 := by
  simp [carryInto, binDigit_eq_cast, LinearBits.add_self]

theorem carryInto_succ (a b i : ℕ) :
    carryInto a b (i + 1) = binDigit a i * binDigit b i + (binDigit a i + binDigit b i) * carryInto a b i := by
  obtain ⟨c, is_bit, sum⟩ : ∃ c < 2, (a + b) / 2 ^ i = a / 2 ^ i + b / 2 ^ i + c :=
    ⟨_, by split_ifs <;> omega, Nat.add_div i.two_pow_pos⟩
  have next (x y : ℕ) : (x + y + c) / 2 = x / 2 + y / 2 + ((x : F2).val + (y : F2).val + c) / 2 := by
    simp only [ZMod.val_natCast]
    omega
  have adder : ∀ c < 2, ∀ x y : F2, ((x.val + y.val + c) / 2 : ℕ) = x * y + (x + y) * c := by decide
  simp only [carryInto, binDigit_eq_cast, pow_succ, ← Nat.div_div_eq_div_mul, sum]
  rw [next]
  simp only [Nat.cast_add, LinearBits.add_add_cancel_middle, adder c is_bit]

variable {μ n : ℕ}

/-- For a segment of w ≤ 2^t positions, the two coefficients have depth 2t + 1. -/
private theorem carry_lookahead {a b : Str μ → ℕ} (ha : ∀ i, HasDepth (fun x => binDigit (a x) i) 0)
    (hb : ∀ i, HasDepth (fun x => binDigit (b x) i) 0) (t i w : ℕ) (short : w ≤ 2 ^ t) :
    ∃ generate propagate : Str μ → F2, HasDepth generate (2 * t + 1) ∧ HasDepth propagate (2 * t + 1) ∧
      ∀ x, carryInto (a x) (b x) (i + w) = generate x + propagate x * carryInto (a x) (b x) i := by
  induction t generalizing i w with
  | zero =>
    obtain rfl | rfl : w = 0 ∨ w = 1 := by omega
    · exact ⟨_, _, .const 0, .const 1, by simp⟩
    · exact ⟨_, _, .gate (· * ·) (ha i) (hb i), .gate (· + ·) (ha i) (hb i), fun _ => carryInto_succ ..⟩
  | succ t ih =>
    obtain ⟨u, v, u_le, v_le, rfl⟩ : ∃ u v, u ≤ 2 ^ t ∧ v ≤ 2 ^ t ∧ w = u + v := ⟨w / 2, w - w / 2, by omega⟩
    obtain ⟨g₁, p₁, hg₁, hp₁, low⟩ := ih i u u_le
    obtain ⟨g₂, p₂, hg₂, hp₂, high⟩ := ih (i + u) v v_le
    refine ⟨fun x => g₂ x + p₂ x * g₁ x, fun x => p₂ x * p₁ x,
      .gate (· + ·) (hg₂.mono (Nat.le_succ _)) (.gate (· * ·) hp₂ hg₁),
      (HasDepth.gate (· * ·) hp₂ hp₁).mono (by omega), fun x => ?_⟩
    rw [← add_assoc, high, low]
    ring

/-- Every bit of the sum of two blocks has logarithmic depth. -/
theorem hasDepth_addMod {f g : Str μ → Str n} (hf : IsProj f) (hg : IsProj g) (j : Fin n) :
    HasDepth (fun x => (f x ⊞ₙ g x) j) (2 * n.log2 + 4) := by
  have digits {h : Str μ → Str n} (free : IsProj h) (i : ℕ) {d : ℕ} : HasDepth (fun x => binDigit (num (h x)) i) d := by
    simp only [binDigit_num]
    split_ifs <;> exact .of_isProj (by fun_prop)
  obtain ⟨generate, _, shallow, -, carry⟩ :=
    carry_lookahead (digits hf ·) (digits hg ·) (n.log2 + 1) 0 j (j.2.trans Nat.lt_log2_self).le
  refine (HasDepth.gate (· + ·) shallow (.gate (· + ·) (digits hf j) (digits hg j))).congr fun x => ?_
  have carry := carry x
  rw [carryInto_zero, mul_zero, add_zero, zero_add] at carry
  rw [← carry]
  exact (LinearBits.add_add_cancel_right ..).symm

end OwnKey
