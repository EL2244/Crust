import SizeDepth.Formula.Value

/-!
# The formula

For a program of `H⁴` steps we take `H` phases of `H` blocks of about `H²` bits. A scalar then has about `H` bits, and the three
parts of the depth balance at `H³`.
-/

noncomputable section

namespace SizeDepth

open Complexity Expr

variable {ι : Type} {H d : ℕ}

/-- The number `ℓ` of bits of an index, when `H ≤ 2 ^ d`. -/
def indexBits (d : ℕ) : ℕ := 4 * d + 20

/-- The number `u` of bits of a word. It is a power of 3, with `6ℓ` bits or more for each phase. -/
def wordBits (H d : ℕ) : ℕ := 3 ^ Nat.clog 3 (6 * (indexBits d * H))

theorem le_wordBits : 6 * (indexBits d * H) ≤ wordBits H d := Nat.le_pow_clog (by decide) _

theorem wordBits_le (pos : 0 < H) : wordBits H d ≤ 18 * (indexBits d * H) := by
  have : 0 < indexBits d * H := Nat.mul_pos (Nat.succ_pos _) pos
  have less := Nat.pow_pred_clog_lt_self (b := 3) (x := 6 * (indexBits d * H)) (by decide) (by omega)
  rw [wordBits]
  generalize Nat.clog 3 _ = k at less
  cases k <;> simp only [Nat.pred_succ, Nat.pow_succ, Nat.pow_zero] at less ⊢ <;> omega

theorem blockBits_le (pos : 0 < H) : (H ^ 2 / wordBits H d + 1) * wordBits H d ≤ 19 * (indexBits d * H ^ 2) := by
  have := Nat.div_mul_le_self (H ^ 2) (wordBits H d)
  have := wordBits_le (d := d) pos
  have : H ^ 2 ≤ indexBits d * H ^ 2 := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have : indexBits d * H ≤ indexBits d * H ^ 2 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) H)
  rw [Nat.add_one_mul]
  omega

theorem le_two_pow_indexBits (log : H ≤ 2 ^ d) : 38 * (indexBits d * H ^ 2) ≤ 2 ^ indexBits d :=
  calc 38 * (indexBits d * H ^ 2)
    _ ≤ (2 ^ 20 * 2 ^ (2 * d)) * (2 ^ d) ^ 2 := by
      rw [← mul_assoc, indexBits]
      exact Nat.mul_le_mul (by have := (2 * d).lt_two_pow_self; omega) (Nat.pow_le_pow_left log 2)
    _ = 2 ^ indexBits d := by rw [indexBits]; ring

/-- The parameters for `H⁴` steps of depth at most `d` (Lemma 6.1). -/
def Shape.balanced (H d : ℕ) (pos : 0 < H) (log : H ≤ 2 ^ d) : Shape where
  H := H
  K := H
  W := H ^ 2 / wordBits H d + 1
  u := wordBits H d
  ℓ := indexBits d
  pos := ⟨pos, pos, Nat.succ_pos _, Nat.pow_pos (by decide)⟩
  three_le := by rw [indexBits]; omega
  blocks_le := by
    have := le_two_pow_indexBits log
    have : H ^ 2 ≤ indexBits d * H ^ 2 := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    rw [← pow_two]
    omega
  register_le := by
    have := le_two_pow_indexBits log
    have := blockBits_le (d := d) pos
    rw [mul_left_comm]
    omega

/-- **The formula** for the bit `n` of a program: the coordinate at the multi-index zero of the sum over scalars and registers. -/
def Shape.recycled (S : Shape) (step : Program ι) (n : ℕ) : Expr SumVariable ι := S.atZero (S.coordinate 0 (S.total step n))

theorem Shape.cost_recycled_le_total (S : Shape) (step : Program ι) (n s : ℕ) : (S.recycled step n).cost s ≤
    (S.total step n).cost (6 * s + 2 * (S.h * S.ℓ)) + (S.h * S.ℓ + 8 * (s * S.ℓ)) :=
  have := S.three_mul_le s
  (S.cost_sumIndex_le 0 (cost_mul_le ((S.cost_indexIs_le ..).trans (by omega)) (S.cost_coordinate_le (S.total step n) 0))
    (by omega)).trans (by omega)

variable {step : Program ι} (pos : 0 < H) (log : H ≤ 2 ^ d) (shallow : ∀ n s, (step n).cost s ≤ s * d)

include shallow

theorem cost_le_indexBits (s n : ℕ) : (step n).cost s ≤ s * indexBits d :=
  (shallow n s).trans (Nat.mul_le_mul_left s (by rw [indexBits]; omega))

/-- **The formula is correct.** -/
theorem recycled_decides {x : ι → Bool} {z : ℕ → Bool} (computes : step.Computes x z) {n : ℕ} (lt : n < H ^ 4) :
    ((Shape.balanced H d pos log).recycled step n).Decides x (z n = true) := by
  intro γ
  set S := Shape.balanced H d pos log
  obtain ⟨P, explicit⟩ := Packing.exists_explicit (u := S.u) rfl
  have fits : n < S.h * S.b := lt.trans_le <|
    calc H ^ 4 = H * H * H ^ 2 := by ring
      _ ≤ S.h * S.b := Nat.mul_le_mul_left _ ((Nat.lt_div_mul_add (NeZero.pos S.u)).le.trans_eq (Nat.succ_mul ..).symm)
  have large : (1 + S.K * S.W * (2 * S.u)) * (2 ^ (3 * S.ℓ)) ^ S.H ≤ 2 ^ S.u := by
    have registers := Nat.mul_le_mul S.K_le S.register_le
    have : 2 ^ S.ℓ * 2 ^ S.ℓ < (2 ^ (3 * S.ℓ)) ^ S.H := lt_of_lt_of_le
      (by rw [← pow_add]; exact Nat.pow_lt_pow_right (by decide) (by have := S.three_le; omega)) (Nat.le_self_pow pos.ne' _)
    calc _ ≤ (2 ^ (3 * S.ℓ)) ^ S.H * (2 ^ (3 * S.ℓ)) ^ S.H := Nat.mul_le_mul_right _ (by rw [mul_assoc]; omega)
      _ = 2 ^ (6 * (S.ℓ * S.H)) := by ring
      _ ≤ 2 ^ S.u := Nat.pow_le_pow_right two_pos le_wordBits
  rw [Shape.recycled, Shape.eval_atZero, S.eval_coordinate P explicit x _ (Function.update_self ..),
    Shape.coord_total explicit computes (cost_le_indexBits shallow 1) large fits, ofBit_eq_one]

/-- **The formula is shallow.** A path passes `O(H d)` nodes and sums over `O(H³ d²)` bits. -/
theorem cost_recycled_le (n s : ℕ) :
    ((Shape.balanced H d pos log).recycled step n).cost s ≤ 30000 * (s * (H * (d + 1)) + H ^ 3 * (d + 1) ^ 2) := by
  set S := Shape.balanced H d pos log
  set ℓ := indexBits d
  have one : 1 ≤ ℓ := Nat.succ_pos _
  have word : S.u ≤ 18 * (ℓ * H) := wordBits_le pos
  have block : S.b ≤ 19 * (ℓ * H ^ 2) := blockBits_le pos
  calc (S.recycled step n).cost s
    _ ≤ (S.total step n).cost (6 * s + 2 * (H * H * ℓ)) + (H * H * ℓ + 8 * (s * ℓ)) := S.cost_recycled_le_total ..
    _ ≤ H * H * (2 * S.u) + H * (2 * S.b) + (H + 2) * (S.b + 11 * ((6 * s + 2 * (H * H * ℓ)) * ℓ)) +
        1 * (H * H * ℓ + 8 * (s * ℓ)) := by
      rw [one_mul, Shape.b, mul_left_comm 2 S.W]
      exact Nat.add_le_add_right (S.cost_total_le (cost_le_indexBits shallow _) n) _
    _ ≤ H * H * (2 * (18 * (ℓ * H))) + H * (2 * (19 * (ℓ * H ^ 2))) +
        (3 * H) * (19 * (ℓ * H ^ 2) + 11 * ((6 * s + 2 * (H * H * ℓ)) * ℓ)) + H * (H * H * ℓ + 8 * (s * ℓ)) := by
      gcongr <;> omega
    _ = 206 * (s * (H * ℓ)) + 66 * (H ^ 3 * ℓ ^ 2) + 132 * (H ^ 3 * (ℓ * 1)) := by ring
    _ ≤ 206 * (s * (H * (20 * (d + 1)))) + 66 * (H ^ 3 * (20 * (d + 1)) ^ 2) + 132 * (H ^ 3 * (20 * (d + 1) * (d + 1))) := by
      have : ℓ ≤ 20 * (d + 1) := by simp only [ℓ, indexBits]; omega
      gcongr; omega
    _ = 4120 * (s * (H * (d + 1))) + 29040 * (H ^ 3 * (d + 1) ^ 2) := by ring
    _ ≤ _ := by omega

end SizeDepth
