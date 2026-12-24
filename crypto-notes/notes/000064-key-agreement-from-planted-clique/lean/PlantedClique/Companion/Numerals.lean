import PlantedClique.TensorPca.Numerals
import Shared.Complexity.Circuit.Bool

/-!
# Two ways to write a negative number

This paper writes numbers in two's complement, and the Lean of the companion note 000188 writes a sign and an absolute value.
Small circuits translate between the two, given one more place on each side of the point.
-/

noncomputable section

namespace PlantedClique.Companion

open CliqueToHypergraph Complexity Finset

variable {S : ℕ}

/-! ## Reading -/

/-- From a sign and an absolute value to two's complement. We drop the outermost places, and complement the digits of a
negative number. -/
def toComplement (b : CliqueToHypergraph.Numeral (S + 1)) : Numeral S :=
  (b.1, fun i => xor b.1 (b.2 ⟨i + 1, by omega⟩))

/-- The floor of a negative fraction `x` is `-⌊|x|⌋ - 1`, so its last digit is the complement of that of `⌊|x|⌋`. -/
private theorem last_digit {x : ℝ} (fraction : x ∉ Set.range Int.cast) :
    xor (decide (x < 0)) (decide (⌊|x|⌋₊ % 2 = 1)) = decide (⌊x⌋ % 2 = 1) := by
  have floor : ⌊|x|⌋₊ = if x < 0 then -(⌊x⌋ + 1) else ⌊x⌋ := by
    rw [Int.natCast_floor_eq_floor (abs_nonneg x), ← (Int.ceil_eq_floor_add_one_iff_notMem x).2 fraction]
    grind [Int.floor_neg, abs_of_nonneg]
  grind

/-- The translation is right, provided that the digits of the number go on beyond those that are read. -/
theorem toComplement_of {y : ℝ} (endless : ∀ z : ℤ, y * 2 ^ (S + 1) ≠ z) :
    toComplement (.of (S + 1) y) = digits S y := by
  refine Prod.ext rfl (funext fun i => ?_)
  show xor (decide (y < 0)) (⌊|y| * 2 ^ (S + 1)⌋₊.testBit (i + 1)) = decide (⌊y * 2 ^ S / 2 ^ i.val⌋ % 2 = 1)
  -- Move the point, so that the digit `i` of `y` becomes the last digit before the point of `x`.
  generalize place : y * 2 ^ S / 2 ^ i.val = x
  have shifted : y * 2 ^ (S + 1) = x * (2 ^ (i.val + 1) : ℕ) := by rw [← place]; push_cast; field_simp; ring
  have sign : decide (y < 0) = decide (x < 0) := by simp [← place, div_lt_iff₀, ← lt_div_iff₀]
  have magnitude : |y| * 2 ^ (S + 1) / (2 ^ (i.val + 1) : ℕ) = |x| := by
    simpa [abs_mul, div_eq_iff] using congrArg abs shifted
  rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.floor_div_natCast, magnitude, sign]
  exact last_digit fun ⟨z, whole⟩ => endless (z * 2 ^ (i.val + 1)) (by simp [shifted, whole])

/-- It takes one gate for each digit. -/
theorem hasCirc_toComplement : HasCirc (toComplement (S := S)) (2 * S) :=
  have sign : HasCirc (fun b : CliqueToHypergraph.Numeral (S + 1) => b.1) 0 := IsProj.id.fst.hasCirc
  have digit (j) : HasCirc (fun b : CliqueToHypergraph.Numeral (S + 1) => b.2 j) 0 :=
    ((IsProj.apply j).comp IsProj.id.snd).hasCirc
  (sign.prodMk (.pi_const fun i : Fin (2 * S) => sign.boolOp xor (digit ⟨i + 1, by omega⟩))).mono (by simp)

/-! ## Writing -/

/-- The digits, with a zero below them and copies of the sign above. -/
def extended (w : Numeral S) : ℕ → Bool
  | 0 => false
  | i + 1 => if h : i < 2 * S then w.2 ⟨i, h⟩ else w.1

/-- From two's complement to a sign and an absolute value. A negative number is negated by complementing all digits
above its lowest 1. -/
def toMagnitude (w : Numeral S) : CliqueToHypergraph.Numeral (S + 1) :=
  (w.1, fun j => xor (extended w j) (w.1 && (List.range j).any (extended w)))

/-- The number whose lowest `k` digits are given. -/
private def number (digit : ℕ → Bool) (k : ℕ) : ℝ := ∑ j ∈ range k, if digit j then 2 ^ j else 0

/-- Complementing the digits above the lowest 1 does negate a number, modulo `2 ^ k`. -/
private theorem number_negated (digit : ℕ → Bool) (k : ℕ) : number (fun j => xor (digit j) ((List.range j).any digit)) k
    = (if (List.range k).any digit then 2 ^ k else 0) - number digit k := by
  induction k with
  | zero => simp [number]
  | succ k ih =>
    rw [number, sum_range_succ, ← number, ih, number.eq_1 digit (k + 1), sum_range_succ, ← number, List.range_succ,
      List.any_append, List.any_cons, List.any_nil, pow_succ]
    cases digit k <;> cases (List.range k).any digit <;> simp <;> ring

/-- The translation keeps the value. -/
theorem value_toMagnitude (w : Numeral S) : (toMagnitude w).value = value w := by
  have written : (toMagnitude w).value = (if w.1 then -1 else 1) *
      (number (fun j => xor (extended w j) (w.1 && (List.range j).any (extended w))) (2 * (S + 1)) / 2 ^ (S + 1)) := by
    simp only [number, ← Fin.sum_univ_eq_sum_range, sum_div, ite_div, zero_div]
    rfl
  have unsigned : number (extended w) (2 * (S + 1))
      = ((∑ i, if w.2 i then (2 : ℝ) ^ i.val else 0) + if w.1 then 2 ^ (2 * S) else 0) * 2 := by
    rw [number, show 2 * (S + 1) = 2 * S + 1 + 1 by ring, sum_range_succ', sum_range_succ,
      ← Fin.sum_univ_eq_sum_range, add_mul, sum_mul]
    simp [extended, pow_succ]
  rw [written, value_eq]
  generalize (∑ i, if w.2 i then (2 : ℝ) ^ i.val else 0) = D at unsigned
  cases sign : w.1
  -- A nonnegative number keeps its digits.
  · simp only [sign, Bool.false_and, Bool.xor_false, unsigned, Bool.false_eq_true, ite_false, pow_succ, add_zero,
      sub_zero]
    field_simp
  -- A negative one has a 1 among its digits, namely the copy of its sign.
  · have some : (List.range (2 * (S + 1))).any (extended w) :=
      List.any_eq_true.2 ⟨2 * S + 1, List.mem_range.2 (by omega), by simp [extended, sign]⟩
    simp only [sign, Bool.true_and, number_negated, unsigned, some, ite_true]
    simp only [two_mul, pow_add, pow_one]
    field_simp
    ring

/-- It takes `O(S)` gates for each digit. -/
theorem hasCirc_toMagnitude : HasCirc (toMagnitude (S := S)) (2 * (S + 1) * (2 * S + 4)) := by
  have sign : HasCirc (fun w : Numeral S => w.1) 0 := IsProj.id.fst.hasCirc
  have digit : ∀ j, HasCirc (fun w : Numeral S => extended w j) 0
    | 0 => (IsProj.const false).hasCirc
    | i + 1 => by
      by_cases inside : i < 2 * S
      · exact ((IsProj.apply (⟨i, inside⟩ : Fin (2 * S))).comp (IsProj.id (α := Numeral S)).snd).hasCirc.congr
          fun _ => dite_eq_left inside
      · exact sign.congr fun _ => dite_eq_right inside
  have each (j : Fin (2 * (S + 1))) : HasCirc (fun w : Numeral S => (toMagnitude w).2 j) (2 * S + 4) :=
    ((digit j).boolOp xor (sign.boolOp and (.any (List.range j) fun i _ => digit i))).mono (by simp; omega)
  exact (sign.prodMk (.pi_const each)).mono (by simp)

end PlantedClique.Companion
