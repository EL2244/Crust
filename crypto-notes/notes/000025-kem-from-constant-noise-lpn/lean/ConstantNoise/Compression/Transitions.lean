import ConstantNoise.Compression.Risk

/-! # From a node to its children, in whole numbers

Only the absolute value of a scaled bias matters, and it has 65 possible values. For two absolute values at a node, the laws of
the absolute value at the two children consist of multiples of 1 / 8192. This file writes them down. -/

noncomputable section
namespace ConstantNoise.Compression
open Finset
variable {R : Type} [CommSemiring R] {i j : ℕ}

/-- `b` times the mean of `φ` at the rounding of x / b. -/
def spread (x b : ℕ) (φ : ℕ → R) : R := (b - x % b : ℕ) * φ (x / b) + (x % b : ℕ) * φ (x / b + 1)

/-- 8192 times the means of `φ` at the two children, for the absolute values `i` and `j`. The left child has the places 0 to 65
and the right child the places from 66 on. -/
def transition (i j : ℕ) (φ : ℕ → R) : R :=
  128 * spread (i * j) 64 φ + (spread (4096 * (i + j)) (4096 + i * j) (fun c => φ (66 + c)) +
    spread (4096 * i.dist j) (4096 - i * j) fun c => φ (66 + c))

theorem transition_comm (i j : ℕ) (φ : ℕ → R) : transition i j φ = transition j i φ := by
  rw [transition, transition, mul_comm i, add_comm i, Nat.dist_comm]

theorem transition_nonneg {φ : ℕ → ℝ} (nonneg : ∀ c, 0 ≤ φ c) (i j : ℕ) : 0 ≤ transition i j φ := by
  simp only [transition, spread]
  repeat' first | exact nonneg _ | exact Nat.cast_nonneg _ | apply add_nonneg | apply mul_nonneg

theorem ex_natAbs_rounded {x : ℤ} {b : ℕ} (range : |x| ≤ 64 * b) (φ : ℕ → ℝ) :
    b * ((rounded x b).ex fun t => φ t.natAbs) = spread x.natAbs b φ := by
  rw [abs_le] at range
  rcases b.eq_zero_or_pos with rfl | pos
  · simp [spread, show x = 0 by omega]
  rw [rounded, Law.ex_map, ex_digitBelow, spread, ← sum_round _ pos]
  refine sum_congr rfl fun d mem => congrArg φ ?_
  rw [roundWith, Int.natAbs_mul, Int.natAbs_sign, Int.natAbs_natCast]
  split
  exacts [by simp [*, Nat.div_eq_of_lt (mem_range.1 mem)], Nat.one_mul _]

/-- For one value of the left child's bit the two signs agree, and for the other they differ. -/
theorem both_signs (t t' : ℤ) (f : ℕ → ℕ → ℝ) :
    f (4096 * (t.natAbs + t'.natAbs)) (4096 + t.natAbs * t'.natAbs) +
      f (4096 * t.natAbs.dist t'.natAbs) (4096 - t.natAbs * t'.natAbs) =
    f (4096 * (signed 0 t + t')).natAbs (digitBound 0 t t') + f (4096 * (signed 1 t + t')).natAbs (digitBound 1 t t') := by
  simp only [Nat.dist, digitBound, signed, ite_true, one_ne_zero, ite_false]
  obtain ⟨i, rfl | rfl⟩ := t.eq_nat_or_neg <;> obtain ⟨j, rfl | rfl⟩ := t'.eq_nat_or_neg <;>
    simp only [Int.natAbs_neg, Int.natAbs_natCast, neg_mul, mul_neg, neg_neg, ← Nat.cast_mul] <;>
    first | (congr 2 <;> omega) | (rw [add_comm (f _ _)]; congr 2 <;> omega)

theorem ex_children {t t' : ℤ} (h : |t| ≤ 64) (h' : |t'| ≤ 64) (φ : ℕ → ℝ) :
    transition t.natAbs t'.natAbs φ = 8192 * ((leftBias t t').ex (φ ·.natAbs) +
      (leftBias t t').ex fun x => (biasedBit x).ex fun u => (rightBias u t t').ex fun y => φ (66 + y.natAbs)) := by
  have small : |t * t'| ≤ 64 * 64 := (abs_mul t t').trans_le (mul_le_mul h h' (abs_nonneg _) (by norm_num))
  have left := ex_natAbs_rounded (b := 64) small φ
  have right (u) := ex_natAbs_rounded (digitBound_spec h h' u).2.2 fun c => φ (66 + c)
  rw [Law.ex_congr_support (leftBias t t') fun x mem => ex_biasedBit (abs_leftBias_le h h' mem) _, Law.ex_comm, ex_unif_F2,
    transition, both_signs t t' fun x b => spread x b fun c => φ (66 + c), ← right, ← right, ← Int.natAbs_mul, ← left]
  simp only [Law.ex_mul_const, ex_leftBias h h']
  simp only [leftBias, rightBias]
  push_cast
  ring

/-- **The recursion,** for absolute values. -/
theorem ex_transition {ν : Law ℤ} (range : InRange ν) (φ : ℕ → ℝ) :
    (ν.ex fun t => ν.ex fun t' => transition t.natAbs t'.natAbs φ) =
      8192 * ((leftLaw ν).ex (φ ·.natAbs) + (rightLaw ν).ex fun t => φ (66 + t.natAbs)) := by
  rw [ν.ex_congr_support fun t ht => ν.ex_congr_support fun t' ht' => ex_children (range t ht) (range t' ht') φ]
  simp only [Law.ex_const_mul, Law.ex_add, leftLaw, rightLaw, Law.ex_bind]

/-- The weight that a transition puts on the place `c`. -/
def weight (i j c : ℕ) : ℕ := transition i j fun c' => if c' = c then 1 else 0

theorem transition_ranges : ∀ i < 65, ∀ j < 65, i * j / 64 < 65 ∧ 4096 * (i + j) / (4096 + i * j) < 65 ∧
    4096 * i.dist j / (4096 - i * j) < 65 ∧ transition i j (fun _ => (1 : ℕ)) = 2 ^ 14 := by decide +kernel

theorem transition_eq (hi : i ∈ range 65) (hj : j ∈ range 65) (φ : ℕ → R) :
    transition i j φ = ∑ c ∈ range 132, weight i j c * φ c := by
  obtain ⟨a, b, c, -⟩ := transition_ranges i (mem_range.1 hi) j (mem_range.1 hj)
  simp (disch := omega) only [weight, transition, spread, Nat.cast_id, Nat.cast_add, Nat.cast_mul, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, Nat.cast_ofNat, add_mul, mul_assoc, ite_mul, one_mul, zero_mul, sum_add_distrib, ← mul_sum, sum_ite_eq,
    mem_range, ite_eq_left]

theorem sum_weight (hi : i ∈ range 65) (hj : j ∈ range 65) : ∑ c ∈ range 132, weight i j c = 2 ^ 14 := by
  simpa only [transition_eq hi hj, mul_one, Nat.cast_id] using (transition_ranges i (mem_range.1 hi) j (mem_range.1 hj)).2.2.2

end ConstantNoise.Compression
