import Majority.Statements.Formulas
import Majority.Background.Xor
import Shared.LinearAlgebra.Logb

/-!
# The second bit of the count is nearly as easy as parity

Remark 14.1. Add up the bits in a balanced binary tree. The second bit of the total is the XOR of all the carries, and a
carry is the AND of two parities. The carries of one level have together a formula of size O(n²), and there are log n
levels.
-/

namespace Majority
open Finset Real

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The second bit of a sum is the XOR of the carry and the two second bits. -/
private theorem secondBit_add (s t : ℕ) :
    ((decide (s % 2 = 1) && decide (t % 2 = 1)) ^^ (decide (s / 2 % 2 = 1) ^^ decide (t / 2 % 2 = 1))) =
      decide ((s + t) / 2 % 2 = 1) := by
  by_cases a : s % 2 = 1 <;> by_cases b : t % 2 = 1 <;> by_cases c : s / 2 % 2 = 1 <;> by_cases d : t / 2 % 2 = 1 <;>
    simp [a, b, c, d] <;> omega

/-- The second bit of a count of 2^d bits is the XOR of `d` functions of size 4^d, one for each level. -/
theorem exists_carries (d : ℕ) {S : Finset ι} (hS : #S ≤ 2 ^ d) : ∃ carry : ℕ → BoolFn ι, (∀ j, (L (carry j) : ℝ) ≤ 4 ^ d) ∧
    ∀ x, parity (range d) (carry · x) = decide (#{i ∈ S | x i} / 2 % 2 = 1) := by
  induction d generalizing S with
  | zero =>
    refine ⟨fun _ _ => false, fun _ => (isMeasure_L.const false).trans_le (by positivity), fun x => ?_⟩
    have := card_filter_le S (x · = true)
    simp at hS ⊢; omega
  | succ d ih =>
    obtain ⟨A, hA, cardA⟩ := exists_subset_card_eq (Nat.div_le_self #S 2)
    have cardB := card_sdiff_add_card_eq_card hA
    have smallA : #A ≤ 2 ^ d := by omega
    have smallB : #(S \ A) ≤ 2 ^ d := by omega
    obtain ⟨a, sizeA, bitA⟩ := ih smallA
    obtain ⟨b, sizeB, bitB⟩ := ih smallB
    have low {T : Finset ι} (h : #T ≤ 2 ^ d) : (L (parity T) : ℝ) ≤ 4 ^ d * 1 :=
      isMeasure_L.parity_le_pow (g := fun i x => x i) zero_le_one h fun i _ => Nat.cast_le_one.2 (L_variable i)
    refine ⟨fun j => if j = d then fun x => parity A x && parity (S \ A) x else fun x => a j x ^^ b j x,
      fun j => ?_, fun x => ?_⟩
    · rw [pow_succ]
      by_cases h : j = d <;> simp only [h, ite_true, ite_false]
      · linarith [isMeasure_L.and_le (parity A) (parity (S \ A)), low smallA, low smallB, pow_pos (four_pos (α := ℝ)) d]
      · linarith [isMeasure_L.xor_le (a j) (b j), sizeA j, sizeB j]
    · have lower : parity (range d)
          (fun j => (if j = d then fun x => parity A x && parity (S \ A) x else fun x => a j x ^^ b j x) x) =
          (parity (range d) (a · x) ^^ parity (range d) (b · x)) :=
        (sum_congr rfl fun j hj => congrFun (ite_eq_right (mem_range.1 hj).ne) x).trans sum_add_distrib
      have total : #{i ∈ S | x i} = #{i ∈ A | x i} + #{i ∈ S \ A | x i} := by
        rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_sdiff), ← filter_union, union_sdiff_of_subset hA]
      rw [range_add_one, parity_insert (by simp), lower, bitA, bitB, total]
      simp only [ite_true, parity_eq_decide]
      exact secondBit_add _ _

/-- **Remark 14.1.** -/
theorem second_bit_is_easy : SecondBitIsEasy := by
  refine ⟨fun n k x y hx hy => by simp only [secondBit, ne_eq, decide_eq_decide]; omega, 64, fun n => ?_⟩
  obtain ⟨d, fits, tight, short⟩ : ∃ d : ℕ, n ≤ 2 ^ d ∧ (d = 0 ∨ 2 ^ d ≤ 2 * n) ∧ d ≤ 2 * Nat.log 2 n := by
    rcases le_or_gt n 1 with small | large
    · exact ⟨0, small, .inl rfl, Nat.zero_le _⟩
    · have := Nat.log_pos one_lt_two large
      have := Nat.pow_log_le_self 2 (x := n) (by omega)
      exact ⟨Nat.log 2 n + 1, (Nat.lt_pow_succ_log_self one_lt_two n).le, .inr (by omega), by omega⟩
  obtain ⟨carry, size, bit⟩ := exists_carries (S := (univ : Finset (Fin n))) d (by simpa using fits)
  have bound := isMeasure_L.parity_le (S := range d) (by positivity) fun j _ => size j
  simp only [← ones_eq_card] at bit
  rw [funext bit, card_range] at bound
  refine le_trans bound ?_
  obtain rfl | tight := tight
  · exact le_of_eq_of_le (b := 0) (by simp) (by positivity)
  calc (4 * d ^ 2 * 4 ^ d : ℝ) = 4 * d ^ 2 * (2 ^ d) ^ 2 := by rw [← pow_mul, pow_mul']; norm_num
    _ ≤ 4 * (2 * Nat.log 2 n) ^ 2 * (2 * n) ^ 2 := by gcongr <;> norm_cast
    _ ≤ 4 * (2 * logb 2 n) ^ 2 * (2 * n) ^ 2 := by gcongr; exact natLog_two_le_logb n
    _ = _ := by ring

end Majority
