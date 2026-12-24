import Shared.LinearAlgebra.Numerical
import TensorIsomorphism.Tensors

/-!
# The size of the protocol for binary tensors of side 256

The bits of a round depend only on the place of its format in the pass, so the sum over the 17 million rounds comes down
to sums of a few hundred terms.
-/

noncomputable section
namespace TensorIsomorphism
open Complexity Cryptography Finset Schedule

namespace Figures
variable {F : GF} {n : ℕ} {f : Format}

/-- The bits of a round that starts from the format `f`: the request, the public coins and the answers. -/
def roundBits (n : ℕ) (f : Format) : ℕ := f.n₁ * (f.n₂ * n) +
  if n < f.n₁ then 3 * ((f.n₁ - 1) * (f.n₂ * n))
  else if f.n₂ < 2 * n then n * (f.n₂ * n) + (n + n) * (n + n) + 3 * ((n + n - 1) * ((f.n₂ + 1) * n))
  else n * (n * (n - 1)) + (n + n) * (n + n) + n * 3 * ((n + n - 1) * (n * n))

theorem len_round (two : F.q = 2) (mem : f ∈ formats n) : len (Tensor F f) +
    len ((tensorStep F n f).2.Coins × ((tensorStep F n f).2.Child → Tensor F (tensorStep F n f).1)) =
      roundBits n f := by
  have bit : len F = 1 := (len_fin (n := F.q)).trans (by rw [two]; exact Nat.clog_eq_one le_rfl le_rfl)
  have mixer (k) : len (GLn F k) = k * k := (len_matrix (m := Fin k) (n := Fin k) (β := F)).trans (by simp [bit])
  obtain ⟨n₁, n₂, n₃⟩ := f
  obtain ⟨_, _, _, _, rfl⟩ : n ≤ n₁ ∧ n₁ < 2 * n ∧ n ≤ n₂ ∧ n₂ ≤ 2 * n ∧ n₃ = n := mem
  by_cases cuts : n₃ < n₁
  · rw [tensorStep, roundBits, ite_eq_left cuts, ite_eq_left cuts]
    dsimp +instances only [cut, Tensor]
    simp [bit, two]
  obtain rfl : n₁ = n₃ := by omega
  by_cases rows : n₂ < 2 * n₁
  · rw [tensorStep, roundBits, ite_eq_right cuts, ite_eq_right cuts, ite_eq_left rows, ite_eq_left rows]
    dsimp +instances only [Move.andThen, row, grow, cut, Tensor]
    simp [bit, two, mixer]
  · rw [tensorStep, roundBits, ite_eq_right cuts, ite_eq_right cuts, ite_eq_right rows, ite_eq_right rows]
    dsimp +instances only [Move.andThen, drop, col, grow, cut, Tensor]
    simp [bit, two, mixer, show n₂ - n₁ = n₁ by omega, show n₁ - 1 + 1 = n₁ by omega]

theorem sum_blocks (g : ℕ → ℕ) (size count : ℕ) :
    ∑ i ∈ range (size * count), g i = ∑ r ∈ range count, ∑ c ∈ range size, g (size * r + c) := by
  induction count with
  | zero => rfl
  | succ count ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

/-- The slices that are sent in `n - 1` successive Cuts. -/
def cutSlices (n : ℕ) : ℕ := ∑ c ∈ range (n - 1), (2 * n - 1 - c + 3 * (2 * n - 1 - c - 1))

theorem sum_cuts (r : ℕ) : ∑ c ∈ range (n - 1), roundBits n (formatAt n (n * r + c)) = cutSlices n * ((n + r) * n) := by
  rw [cutSlices, sum_mul]
  refine sum_congr rfl fun c mem => ?_
  have lt : c + 1 < n := Nat.add_lt_of_lt_sub (mem_range.1 mem)
  rw [formatAt, Nat.mul_add_mod, Nat.mul_add_div (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.div_eq_of_lt (by omega), roundBits,
    ite_eq_left (show n < 2 * n - 1 - c by omega), Nat.add_mul (2 * n - 1 - c), Nat.mul_assoc 3, Nat.add_zero]

/-- The bits of one turn of the cycle of formats. -/
def passBits (n : ℕ) : ℕ :=
  ∑ r ∈ range (n + 1), (cutSlices n * ((n + r) * n) + roundBits n (formatAt n (n * r + (n - 1))))

theorem sum_pass (pos : 1 ≤ n) : ∑ p ∈ range (n ^ 2 + n), roundBits n (formatAt n p) = passBits n := by
  rw [sq, ← Nat.mul_add_one, sum_blocks]
  exact sum_congr rfl fun r _ => by rw [← sum_cuts, ← sum_range_succ, Nat.sub_add_cancel pos]

/-- The ladder consists of `n` turns of the cycle, without the first `n - 1` places. -/
theorem bits_of_run (two : F.q = 2) (pos : 1 ≤ n) :
    ∑ j : (tensorLadder F n).Round, (len ((tensorLadder F n).X j) + len ((tensorLadder F n).Reply j)) =
      n * passBits n - cutSlices n * (n * n) := by
  let bits (p : ℕ) := roundBits n (formatAt n (p % (n ^ 2 + n)))
  have each (j : ℕ) : len ((tensorLadder F n).X j) + len ((tensorLadder F n).Reply j) = bits (n - 1 + j) :=
    (len_round two (format_mem F pos j)).trans (by rw [format_eq F pos, show j + n - 1 = n - 1 + j by omega])
  have turn (r size : ℕ) (le : size ≤ n ^ 2 + n) :
      ∑ p ∈ range size, bits ((n ^ 2 + n) * r + p) = ∑ p ∈ range size, roundBits n (formatAt n p) :=
    sum_congr rfl fun p mem => by simp only [bits, Nat.mul_add_mod, Nat.mod_eq_of_lt ((mem_range.1 mem).trans_le le)]
  have length : (n ^ 2 + n) * n = n - 1 + (tensorLadder F n).L := by
    have := tensorLadder_length (F := F) pos
    have : (n ^ 2 + n) * n = n ^ 3 + n ^ 2 := by ring
    omega
  have all := sum_blocks bits (n ^ 2 + n) n
  have first := turn 0 (n - 1) (by omega)
  have cuts := sum_cuts (n := n) 0
  simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero] at first cuts
  rw [sum_congr rfl fun r _ => (turn r _ le_rfl).trans (sum_pass pos), sum_const, card_range, smul_eq_mul, length,
    sum_range_add, first, cuts, sum_range] at all
  simp only [each]
  exact Nat.eq_sub_of_add_eq' all

theorem bits_256 : 256 * passBits 256 - cutSlices 256 * (256 * 256) = 2548060466774016 := by
  rw [passBits, show cutSlices 256 = 390915 by decide +kernel]
  decide +kernel

theorem total_bits (two : F.q = 2) (pos : 1 ≤ n) (lam : ℕ) (bob alice) :
    Ladder.total Ladder.Message.bits (((tensorLadder F n).walk lam).transcript bob alice) =
      8 * lam * (4 * (tensorLadder F n).L - 3) ^ 2 * (n * passBits n - cutSlices n * (n * n) + 1) := by
  rw [Ladder.total_bits, bits_of_run two pos]
  rfl

end Figures

theorem figures : Figures := by
  intro F two
  obtain ⟨c, valid⟩ := tensorLadder_cubic.valid
  have length : (tensorLadder F 256).L = 16842497 := by
    have := tensorLadder_length (F := F) (n := 256) (by omega); omega
  have small : Real.exp (-(28 : ℕ)) ≤ 1 / 2 ^ 40 := by push_cast; numerical
  have messages (𝓛 : Ladder) : (𝓛.walk 28).messages = 2 * 𝓛.L + 1 := rfl
  refine ⟨((valid F 256 (by omega)).error_le 28).trans small, (messages _).trans (by omega), fun bob alice => ?_, ?_⟩
  · rw [Figures.total_bits two (by omega), Figures.bits_256, length, abs_le]
    constructor <;> norm_num
  · rw [Ladder.Λ, tensorLadder_children (by omega), length, two, abs_le]
    constructor <;> norm_num

end TensorIsomorphism
