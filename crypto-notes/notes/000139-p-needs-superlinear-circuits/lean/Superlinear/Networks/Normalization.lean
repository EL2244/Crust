import Superlinear.Networks.Basic

/-! # Expanding the tensors in binary (Lemma 10.9)

Rewriting crossings gives the tensors huge values, which would magnify any later error. So every node guesses the
position of a binary digit, and keeps only that digit of its value. This leaves values 0, 1 and -1, and one power of two
in front of the whole network.

The other half of Lemma 10.9, that a term with a large power of two is an integer and does not count modulo 1, is
`Easy.mul_two_pow` in `Sums/Counters.lean`. -/

noncomputable section
namespace Superlinear
open Complexity Finset Translations

/-- Digit `j` of the integer `t`, with the sign of `t`. -/
def signedDigit (j : ℕ) (t : ℝ) : ℝ := SignType.sign t * ((binDigit ⌊|t|⌋₊ j).val : ℝ)

theorem hasHeight_signedDigit (j : ℕ) (t : ℝ) : HasHeight 0 (signedDigit j t) := by
  rw [HasHeight.zero_iff, signedDigit, F2.cast_val]
  cases SignType.sign t <;> split_ifs <;> simp

/-- An integer is the sum of its digits, if `b` bits are enough to write down their positions. -/
theorem sum_signedDigit {h b : ℕ} {t : ℝ} (height : HasHeight h t) (short : h < 2 ^ b) :
    ∑ j : Word b, 2 ^ num j * signedDigit (num j) t = t := by
  obtain ⟨⟨z, rfl⟩, bound⟩ := height
  obtain ⟨n, absolute⟩ : ∃ n : ℕ, |(z : ℝ)| = n := ⟨z.natAbs, by simp⟩
  -- The digits add up to the absolute value.
  have small : n ≤ 2 ^ h := by exact_mod_cast absolute ▸ bound
  have digits := congrArg (Nat.cast : ℕ → ℝ) (num_bin (small.trans_lt (Nat.pow_lt_pow_right one_lt_two short)))
  simp only [num, bin, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at digits
  rw [sum_num fun j => 2 ^ j * signedDigit j z, ← Fin.sum_univ_eq_sum_range]
  simp only [signedDigit, absolute, Nat.floor_natCast, mul_comm ((2 : ℝ) ^ _), mul_assoc]
  rw [← mul_sum, digits, ← absolute, sign_mul_abs]

namespace Network
variable {G Δ : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Bits Δ] (N : Network G Δ)

/-- Each node gets `b` auxiliary bits of its own. It reads them as a position, and keeps only that digit of its
value. -/
abbrev digits (b : ℕ) : Network G (Δ × (G → N.Node → Word b)) where
  Node := N.Node
  Wire := N.Wire
  node := N.node
  offset := N.offset
  load e x := N.load e x.1
  tensor u x z := signedDigit (num (x.2 0 u)) (N.tensor u x.1 z)
  tensor_local u x z z' same := congrArg _ (N.tensor_local u x.1 z z' same)

theorem digits_reads {r b : ℕ} (reads : ∀ u, Reads r (N.tensor u)) (u : N.Node) :
    Reads (r + b) ((N.digits b).tensor u) := by
  have position := (Reads.all fun j : Word b => j).comp (φ := fun x : Δ × (G → N.Node → Word b) => x.2 0 u) (by gates)
  have both := ((reads u).comp (Circ.fst Circ.id)).pair position
  exact (both.map fun x z => signedDigit (num x.2) (x.1 z)).mono (by simp)

/-- **Lemma 10.9.** A network is a sum, over all choices `ζ` of positions, of a power of two times a network with values
0, 1 and -1. -/
theorem contraction_digits (A : Translations G Δ) {h b : ℕ} (height : ∀ u δ z, HasHeight h (N.tensor u δ z))
    (short : h < 2 ^ b) (δ : Δ) :
    N.contraction A δ =
      ∑ ζ : G → N.Node → Word b, 2 ^ (∑ a, ∑ u, num (ζ a u)) * (N.digits b).contraction (A.withArray _) (δ, ζ) := by
  have expand (t : G → N.Node → ℝ) (height : ∀ a u, HasHeight h (t a u)) : ∏ a, ∏ u, t a u =
      ∑ ζ : G → N.Node → Word b, 2 ^ (∑ a, ∑ u, num (ζ a u)) * ∏ a, ∏ u, signedDigit (num (ζ a u)) (t a u) := by
    conv_lhs => enter [2, a, 2, u]; rw [← sum_signedDigit (height a u) short]
    simp only [Fintype.prod_sum, prod_mul_distrib, prod_pow_eq_pow_sum]
  rw [contraction, sum_congr rfl fun z _ => expand _ fun _ _ => height _ _ _, sum_comm]
  refine sum_congr rfl fun ζ _ => ?_
  rw [← mul_sum]
  simp only [contraction, assignments, prod_act, arrays_act, zero_add]

/-- Integer tensors have an integer contraction. -/
theorem contraction_integer (A : Translations G Δ) {h : ℕ} (height : ∀ u δ z, HasHeight h (N.tensor u δ z)) (δ : Δ) :
    ∃ z : ℤ, N.contraction A δ = z :=
  (HasHeight.sum (fun _ _ => .prod fun _ _ => .prod fun _ _ => height _ _ _) Nat.lt_two_pow_self.le).1

end Network
end Superlinear
