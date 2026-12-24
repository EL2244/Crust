import MerklePuzzles.Graphs.Cuts.Encoding
import MerklePuzzles.Graphs.Cuts.Numerals

/-!
# Writing the largest weight

The search gives the maximum plus the offset, which is how the answer is to be written, so it only remains to carry.
An algorithm has to print a well-formed answer even when it errs, so a result that is out of range is replaced.
-/

noncomputable section
namespace MerklePuzzles.Cuts

/-- The integer `v - B`, if its absolute value is at most `B`. -/
def recenter (B v : ℕ) : Bounded B := ⟨(if v ≤ 2 * B then v else 0 : ℕ) - B, by rw [abs_le]; split_ifs <;> omega⟩

theorem wires_recenter (B v : ℕ) (i : Fin (Written.length (Bounded B))) :
    wires (recenter B v) i = if v ≤ 2 * B then v.testBit i else false := by
  refine (wires_bounded _ i).trans ?_
  simp only [recenter, sub_add_cancel, Int.toNat_natCast]
  split_ifs <;> simp

/-- The number `2 ^ h - 1`. -/
def ones (h : ℕ) : Numeral h 1 := fun _ => ⟨1, one_lt_two⟩

theorem value_ones (h : ℕ) : value (ones h) + 1 = 2 ^ h := by
  simpa [value, ones, Finset.sum_range] using geom_sum_mul_add (1 : ℕ) h

variable [Scale] [Model] (m e : ℕ → ℕ) [Param m] [Small m] [Param e] [Small e]

/-- The answer has `n ^ o(1)` bits. -/
theorem brief_bounded : Brief fun N => Bounded (m N * 2 ^ e N) := by
  have length (N) : Written.length (Bounded (m N * 2 ^ e N)) = m N / m N * ((m N).size + (e N + 1)) := by
    show (2 * (m N * 2 ^ e N)).size = _
    rcases (m N).eq_zero_or_pos with zero | pos
    · simp [zero]
    · rw [Nat.div_self pos, one_mul, ← Nat.size_shiftLeft pos.ne', Nat.shiftLeft_eq]
      exact congrArg _ (by ring)
  simp only [Brief, length]
  exact .infer

/-- To compare a long number with a bound, add the complement of the bound and look at the overflow. -/
theorem local_inRange (K : ℕ → ℕ) [Small K] :
    Local fun N (d : Numeral (e N + 2) (K N)) => value d ≤ 2 * (m N * 2 ^ e N) := by
  have sum : Local fun N (d : Numeral (e N + 2) (K N)) =>
    addDigits (addDigits d (offset (e N) (2 * m N))) (ones _) := by locality
  have overflow := (local_overflow (h := fun N => e N + 2) (K := fun N => K N + 2 * m N + 1)).comp sum
  refine (overflow.le (.param m)).of_iff fun N d => ?_
  have := value_ones (e N + 2)
  rw [Nat.div_le_iff_le_mul_add_pred (Nat.two_pow_pos _), value_addDigits, value_addDigits, value_offset,
    show 2 ^ (e N + 2) * m N = 4 * (m N * 2 ^ e N) by ring, mul_assoc]
  omega

/-- The bits of the answer are local. -/
theorem local_recenter (K : ℕ → ℕ) [Small K] :
    Local fun N (d : Numeral (e N + 2) (K N)) => wires (recenter (m N * 2 ^ e N) (value d)) := by
  have := local_inRange m e K
  have := (brief_bounded m e).param
  have : Small fun N => Written.length (Bounded (m N * 2 ^ e N)) := ⟨(brief_bounded m e).grows⟩
  have := local_testBit (h := fun N => e N + 2) (K := K) (b := fun N => Written.length (Bounded (m N * 2 ^ e N)))
  refine .table ?_
  simp only [wires_recenter]
  locality

end MerklePuzzles.Cuts
