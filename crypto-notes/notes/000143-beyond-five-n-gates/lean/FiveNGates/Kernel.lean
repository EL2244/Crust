import FiveNGates.Conversation
import FiveNGates.Drawing.OfCircuit
import FiveNGates.Kernel.Contraction

/-!
# The cubic graph of a circuit (Section 6)

Both cuts begin in the same way. We draw the circuit. If many inputs crowd together, we cut at that bottleneck and are
done. Otherwise nearly all inputs can be snipped off, which leaves a cubic graph with about `2 (S - n)` vertices.
-/

namespace FiveNGates

open Finset

variable {n s : ℕ} {f : BitString n → F2} {ε : ℝ}

/-- Either a bottleneck gives a decomposition at once, or all but `30 ε n` inputs can be snipped off. -/
theorem decomposition_or_kernel (h : HasCirc f s) (small : ε ≤ 1 / 100) (large : √n + 2 ≤ ε * n) :
    HasRectangleDecomposition f ε ∨
      ∃ (D : Drawing n) (C : Circuit D) (K : Snipping D), D.size ≤ s ∧ C.Computes f ∧ #K.inputsᶜ ≤ 30 * (ε * n) := by
  have root := Real.sqrt_nonneg n
  have εn : ε * n ≤ 1 / 100 * n := mul_le_mul_of_nonneg_right small n.cast_nonneg
  have up := Nat.le_ceil (2 * (ε * n))
  have down := Nat.ceil_lt_add_one (a := 2 * (ε * n)) (by linarith)
  obtain ⟨D, C, size, computes⟩ := exists_drawing (Nat.cast_pos.1 (by linarith : (0 : ℝ) < n)) h
  obtain ⟨Z, few, hidden⟩ | ⟨K, few⟩ := D.bottleneck_or_snipping ⌈2 * (ε * n)⌉₊
  · have few : (#Z : ℝ) ≤ 6 * ⌈2 * (ε * n)⌉₊ := by exact_mod_cast few
    refine .inl (computes.hasRectangleDecomposition (fun ς => bif ς then Z else {v | v ∉ Z}) (by simp [em]) ?_)
    rintro (_ | _)
    · exact le_trans (by linarith) (D.le_hiddenBits_compl Z)
    · exact le_trans (by linarith) hidden
  · have few : (#K.inputsᶜ : ℝ) ≤ 12 * ⌈2 * (ε * n)⌉₊ := by exact_mod_cast few
    exact .inr ⟨D, C, K, size, computes, by linarith⟩

end FiveNGates
