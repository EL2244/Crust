import QuantumLubyRackoff.FourRounds.NewEntry
import QuantumLubyRackoff.FourRounds.OldEntry
import QuantumLubyRackoff.FourRounds.Constants

/-! # One query (Lemma 12.5)

A vector is the orthogonal sum ψ₀ + ψ₁ + ψ₂ of its parts with no entry, a partial entry and a complete entry at x. We add up
their errors by the Cauchy–Schwarz inequality. -/

noncomputable section
namespace QuantumLubyRackoff.Four
open Matrix Finset Function Shared.Quantum
variable {G : Type} [Fintype G] [DecidableEq G] {ℓ r : G} {t : ℕ} {ψ : Ket (Table G)}

/-- The number of halves of the answer that a cell holds. -/
def halves : Cell G → ℕ
  | none => 0
  | some (_, none) => 1
  | some (_, some _) => 2

/-- The part ψ_k of (12.1). -/
def part (x : G × G) (k : ℕ) (ψ : Ket (Table G)) : Ket (Table G) := onCell x (proj (halves · = k)) *ᵥ ψ

theorem part_apply (x : G × G) (k : ℕ) (ψ : Ket (Table G)) (I : Table G) :
    part x k ψ I = if halves (I x) = k then ψ I else 0 := by
  rw [part, onCell_mulVec, proj_mulVec, update_eq_self]

theorem sum_parts (x : G × G) (ψ : Ket (Table G)) : ψ = part x 0 ψ + part x 1 ψ + part x 2 ψ := funext fun I => by
  simp only [Pi.add_apply, part_apply]
  rcases I x with _ | ⟨_, _ | _⟩ <;> simp [halves]

theorem normSq_parts (x : G × G) (ψ : Ket (Table G)) :
    normSq ψ = ‖part x 0 ψ‖₂ ^ 2 + ‖part x 1 ψ‖₂ ^ 2 + ‖part x 2 ψ‖₂ ^ 2 := by
  simp only [norm₂_sq, normSq, ← sum_add_distrib, part_apply]
  exact sum_congr rfl fun I _ => by rcases I x with _ | ⟨_, _ | _⟩ <;> simp [halves]

variable [AddCommGroup G] [Module (ZMod 2) G]

/-- The last steps of the two decompressions agree exactly, so they do not affect the error. -/
theorem Valid.error_eq_mismatch (valid : Valid (ℓ, r) ψ) (f : G → G) :
    ‖decompressInner false (ℓ + f r) r *ᵥ toTriples f *ᵥ ψ - toTriples f *ᵥ onCell (ℓ, r) decompressCell *ᵥ ψ‖₂ =
      ‖mismatch f ℓ r ψ‖₂ := by
  have has : HasEntry (ℓ, r) (onCell (ℓ, r) decompressLeft *ᵥ ψ) := fun I blank => by
    rw [onCell_mulVec, blank, decompressLeft_none, valid I, mul_zero]
  rw [decompressInner_mulVec, decompressCell, ← onCell_mul, ← mulVec_mulVec, ← has.cell₄_toTriples, ← mulVec_sub,
    (Address.isUnitary_compress _).norm₂_mulVec, mismatch]

/-- **Lemma 12.5.** Ψ nearly turns the ideal decompression F_x into the real one, G_x, on average over f₁. -/
theorem one_query (valid : Valid (ℓ, r) ψ) (small : SizeLE t ψ) (free : ShiftFree r ψ) :
    (rms random fun f =>
      decompressInner false (ℓ + f r) r *ᵥ toTriples f *ᵥ ψ - toTriples f *ᵥ onCell (ℓ, r) decompressCell *ᵥ ψ) ≤
      queryError (Fintype.card G) t * ‖ψ‖₂ := by
  have small' (k : ℕ) : SizeLE t (part (ℓ, r) k ψ) := fun I ne => small I (ite_ne_right_iff.1 (part_apply _ k ψ I ▸ ne)).2
  have zero := no_entry (ℓ := ℓ) (by rintro I ⟨c, _ | d⟩ h <;> simp [part_apply, h, halves]) (small' 0) (free.onCell ℓ _)
  have one := partial_entry (ℓ := ℓ) (by simp +contextual [HasPartialEntry, HasEntry, part_apply, halves])
    (by simpa [Valid, part_apply, halves] using valid) (small' 1) (free.onCell ℓ _)
  have two := complete_entry (ℓ := ℓ) (by simp +contextual [HasCompleteEntry, HasEntry, part_apply, halves]) (small' 2)
    (free.onCell ℓ _)
  rw [rms_congr valid.error_eq_mismatch]
  conv_lhs => rw [sum_parts (ℓ, r) ψ]
  simp only [mismatch_add]
  refine ((rms_add_le _ _).trans (add_le_add ((rms_add_le _ _).trans (add_le_add zero one)) two)).trans ?_
  have cauchy (a b x y z : ℝ) : (a * x + b * y + b * z) ^ 2 ≤ (a ^ 2 + 2 * b ^ 2) * (x ^ 2 + y ^ 2 + z ^ 2) := by
    linear_combination sq_nonneg (a * y - b * x) + sq_nonneg (a * z - b * x) + sq_nonneg (b * y - b * z)
  rw [queryError, norm₂_eq_sqrt ψ, ← Real.sqrt_mul' _ (normSq_nonneg ψ), normSq_parts (ℓ, r) ψ]
  refine Real.le_sqrt_of_sq_le ((cauchy _ _ _ _ _).trans_eq ?_)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  ring

end QuantumLubyRackoff.Four
