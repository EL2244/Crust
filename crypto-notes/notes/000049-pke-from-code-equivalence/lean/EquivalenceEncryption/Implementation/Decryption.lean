import EquivalenceEncryption.Implementation.Cosine
import EquivalenceEncryption.Implementation.Parameters

/-! # Decryption takes polynomial time -/

noncomputable section
namespace EquivalenceEncryption
open Complexity

theorem meanCosine_eq_turns {p : OddPrime} {n t : ℕ} (M : Table p n) (U : Fin t → Table p n) :
    meanCosine M U = (1 / t : ℚ) * ∑ i, cosTurns ((weightedSum M (U i)).val / p.val) := by
  simp only [meanCosine, cosTurns, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, mul_div_assoc, one_div_mul_eq_div]

universe u
variable {α : Type u} {e : α → Tree} {p : α → OddPrime} {n B t : α → ℕ} {M : ∀ a, Table (p a) (n a)}
  {U : ∀ a, Fin (t a) → Table (p a) (n a)}

/-- Approximate the mean cosine by a rational number, and compare that number with the threshold. -/
theorem exists_decryptedBit (hp : PTime e p) (hn : PTime e n) (hB : PTime e B) (ht : PTime e t) (hM : PTime e M) (hU : PTime e U) :
    ∃ bit : α → Bool, PTime e bit ∧ ∀ a, MayDecryptTo (B a) (M a) (U a) (bit a) := by
  have secretSum : BTime (ext e fun a => Fin (t a)) fun x => (weightedSum (M x.1) (U x.1 x.2)).val := btime_val (by polytime)
  have mean : PReal e fun a => meanCosine (M a) (U a) := by
    simp only [meanCosine_eq_turns]
    polytime
  obtain ⟨x, hx, close⟩ := mean.exists_approx (ε := fun a => 1 / 2 ^ biasExponent (n a) (B a) / 4) (by polytime)
    fun _ => by positivity
  refine ⟨fun a => decide (1 / 2 ^ biasExponent (n a) (B a) / 2 ≤ x a), by polytime, fun a => ⟨x a, ?_, ?_⟩⟩
  · simpa using close a
  · rw [decide_eq_true_iff, ← Rat.cast_le (K := ℝ)]
    simp

end EquivalenceEncryption
