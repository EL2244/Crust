import ThreeXors.ThreeObjects.HintProblem.GeneralizedHintProblem
import ThreeXors.ThreeObjects.InvertingToDistinguishing.KeysAndSamples

/-! # The hidden bits

In Section 3 the hidden bits are the differences of neighboring key bits. Together with one bit of the key they
determine all of it. The positions of the key are numbered by e. -/

noncomputable section
namespace SampleTests
open Pke KeySearch Finset
variable {u : ℕ}

/-- The hidden bits of the key x. Bit i is the sum of the key bits with the numbers i and i + 1, cyclically. -/
def keyDifferences (e : Fin (2 ^ u) ≃ V u) (x : Key u) (i : Fin (2 ^ u)) : F2 :=
  x (e i) + x (e ⟨(i.1 + 1) % 2 ^ u, Nat.mod_lt _ (Nat.two_pow_pos u)⟩)

/-- The key that is recovered from a first bit x₀ and hidden bits c, by adding them up. -/
def keyFromDifferences (e : Fin (2 ^ u) ≃ V u) (x₀ : F2) (c : Fin (2 ^ u) → F2) : Key u :=
  fun a => x₀ + ∑ j ∈ range (e.symm a).1, if h : j < 2 ^ u then c ⟨j, h⟩ else 0

/-- The sum telescopes, so this does recover the key. -/
theorem differences_determine_key {e : Fin (2 ^ u) ≃ V u} (first : e ⟨0, Nat.two_pow_pos u⟩ = 0) (x : Key u) :
    keyFromDifferences e (x 0) (keyDifferences e x) = x := by
  funext a
  obtain ⟨⟨i, hi⟩, rfl⟩ := e.surjective a
  simp only [keyFromDifferences, e.symm_apply_apply]
  induction i with
  | zero => rw [sum_range_zero, add_zero, first]
  | succ i ih =>
    rw [sum_range_succ, ← add_assoc, ih (by omega), dite_eq_left (by omega)]
    simp only [keyDifferences, CharTwo.add_cancel_left, Nat.mod_eq_of_lt hi]

end SampleTests
