import SatTimeSpace.HidingTheInput.Constructions
/-!
# Complementation for many strings at once

The paper rewrites a predicate as ∃ Y P*(X, Y) and postpones complementation until many short lists
have been joined. Here one property says what that achieves.
-/
namespace SatTimeSpace

/-- String number j, of 2^x bits, in a concatenation. -/
def subarray (x j : ℕ) (Z : BitArray) : BitArray :=
  ⟨x, fun i => decide (i < 2 ^ x) && Z.bit (j * 2 ^ x + i), fun i hi => by simp [hi.not_gt]⟩

/-- Let `∀ i < I, Q X i` be in the class U(x, η x). Join 2^u strings X of 2^x bits into one of at
least 2^(κ x) bits. Then the statement that the predicate holds for all of them is accepted in
nondeterministic time 2^(c (x + u)). -/
def JoinedComplement {c : ℚ} (W : Algorithm c) (η κ : ℚ) : Prop :=
  ∀ (α : Type) [Enc α] [Data α] (g : α → Tree) (x u I : α → ℕ) (Q : α → BitArray → ℕ → Prop),
    PolyTime g → Small x → Small u → PolyTime I → (∀ p, I p ≤ 2 ^ x p) →
    ((fun p => κ * (x p : ℚ)) ≼ fun p => ((x p + u p : ℕ) : ℚ)) →
    SingleValued W g Q (fun p => η * (x p : ℚ)) →
    NTime (fun z : α × BitArray => W.Correct (g z.1))
      (fun z => z.2.logLength = x z.1 + u z.1 ∧
        ∀ j < 2 ^ u z.1, ∀ i < I z.1, Q z.1 (subarray (x z.1) j z.2) i)
      (fun z => c * ((x z.1 + u z.1 : ℕ) : ℚ))

end SatTimeSpace
