import Mathlib
import Shared.Algebra.Groups.PresentationDefs
import Shared.Complexity.Definitions.PolyTime

/-!
# Definitions

The braid group `BraidGroup n` is the group with Artin's presentation, and `PolyTime` refers to deterministic Turing
machines. Both come from the shared library. The number of strands and all indices are written in unary, so the length
of an input is polynomially related to the number of strands, the number of words and their lengths.
-/

noncomputable section

namespace BraidConjugacy

open Complexity

variable {n : ℕ} {α : Type}

/-! ## Words and conjugators -/

/-- A word in the Artin generators on `n` strands. The letter `(i, true)` is `σᵢ`, and `(i, false)` is `σᵢ⁻¹`.
Strands and generators are numbered from `0`, where the paper starts at `1`. -/
abbrev BraidWord (n : ℕ) : Type := List (Fin (n - 1) × Bool)

/-- The braid that a word stands for. -/
def BraidWord.value (w : BraidWord n) : BraidGroup n := FreeGroup.evalWord BraidGroup.σ w

/-- Two tuples `(f₁, …, fₖ)` and `(f₁', …, fₖ')` of words, written as the list of the pairs `(fᵢ, fᵢ')`. -/
abbrev TuplePair (n : ℕ) : Type := List (BraidWord n × BraidWord n)

/-- The braid `φ` conjugates each member of the first tuple to the corresponding member of the second. -/
def IsConjugator (φ : BraidGroup n) (L : TuplePair n) : Prop := ∀ f ∈ L, φ * f.1.value * φ⁻¹ = f.2.value

/-! ## Extended words -/

/-- The full twist `(σᵢ σᵢ₊₁ ⋯ σⱼ₋₁) ^ (j - i + 1)` on the strands `i, …, j`. It is trivial unless `i < j`. -/
def twist (i j : Fin n) : BraidGroup n :=
  (List.ofFn fun k : Fin (j.val - i.val) => BraidGroup.σ ⟨i.val + k.val, by omega⟩).prod ^ (j.val - i.val + 1)

/-- A letter `σᵢ` or `σᵢ⁻¹`, or the `t`-th power of a full twist. -/
inductive ExtendedLetter (n : ℕ) : Type
  | artin (l : Fin (n - 1) × Bool)
  | twists (i j : Fin n) (t : ℤ)

/-- An extended word, as in Definition 5.1 of the paper. -/
abbrev ExtendedWord (n : ℕ) : Type := List (ExtendedLetter n)

/-- The braid that an extended word stands for. -/
def ExtendedWord.value (w : ExtendedWord n) : BraidGroup n :=
  (w.map fun | .artin l => BraidWord.value [l] | .twists i j t => twist i j ^ t).prod

/-- The number of letters plus the total number of bits of the exponents. -/
def ExtendedWord.size (w : ExtendedWord n) : ℕ := (w.map fun | .artin _ => 1 | .twists _ _ t => 1 + t.natAbs.size).sum

/-! ## Straight-line programs -/

/-- A rule defines a word as the empty word, as a letter, or as the product of the words of the rules `i` and `j`. -/
inductive Rule (α : Type) : Type
  | empty
  | letter (a : α)
  | product (i j : ℕ)

instance [Coded α] : Coded (Rule α) :=
  .comap (β := Option (α ⊕ ℕ × ℕ))
    (fun | .empty => none | .letter a => some (.inl a) | .product i j => some (.inr (i, j)))
    (by rintro (_ | _ | _) (_ | _ | _) <;> simp)

/-- The word of a rule, given the words of the rules before it. A reference to any other rule counts as empty. -/
def Rule.word (earlier : List (List α)) : Rule α → List α
  | .empty => []
  | .letter a => [a]
  | .product i j => earlier.getD i [] ++ earlier.getD j []

/-- A straight-line program is a list of rules. -/
abbrev Program (α : Type) : Type := List (Rule α)

/-- The words of all the rules, in order. -/
def Program.words (p : Program α) : List (List α) := p.foldl (fun earlier r => earlier ++ [r.word earlier]) []

/-- A program stands for the word of its last rule, which can be exponentially longer than the program. -/
def Program.word (p : Program α) : List α := p.words.getLastD []

/-! ## Two measures of a pair of tuples -/

/-- The length of a shortest conjugating word, or `0` if there is none. -/
def shortestConjugator (L : TuplePair n) : ℕ := sInf {ℓ | ∃ φ : BraidWord n, IsConjugator φ.value L ∧ φ.length = ℓ}

/-- The permutation of the strands `0, …, n - 1` that a word induces. -/
def BraidWord.permutation (w : BraidWord n) : Equiv.Perm ℕ :=
  FreeGroup.evalWord (fun i : Fin (n - 1) => Equiv.swap i.val (i.val + 1)) w

/-- The largest order of an element of the finite group that the permutations of the first tuple generate. -/
def largestOrder (L : TuplePair n) : ℕ :=
  sSup {q | ∃ π ∈ Subgroup.closure {π | ∃ f ∈ L, f.1.permutation = π}, orderOf π = q}

end BraidConjugacy
