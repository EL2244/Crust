import EKEM.Definitions.Strings
import Shared.Complexity.Bits.Projection
import Shared.Cryptography.Definitions.Attackers

/-! # Straight-line computations

All the classical work of the reduction, apart from hashing, is done without jumps or coins. We describe such a
computation, like a circuit, by the set of functions of the input that it has stored in memory. There are two ways to
store more, each at the number of instructions that it takes.

* A sum of `k` products of bits takes one instruction to clear a cell and `k` Toffoli gates.
* Table lookups take one instruction for each bit of the table, of the addresses and of the results. This is how
  arithmetic in the field is done. -/

noncomputable section
namespace EKEM
open Complexity

/-- `Stores A t S`: a computation that has the bits `A` can have the bits `S` after `t` instructions. -/
inductive Stores {X : Type} (A : Set (X → F2)) : ℕ → Set (X → F2) → Prop
  | start : Stores A 0 A
  | products {t k : ℕ} {S : Set (X → F2)} (a b : Fin k → X → F2) : Stores A t S → (∀ i, a i ∈ S) → (∀ i, b i ∈ S) →
      Stores A (t + (k + 1)) (insert (fun x => ∑ i, a i x * b i x) S)
  /-- `k` lookups in a table with addresses of `a` bits and entries of `b` bits. -/
  | lookups {t k a b : ℕ} {S : Set (X → F2)} (table : (Fin a → F2) → Fin b → X → F2)
    (address : Fin k → Fin a → X → F2) :
      a ≤ 1024 → Stores A t S → (∀ u j, table u j ∈ S) → (∀ i j, address i j ∈ S) →
      Stores A (t + (2 ^ a * b + k * (a + b)))
        (S ∪ Set.range fun (p : Fin k × Fin b) x => table (address p.1 · x) p.2 x)

variable {α β : Type} [Bits α] [Bits β]

/-- The function `f` is computed by at most `t` instructions in a straight line. -/
def Straight (f : α → β) (t : ℕ) : Prop := ∃ s ≤ t, ∃ S, Stores (inputs α) s S ∧ ∀ j, (fun x => bit j (f x)) ∈ S

/-- The same for a function whose values are strings of a fixed length. -/
def StraightString (f : α → List Bool) (length t : ℕ) : Prop :=
  ∃ g : α → Fin length → Bool, Straight g t ∧ ∀ x, List.ofFn (g x) = f x

end EKEM
