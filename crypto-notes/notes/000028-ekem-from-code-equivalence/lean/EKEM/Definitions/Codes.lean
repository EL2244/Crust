import Mathlib
import Shared.Algebra.Codes.Defs
import Shared.Algebra.Counting.Subspaces
import Shared.Probability.Definitions

/-! # Codes and masks over the field with 37 elements -/

noncomputable section
namespace EKEM

abbrev F : Type := ZMod 37

instance : Fact (Nat.Prime 37) := ⟨by norm_num⟩

/-- A linear code of length `N`, that is, a subspace of `Fin N → F`. -/
abbrev Code (N : ℕ) : Type := LinearCode F (Fin N)

/-- The image of a subspace under a linear function. This is `Submodule.map`, with the proof of linearity left for
later. -/
def image {V W : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W] (f : V → W) (C : Submodule F V) :
    Submodule F W :=
  .span F (f '' C)

/-- A uniform self-orthogonal code of length `N` and dimension `k`. There is one whenever `2 * k ≤ N`. -/
def randomCode (N k : ℕ) : Law (Code N) := (unif (Code N)).cond fun C => C ≤ C.dual ∧ C.dim = k

/-! ## Masks -/

/-- A mask is a signed permutation. It negates the positions `i` with `negates i`, and then moves each position `i` to
`perm i`. -/
@[ext] structure Mask (n : ℕ) where
  perm : Equiv.Perm (Fin n)
  negates : Fin n → Bool

namespace Mask
variable {n ℓ : ℕ}

instance : Inhabited (Mask n) := ⟨⟨.refl _, fun _ => false⟩⟩

instance : Finite (Mask n) :=
  .of_injective (fun g : Mask n => (g.perm, g.negates)) fun _ _ h => Mask.ext (congrArg (·.1) h) (congrArg (·.2) h)

def apply (g : Mask n) (v : Fin n → F) : Fin n → F := (fun i => if g.negates i then -v i else v i) ∘ g.perm.symm

/-- The mask on the first `n` coordinates. The other `ℓ` stay in place. -/
def applyFirst (g : Mask n) (v : Fin (n + ℓ) → F) : Fin (n + ℓ) → F :=
  Fin.append (g.apply (v ∘ Fin.castAdd ℓ)) (v ∘ Fin.natAdd n)

end Mask

/-! ## Reduced echelon form -/

variable {N : ℕ}

open Classical in
/-- The pivots are the coordinates at which some codeword has its first nonzero entry. -/
def pivots (C : Code N) : Finset (Fin N) := {i | ∃ c ∈ C, c i ≠ 0 ∧ ∀ j < i, c j = 0}

/-- The unique codeword that is 1 at the pivot `i` and 0 at the other pivots. -/
def echelonRow (C : Code N) (i : Fin N) : Fin N → F :=
  Classical.epsilon fun c => c ∈ C ∧ ∀ j ∈ pivots C, c j = if j = i then 1 else 0

/-- The reduced echelon basis. -/
def echelonBasis (C : Code N) : List (Fin N → F) := (pivots C).sort.map (echelonRow C)

end EKEM
