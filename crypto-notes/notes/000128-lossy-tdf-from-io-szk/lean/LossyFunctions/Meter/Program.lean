import LossyFunctions.Construction

/-!
# The claw-free function

The program of Proposition 9.1. Its first input bit selects one of two permutations, and the result is padded and
permuted again. In the *disjoint* mode the selecting bit is kept, and in the other mode it is erased, so that the two
halves have the same image.
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography

/-- The length of the output. -/
def clawLength (n : ℕ) : ℕ := (n + 2) ^ 2

/-- The program, with the keys of the two input permutations and of the output permutation. -/
def clawProgram (P : PermutableFamily) (disjoint : Bool) (n k : ℕ) (K : (Str k × Str k) × Str k) (x : Str (n + 1)) :
    Str (clawLength n) :=
  (P.perm k (clawLength n) K.2).symm
    (fit (clawLength n) (Fin.cons (if disjoint then x 0 else 0) (pairOfPermutations P n k K.1 x) : Str (n + 1)))

end LossyFunctions
