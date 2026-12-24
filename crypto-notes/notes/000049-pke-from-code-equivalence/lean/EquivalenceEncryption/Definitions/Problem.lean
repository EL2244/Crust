import Shared.Algebra.Codes.Defs
import Shared.Complexity.PolyTime.Search.Echelon
import Shared.Probability.Definitions

/-! # Self-dual codes and the code equivalence problem

Vectors are rows, and matrices act on the right. A `Law X` is a probability distribution on `X`. -/

noncomputable section
namespace EquivalenceEncryption
open Matrix Complexity

structure OddPrime : Type where
  val : ℕ
  prime : val.Prime
  odd : val ≠ 2

instance (p : OddPrime) : Fact p.val.Prime := ⟨p.prime⟩

/-- The field with `p` elements. -/
abbrev 𝔽 (p : OddPrime) : Type := ZMod p.val

/-- A code of length `n` is a subspace of `𝔽ⁿ`. -/
abbrev Code (p : OddPrime) (n : ℕ) : Type := LinearCode (𝔽 p) (Fin n)

/-- A table is an `n × n` matrix. -/
abbrev Table (p : OddPrime) (n : ℕ) : Type := Matrix (Fin n) (Fin n) (𝔽 p)

variable {p : OddPrime} {n : ℕ}

/-! ## Codes -/

/-- The code equals its orthogonal complement. -/
def SelfDual (C : Code p n) : Prop := LinearCode.dual C = C

/-- The uniform distribution on the self-dual codes. There are such codes when `4 ∣ n`. -/
def uniformSelfDual (p : OddPrime) (n : ℕ) : Law (Code p n) := (unif (Code p n)).cond SelfDual

/-- `C ⬝ X` is the code of all words `u X` with `u ∈ C`. -/
def imageCode (C : Code p n) (X : Table p n) : Code p n := C.map X.vecMulLinear

@[inherit_doc] scoped infixl:70 " ⬝ " => imageCode

/-- Definition 9.1. Every integer matrix with entries in `[-B, B]` that maps the code into itself is scalar. -/
def Rigid (B : ℕ) (C : Code p n) : Prop :=
  ∀ X : Matrix (Fin n) (Fin n) ℤ, (∀ i j, |X i j| ≤ B) → C ⬝ X.map Int.cast ≤ C → ∃ a : ℤ, X = a • 1

/-! ## The problem (Definition 7.1) -/

/-- The three groups of matrices, which give the problems PCE, SPCE and LCE. -/
inductive Symmetry : Type
  | permutation
  | signed
  | monomial

/-- The non-zero entries that the matrices of the group may have. -/
def Symmetry.Allows : Symmetry → 𝔽 p → Prop
  | .permutation, a => a = 1
  | .signed, a => a = 1 ∨ a = -1
  | .monomial, a => a ≠ 0

/-- The matrix whose row `i` has the entry `d i` in the column `π i`, and zeros elsewhere. -/
def monomialMatrix (π : Equiv.Perm (Fin n)) (d : Fin n → 𝔽 p) : Table p n := diagonal d * π.permMatrix (𝔽 p)

/-- `M` has one non-zero entry in each row and column, and the group allows these entries. -/
def Symmetry.Contains (G : Symmetry) (M : Table p n) : Prop := ∃ π d, (∀ i, G.Allows (d i)) ∧ M = monomialMatrix π d

/-- The uniform distribution on the group. -/
def Symmetry.uniform (G : Symmetry) (p : OddPrime) (n : ℕ) : Law (Table p n) := (unif (Table p n)).cond G.Contains

/-- An instance is a pair of codes `(C, D)`. -/
abbrev Instance (p : OddPrime) (n : ℕ) : Type := Code p n × Code p n

/-- A solution is any matrix of the group that maps `C` onto `D`. -/
def Solves (G : Symmetry) (I : Instance p n) (M : Table p n) : Prop := G.Contains M ∧ I.1 ⬝ M = I.2

/-- A random instance, together with the matrix from which it was made. -/
def randomInstance (G : Symmetry) (p : OddPrime) (n : ℕ) : Law (Instance p n × Table p n) :=
  (uniformSelfDual p n).bind fun C => (G.uniform p n).map fun M => ((C, C ⬝ M), M)

/-- The probability that the randomized algorithm `A` finds a solution of a random instance. -/
def success (G : Symmetry) (A : Instance p n → Law (Table p n)) : ℝ :=
  (randomInstance G p n).ex fun x => (A x.1).pr (Solves G x.1)

/-! ## How a machine receives these objects

The prime and the elements of its field are written in binary, so `p` may be exponentially large. A code is given by its
reduced echelon basis, which says nothing about how the code was made. Lengths such as `n` are written in unary. -/

instance : Coded OddPrime := .comap (fun p => Binary.mk p.val) fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by cases h; rfl

instance (priority := high) : Coded (𝔽 p) := .comap Binary.mk fun _ _ => Binary.mk.inj

instance : Coded (Code p n) := .comap echelon echelon_injective

end EquivalenceEncryption
