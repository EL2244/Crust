import Shared.Algebra.Codes.Defs
import Shared.Complexity.PolyTime.Search.Echelon
import Shared.Cryptography.Definitions.Encodings
import TensorIsomorphism.Definitions.Conventions

/-!
# The assumptions: tensors, codes and forms (Sections 1 and 8)

Each of the three says that a masked copy of a uniform object looks like a fresh object, even beside the original.
-/

noncomputable section
namespace TensorIsomorphism
open Complexity Cryptography Matrix

section
variable {X G : Type} [Finite G] [Nonempty G]

/-- The pair `(x, [x])` of a sample from `μ` and its image under a uniform mask. -/
def maskedPair (μ : Law X) (mask : G → X → X) : Law (X × X) := μ.bind fun x => (unif G).map fun g => (x, mask g x)

/-- Adversaries of size `S` cannot tell `(x, [x])` from two independent samples with advantage above `ε`. -/
def MasksHide [Bits X] (𝒜 : Adversaries) (μ : Law X) (mask : G → X → X) (S : ℕ) (ε : ℝ) : Prop :=
  maskedPair μ mask ≈[𝒜, S, ε] μ.prod μ

end

/-- The `m × n` matrices over `F`. -/
abbrev Mat (F : GF) (m n : ℕ) : Type := Matrix (Fin m) (Fin n) F

/-- The invertible `n × n` matrices over `F`. -/
abbrev GLn (F : GF) (n : ℕ) : Type := GL (Fin n) F

variable {F : GF} {k n v v' : ℕ}

/-- Circuits are given an invertible matrix by its entries, as machines are. -/
instance : Bits (GLn F n) := bitsOfInjective Units.val Units.val_injective

/-! ## Tensors -/

/-- The side lengths of a tensor. -/
structure Format where
  (n₁ n₂ n₃ : ℕ)

/-- A tensor is a list of `n₁` slices, each an `n₂ × n₃` matrix. -/
abbrev Tensor (F : GF) (f : Format) : Type := Fin f.n₁ → Mat F f.n₂ f.n₃

/-- A mask changes the basis on each of the three sides. -/
def maskTensor {f : Format} : GLn F f.n₁ × GLn F f.n₂ × GLn F f.n₃ → Tensor F f → Tensor F f
  | (R, P, Q), M => fun i => ∑ j, R.val i j • (P.val * M j * Q.val)

/-- Decisional tensor isomorphism at one format, against size `S` and with advantage `ε`. -/
def DTI (𝒜 : Adversaries) (F : GF) (f : Format) (S : ℕ) (ε : ℝ) : Prop :=
  MasksHide 𝒜 (unif (Tensor F f)) maskTensor S ε

/-- The formats of Theorem 1.1. -/
def formats (n : ℕ) : Set Format := {f | n ≤ f.n₁ ∧ f.n₁ < 2 * n ∧ n ≤ f.n₂ ∧ f.n₂ ≤ 2 * n ∧ f.n₃ = n}

/-- The hypothesis of Theorem 1.1: along every sequence of those formats, adversaries of polynomial size have negligible
advantage against decisional tensor isomorphism. -/
def TensorAssumption (𝒜 : Adversaries) (F : GF) : Prop :=
  ∀ f : ℕ → Format, (∀ n ≥ 1, f n ∈ formats n) → Polynomially fun n => DTI 𝒜 F (f n)

/-! ## Codes -/

/-- A monomial map permutes the columns and multiplies them by nonzero scalars. -/
abbrev Monomial (F : GF) (n : ℕ) : Type := Equiv.Perm (Fin n) × (Fin n → Fˣ)

def Monomial.matrix : Monomial F n → Mat F n n
  | (π, d) => π.permMatrix F * diagonal fun j => (d j).val

/-- A mask on a generator matrix consists of an invertible row operation and a monomial map. -/
def maskMatrix : GLn F k × Monomial F n → Mat F k n → Mat F k n
  | (R, Q), M => R.val * M * Q.matrix

/-- A mask on a code, that is, on a subspace, is a monomial map. -/
def maskCode (Q : Monomial F n) (C : LinearCode F (Fin n)) : LinearCode F (Fin n) := C.map Q.matrix.vecMulLinear

/-- A circuit is given a code in reduced echelon form. -/
instance : Bits (LinearCode F (Fin n)) := bitsOfInjective echelon echelon_injective

/-- A uniform code of dimension `k` and length `n`, where `k ≤ n`. -/
def randomCode (F : GF) (k n : ℕ) : Law (LinearCode F (Fin n)) := (unif (LinearCode F (Fin n))).cond (·.dim = k)

/-- Decisional code equivalence, against size `S` and with advantage `ε`. It is known to fail for `q ≤ 4`. -/
def DCE (𝒜 : Adversaries) (F : GF) (k n S : ℕ) (ε : ℝ) : Prop := MasksHide 𝒜 (randomCode F k n) maskCode S ε

/-! ## Forms

`orZero x i` is the entry `x i` of a tuple, or zero if `i` is out of range. -/

/-- Alternating matrices, symmetric matrices and homogeneous quadratic polynomials. -/
inductive FormType | alternating | symmetric | quadratic
  deriving DecidableEq

/-- The number `b` of coefficients that a form in `v` variables gains with one more variable. -/
def FormType.gain (τ : FormType) (v : ℕ) : ℕ := if τ = .alternating then v else v + 1

/-- A form in `v` variables is given by its coefficients `f j i`, for `i < j` if it is alternating and for `i ≤ j`
otherwise. -/
abbrev Form (F : GF) (τ : FormType) (v : ℕ) : Type := ∀ j : Fin v, Fin (τ.gain j) → F

variable {τ : FormType}

/-- The matrix `A` of a form. For a polynomial it is upper triangular, and the polynomial is `x A xᵀ`. -/
def Form.matrix (f : Form F τ v) : Mat F v v := of fun i j =>
  if i ≤ j then orZero (f j) i
  else match τ with
    | .alternating => -orZero (f i) j
    | .symmetric => orZero (f i) j
    | .quadratic => 0

/-- The form of a matrix. A polynomial collects the terms `xᵢ xⱼ` and `xⱼ xᵢ`. -/
def Form.ofMatrix (τ : FormType) (A : Mat F v v) : Form F τ v := fun j i =>
  orZero (fun r => if τ = .quadratic ∧ r ≠ j then A r j + A j r else A r j) i

/-- The change of variables `x ↦ x Q`. If `Q` has fewer rows than columns, it restricts the form to the span of the
rows. -/
def Form.subst (Q : Mat F v' v) (f : Form F τ v) : Form F τ v' := Form.ofMatrix τ (Q * f.matrix * Qᵀ)

/-- A mask on a list of forms changes the basis of the list and changes the variables. -/
def maskForms : GLn F k × GLn F v → (Fin k → Form F τ v) → Fin k → Form F τ v
  | (R, Q), f => fun i => ∑ j, R.val i j • (f j).subst Q.val

/-- Decisional isomorphism of lists of `k` forms in `v` variables, against size `S` and with advantage `ε`. For
symmetric matrices it is known to fail if `q` is even. -/
def DFI (𝒜 : Adversaries) (F : GF) (τ : FormType) (k v S : ℕ) (ε : ℝ) : Prop :=
  MasksHide 𝒜 (unif (Fin k → Form F τ v)) maskForms S ε

/-- The pairs `(k, v)` of Theorem 8.3. -/
def formFormats (n : ℕ) : Set (ℕ × ℕ) :=
  {(k, v) | k = n ∧ v = n ∨ n < v ∧ v ≤ 2 * n + 1 ∧ n ≤ k ∧ k < n + v}

end TensorIsomorphism
