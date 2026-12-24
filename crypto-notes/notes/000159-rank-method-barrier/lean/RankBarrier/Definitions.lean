import Mathlib
import Shared.Algebra.MvPolynomial.Defs
import Shared.Complexity.Definitions.ArithCircuit

/-!
# Definitions

Rank methods, the four spaces of polynomials, the models of computation, and what it means for a model to be a barrier.
Bounds on size and width are real numbers, so that they can be written as in the paper.
-/

noncomputable section

namespace RankBarrier

open MvPolynomial Complexity
open scoped BigOperators Pointwise

variable {F : Type} [Field F] {ι σ : Type}

/-! ## Rank methods -/

/-- A *matrix of degree at most `a`*. It has any size, and its entries are polynomials of degree at most `a` in
coordinates indexed by `ι`. In a rank method, `ι` is the set of monomials, and the coordinates of a polynomial `f` are
its coefficients `f.coeff`. (Those of the monomials that cannot occur in `f` are simply zero.) -/
structure PolyMatrix (F ι : Type) [Field F] (a : ℕ) where
  (rows cols : ℕ)
  entries : Matrix (Fin rows) (Fin cols) (MvPolynomial ι F)
  degree_le : ∀ i j, totalDegree (entries i j) ≤ a

/-- The rank of `N(c)`. The point `c` has its coordinates in `F` or in an extension of `F`. -/
def PolyMatrix.rank {a : ℕ} (N : PolyMatrix F ι a) {K : Type} [Field K] [Algebra F K] (c : ι → K) : ℕ :=
  (N.entries.map (aeval c)).rank

/-- The polynomial `f` attains the fraction `θ` of the maximal rank of `N` on `W`: `rank N(f) ≥ θ R(N)`. A polynomial is
a finite linear combination of monomials, an element of `AddMonoidAlgebra F ι`, whether or not its variables commute. -/
def PolyMatrix.Attains {a : ℕ} (N : PolyMatrix F ι a) {K : Type} [Field K] [Algebra F K]
    (W : Set (AddMonoidAlgebra K ι)) (θ : ℝ) (f : AddMonoidAlgebra F ι) : Prop :=
  ∀ g ∈ W, θ * N.rank g.coeff ≤ N.rank f.coeff

/-- Some rank method of degree at most `a` and with *gap* `δ` proves that a target in `W` is not easy: every easy
polynomial has less than `1 - δ` times its rank. -/
def Excludes (a : ℕ) (δ : ℝ) (W : Set (AddMonoidAlgebra F ι)) (Easy : AddMonoidAlgebra F ι → Prop) : Prop :=
  ∃ N : PolyMatrix F ι a, ∃ target ∈ W, ∀ f ∈ W, Easy f → N.rank f.coeff < (1 - δ) * N.rank target.coeff

/-- **The barrier.** Under every matrix of degree at most `a` on the space `W`, some easy polynomial misses at most the
fraction `δ` of the maximal rank. -/
def Barrier (a : ℕ) (δ : ℝ) (W : Set (AddMonoidAlgebra F ι)) (Easy : AddMonoidAlgebra F ι → Prop) : Prop :=
  ∀ N : PolyMatrix F ι a, ∃ f ∈ W, Easy f ∧ N.Attains W (1 - δ) f

open Classical in
/-- The factor `κ` of equation (1.1). -/
def kappa (F : Type) [Field F] (a : ℕ) (δ : ℝ) : ℝ :=
  if ringChar F = 0 ∨ 2 * a / δ ≤ ringChar F then 4 * (a / δ) ^ 2 else 64 * (a / δ) ^ 4

/-- The set `X` has *rank ratio* at most `v` in `W` (Definition 3.5): under every linear map to matrices, it comes within
a factor `v` of the maximal rank on `W`. -/
def RankRatioLE (F : Type) [Field F] {V : Type} [AddCommGroup V] [Module F V] (X W : Set V) (v : ℝ) : Prop :=
  ∀ (rows cols : ℕ) (Ψ : V →ₗ[F] Matrix (Fin rows) (Fin cols) F), ∀ f ∈ W, ∃ x ∈ X, (Ψ f).rank ≤ v * (Ψ x).rank

/-- The sums of at most `k` elements of `X`. (For a set `Y`, `j • Y` is the sumset `Y + ⋯ + Y` with `j` terms.) -/
def sums {V : Type} [AddMonoid V] (k : ℝ) (X : Set V) : Set V := ⌊k⌋₊ • insert 0 X

/-! ## The spaces of polynomials -/

/-- The space `S_d` of forms of degree `d` in `n` variables. -/
def forms (n d : ℕ) (F : Type) [Field F] : Set (MvPolynomial (Fin n) F) := {f | IsHomogeneous f d}

/-- Polynomials in variables that do not commute: linear combinations of words. As for exponent vectors, the product of two
monomials, here their concatenation, is written `+`. -/
abbrev NCPolynomial (σ F : Type) [Field F] := AddMonoidAlgebra F (FreeAddMonoid σ)

/-- A variable that does not commute with the others. -/
def ncX (i : σ) : NCPolynomial σ F := .single (.of i) 1

/-- The forms of degree `d` in `n` variables that do not commute. -/
def ncForms (n d : ℕ) (F : Type) [Field F] : Set (NCPolynomial (Fin n) F) :=
  {f | ∀ u, f.coeff u ≠ 0 → u.length = d}

/-- The variables come in `d` sets of `n`. Every monomial of `f` has one variable from each set in `S`, and no others. -/
def IsSetMultilinear {d n : ℕ} (S : Finset (Fin d)) (f : MvPolynomial (Fin d × Fin n) F) : Prop :=
  ∀ s ∈ support f, ∀ p, ∑ i, s (p, i) = if p ∈ S then 1 else 0

/-- The set-multilinear forms in `d` sets of `n` variables. -/
def setMultilinearForms (n d : ℕ) (F : Type) [Field F] : Set (MvPolynomial (Fin d × Fin n) F) :=
  {f | IsSetMultilinear .univ f}

/-- The multilinear polynomials in `d` variables. -/
def multilinearPolynomials (d : ℕ) (F : Type) [Field F] : Set (MvPolynomial (Fin d) F) := {f | IsMultilinear f}

/-! ## Branching programs -/

/-- Every entry of `M` is a linear form. -/
def IsLinear {α β : Type} (M : Matrix α β (MvPolynomial σ F)) : Prop := ∀ i j, IsHomogeneous (M i j) 1

/-- `f` has a homogeneous algebraic branching program with `d` layers and width at most `w`: it is an entry of a product
of `d` square matrices of linear forms, of order at most `w`. -/
def HasProgram (d : ℕ) (w : ℝ) (f : MvPolynomial σ F) : Prop :=
  ∃ (k : ℕ) (layers : List (Matrix (Fin k) (Fin k) (MvPolynomial σ F))) (source sink : Fin k),
    k ≤ w ∧ layers.length = d ∧ (∀ M ∈ layers, IsLinear M) ∧ layers.prod source sink = f

/-- The output of the program of width `w` in which `ξ (l, i, j, t)` is the coefficient of the variable `t` on the edge
from `i` to `j` in the layer `l`. -/
def programOutput {n d w : ℕ} [NeZero w] (ξ : Fin d × Fin w × Fin w × Fin n → F) : MvPolynomial (Fin n) F :=
  (List.ofFn fun l => Matrix.of fun i j => (∑ t, ξ (l, i, j, t) • X t : MvPolynomial (Fin n) F)).prod 0 0

/-! ## Circuits

An `ArithCircuit` has gates `+`, `-`, `×` with two operands each, and any constants of the field. Its size is the number of
gates, so a multiplication by a constant costs a gate. Up to a constant factor this is the paper's number of edges. A
circuit is evaluated at the variables, so it computes a formal polynomial. The conditions on the values of the gates become
the usual syntactic ones when the gates with value zero are removed. -/

/-- `f` has a circuit of size at most `s`. -/
def HasCircuit (s : ℝ) (f : MvPolynomial σ F) : Prop :=
  ∃ C : ArithCircuit F σ Unit, C.size ≤ s ∧ C.eval X () = f

/-- `f` has a circuit of size at most `s` in which every gate computes a form. -/
def HasHomogeneousCircuit (s : ℝ) (f : MvPolynomial σ F) : Prop :=
  ∃ C : ArithCircuit F σ Unit, C.size ≤ s ∧ C.eval X () = f ∧ ∀ j, ∃ e, IsHomogeneous (C.value (X (R := F)) j) e

/-- `f` has a non-commutative circuit of size at most `s` in which every gate computes a form. -/
def HasNCCircuit {n : ℕ} (s : ℝ) (f : NCPolynomial (Fin n) F) : Prop :=
  ∃ C : ArithCircuit F (Fin n) Unit, C.size ≤ s ∧ C.eval ncX () = f ∧ ∀ j, ∃ e, C.value ncX j ∈ ncForms n e F

/-- `f` has a circuit of size at most `s` in which every gate is set-multilinear in some of the sets of variables. -/
def HasSetMultilinearCircuit {d n : ℕ} (s : ℝ) (f : MvPolynomial (Fin d × Fin n) F) : Prop :=
  ∃ C : ArithCircuit F (Fin d × Fin n) Unit, C.size ≤ s ∧ C.eval X () = f ∧
    ∀ j, ∃ S, IsSetMultilinear S (C.value (X (R := F)) j)

/-- The variables from which there is a path to an operand of the gate `j`. -/
def variablesBelow (C : ArithCircuit F σ Unit) (j : Fin C.size) : σ ⊕ F ⊕ Fin j → Set σ
  | .inl i => {i}
  | .inr (.inl _) => ∅
  | .inr (.inr k) =>
    let gate : Fin C.size := ⟨k, k.2.trans j.2⟩
    variablesBelow C gate (C.left gate) ∪ variablesBelow C gate (C.right gate)
termination_by j.val

/-- `f` has a syntactically multilinear circuit of size at most `s`: no variable lies below both operands of a product. -/
def HasMultilinearCircuit (s : ℝ) (f : MvPolynomial σ F) : Prop :=
  ∃ C : ArithCircuit F σ Unit, C.size ≤ s ∧ C.eval X () = f ∧
    ∀ j, C.op j = .mul → Disjoint (variablesBelow C j (C.left j)) (variablesBelow C j (C.right j))

/-! ## Formulas and depth four -/

/-- An arithmetic formula. `smul` puts a constant on an edge. -/
inductive Formula (σ F : Type)
  | var (i : σ)
  | smul (c : F) (φ : Formula σ F)
  | add (φ ψ : Formula σ F)
  | mul (φ ψ : Formula σ F)

def Formula.eval : Formula σ F → MvPolynomial σ F
  | var i => X i
  | smul c φ => c • φ.eval
  | add φ ψ => φ.eval + ψ.eval
  | mul φ ψ => φ.eval * ψ.eval

def Formula.leaves : Formula σ F → ℕ
  | var _ => 1
  | smul _ φ => φ.leaves
  | add φ ψ | mul φ ψ => φ.leaves + ψ.leaves

/-- The formula is homogeneous of the given degree: it only ever adds forms of the same degree. -/
inductive Formula.HasDegree : Formula σ F → ℕ → Prop
  | var (i : σ) : HasDegree (var i) 1
  | smul {φ : Formula σ F} {e : ℕ} (c : F) : HasDegree φ e → HasDegree (smul c φ) e
  | add {φ ψ : Formula σ F} {e : ℕ} : HasDegree φ e → HasDegree ψ e → HasDegree (add φ ψ) e
  | mul {φ ψ : Formula σ F} {e e' : ℕ} : HasDegree φ e → HasDegree ψ e' → HasDegree (mul φ ψ) (e + e')

/-- `f` has a homogeneous formula of degree `d` with at most `s` leaves. -/
def HasFormula (d : ℕ) (s : ℝ) (f : MvPolynomial σ F) : Prop :=
  ∃ φ : Formula σ F, φ.leaves ≤ s ∧ φ.HasDegree d ∧ φ.eval = f

/-- `f` is a sum of at most `s` products, each of `k` forms of degree at most `b`. (For a set `Y`, `Y ^ k` is the set of
products of `k` of its elements, which need not be equal.) -/
def HasDepthFour (k b : ℕ) (s : ℝ) (f : MvPolynomial σ F) : Prop :=
  f ∈ sums s ({g | ∃ e ≤ b, IsHomogeneous g e} ^ k)

/-! ## Variants of the barrier, for Section 8 -/

/-- One easy polynomial serves all matrices of a finite list, or of a countable list if the field is uncountable. -/
def ListBarrier (a : ℕ) (δ : ℝ) (W : Set (AddMonoidAlgebra F ι)) (Easy : AddMonoidAlgebra F ι → Prop) : Prop :=
  ∀ list : Set (PolyMatrix F ι a), list.Finite ∨ (Countable list ∧ ¬ Countable F) →
    ∃ f ∈ W, Easy f ∧ ∀ N ∈ list, N.Attains W (1 - δ) f

open Classical in
/-- The expected rank of `N(f)` when the parameters of `f` are drawn independently and uniformly from `A`. -/
def PolyMatrix.expectedRank {a : ℕ} {P : Type} [Fintype P] (N : PolyMatrix F ι a) (f : (P → F) → AddMonoidAlgebra F ι)
    (A : Finset F) : ℝ :=
  𝔼 ξ ∈ Fintype.piFinset fun _ => A, (N.rank (f ξ).coeff : ℝ)

/-- There is one family of easy polynomials, whose coefficients have degree at most `e` in some number of parameters, for
which parameters drawn at random from any finite set `A` give a high expected rank under every matrix. -/
def RandomBarrier (e a : ℕ) (δ : ℝ) (W : Set (AddMonoidAlgebra F ι)) (Easy : AddMonoidAlgebra F ι → Prop) : Prop :=
  ∃ (k : ℕ) (f : (Fin k → F) → AddMonoidAlgebra F ι),
    (∀ ξ, f ξ ∈ W ∧ Easy (f ξ)) ∧ (∀ u, HasDegreeLE (fun ξ => (f ξ).coeff u) e) ∧
    ∀ (N : PolyMatrix F ι a) (A : Finset F), A.Nonempty → ∀ g ∈ W,
      (1 - δ) * (1 - a * e / A.card) * N.rank g.coeff ≤ N.expectedRank f A

/-- The barrier over a field with `q` elements. An easy polynomial over that field attains the fraction
`(1 - δ)² (1 - a/q)` of the maximal rank over the algebraic closure. -/
def FiniteBarrier (F : Type) [Field F] [Fintype F] (a : ℕ) (δ : ℝ)
    (W : ∀ (K : Type) [Field K], Set (AddMonoidAlgebra K ι)) (Easy : AddMonoidAlgebra F ι → Prop) : Prop :=
  ∀ N : PolyMatrix F ι a, ∃ f ∈ W F, Easy f ∧
    N.Attains (W (AlgebraicClosure F)) ((1 - δ) ^ 2 * (1 - a / Fintype.card F)) f

end RankBarrier
