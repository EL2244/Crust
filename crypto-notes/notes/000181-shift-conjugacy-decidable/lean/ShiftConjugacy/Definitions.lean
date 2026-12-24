import Mathlib
/-!
# Definitions

The first three sections are all that the decidability theorem and the theorem on periods need. The last two are
for det(I - tA), and for the criterion that says which isomorphisms come from conjugacies.
-/
namespace ShiftConjugacy
open SymbolicDynamics.FullShift (shift)
noncomputable section
variable {α β ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ## Shifts and conjugacy

A shift is a set of sequences `ℤ → α`. The shift map is Mathlib's `shift 1`, where `shift a x i = x (a + i)`. -/

/-- The shift of finite type on the symbols 0, …, n - 1 in which none of the listed words occurs. -/
def avoiding (n : ℕ) (words : List (List ℕ)) : Set (ℤ → Fin n) :=
  {x | ∀ w ∈ words, ∀ i : ℤ, ¬ ∀ j : Fin w.length, (x (i + j)).val = w[j]}

/-- A sliding block code. Each symbol of the image is determined by a window of fixed width around its position, by
the same rule everywhere: the positions `i` and `j` may differ. -/
def IsBlockCode {X : Set (ℤ → α)} {Y : Set (ℤ → β)} (h : X → Y) : Prop :=
  ∃ w : ℕ, ∀ (x y : X) (i j : ℤ), (∀ d : ℤ, |d| ≤ w → x.1 (i + d) = y.1 (j + d)) → (h x).1 i = (h y).1 j

/-- A conjugacy is a bijection that is a sliding block code in both directions. Between shifts of finite type, this is
the same as a homeomorphism that commutes with the shift map: see `CurtisHedlundLyndon` among the statements. -/
def IsConjugacy {X : Set (ℤ → α)} {Y : Set (ℤ → β)} (h : X ≃ Y) : Prop := IsBlockCode h ∧ IsBlockCode h.symm

def Conjugate (X : Set (ℤ → α)) (Y : Set (ℤ → β)) : Prop := ∃ h : X ≃ Y, IsConjugacy h

/-- The least period of a sequence, or 0 if it is not periodic. -/
def leastPeriod (x : ℤ → α) : ℕ := Function.minimalPeriod (shift 1) x

/-! ## Edge shifts -/

/-- An edge of a graph. Parallel edges are numbered from 0. -/
@[ext] structure Edge (ι : Type) where
  src : ι
  tgt : ι
  num : ℕ

/-- The edges have the discrete topology, and sequences of edges the product topology. -/
instance : TopologicalSpace (Edge ι) := ⊥

/-- X_A: the bi-infinite paths in the graph that has `A i j` edges from `i` to `j`. -/
def edgeShift (A : Matrix ι ι ℕ) : Set (ℤ → Edge ι) :=
  {x | ∀ s, (x s).num < A (x s).src (x s).tgt ∧ (x s).tgt = (x (s + 1)).src}

/-- o_k: the number of periodic orbits of length `k` in X_A. Each of them has `k` points. -/
def orbitCount (A : Matrix ι ι ℕ) (k : ℕ) : ℕ := Nat.card {x // x ∈ edgeShift A ∧ leastPeriod x = k} / k

/-- Some power A^k with k ≥ 1 has only positive entries. Mathlib defines this for matrices over a ring. -/
def Primitive (A : Matrix ι ι ℕ) : Prop := (A.map (Nat.cast : ℕ → ℤ)).IsPrimitive

/-- A is primitive, so that X_A is mixing, and X_A is infinite. For a primitive matrix, X_A is infinite exactly when the
spectral radius is greater than 1. This leaves out only the matrix (1) and the matrix of size 0. -/
def InfiniteMixing (A : Matrix ι ι ℕ) : Prop := Primitive A ∧ (edgeShift A).Infinite

/-! ## The two relations of Williams -/

def ShiftEquivalent (A : Matrix ι ι ℕ) (B : Matrix κ κ ℕ) : Prop :=
  ∃ (lag : ℕ) (R : Matrix ι κ ℕ) (S : Matrix κ ι ℕ),
    1 ≤ lag ∧ A * R = R * B ∧ S * A = B * S ∧ R * S = A ^ lag ∧ S * R = B ^ lag

/-- A square matrix of non-negative integers. -/
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℕ

/-- Joined by a sequence of steps RS → SR. -/
inductive StrongShiftEquivalent : {n m : ℕ} → Mat n → Mat m → Prop
  | step {n m : ℕ} (R : Matrix (Fin n) (Fin m) ℕ) (S : Matrix (Fin m) (Fin n) ℕ) :
      StrongShiftEquivalent (R * S) (S * R)
  | trans {l m n : ℕ} {A : Mat l} {B : Mat m} {C : Mat n} :
      StrongShiftEquivalent A B → StrongShiftEquivalent B C → StrongShiftEquivalent A C

/-! ## Dimension modules

The variable t of the paper is written `X`. -/

section
open Polynomial

/-- I - tA. -/
def presentation (A : Matrix ι ι ℕ) : Matrix ι ι ℤ[X] := 1 - (X : ℤ[X]) • A.map Nat.cast

/-- D_A: the row vectors over ℤ[t], modulo the rows of I - tA. -/
abbrev DimensionModule (A : Matrix ι ι ℕ) := (ι → ℤ[X]) ⧸ Submodule.span ℤ[X] (Set.range (presentation A).row)

/-- The element t^s e_i of D_A. -/
def generator (A : Matrix ι ι ℕ) (s : ℕ) (i : ι) : DimensionModule A := Submodule.Quotient.mk (Pi.single i (X ^ s))

/-- The sums of elements t^s e_i. Negative exponents would add nothing, because t⁻¹ e_i = ∑ A_ij e_j. -/
def positiveCone (A : Matrix ι ι ℕ) : AddSubmonoid (DimensionModule A) :=
  AddSubmonoid.closure {v | ∃ s i, v = generator A s i}

/-- The isomorphisms D_A → D_B of modules over ℤ[t]. -/
abbrev ModuleIso (A : Matrix ι ι ℕ) (B : Matrix κ κ ℕ) := DimensionModule A ≃ₗ[ℤ[X]] DimensionModule B

variable {A : Matrix ι ι ℕ} {B : Matrix κ κ ℕ}

def IsOrderIso (φ : ModuleIso A B) : Prop := ∀ v, φ v ∈ positiveCone B ↔ v ∈ positiveCone A

/-- The polynomial matrix R₀ + R₁ t + R₂ t² + ⋯ represents `φ`. -/
def Represents (R : List (Matrix ι κ ℤ)) (φ : ModuleIso A B) : Prop :=
  ∀ i, φ (generator A 0 i) = ∑ s : Fin R.length, ∑ j, R[s] i j • generator B s j

/-- The points that follow the path `x` until time `s`. -/
def ray (x : edgeShift A) (s : ℕ) : Set (edgeShift A) := {y | ∀ i < (s : ℤ), y.1 i = x.1 i}

/-- The class of this ray is t^s e_i, where `i` is the vertex at time `s`. -/
def rayClass (x : edgeShift A) (s : ℕ) : DimensionModule A := generator A s (x.1 s).src

/-- The map `h` induces `φ`: it takes a ray of class v to a disjoint union of rays whose classes add up to φ(v). -/
def Induces (h : edgeShift A → edgeShift B) (φ : ModuleIso A B) : Prop :=
  ∀ x s, ∃ (ys : Finset (edgeShift B)) (s' : ℕ),
    (ys : Set (edgeShift B)).PairwiseDisjoint (ray · s') ∧ h '' ray x s = ⋃ y ∈ ys, ray y s' ∧
    φ (rayClass x s) = ∑ y ∈ ys, rayClass y s'

/-- Some conjugacy X_A → X_B induces `φ`. -/
def Realizable (φ : ModuleIso A B) : Prop := ∃ h : edgeShift A ≃ edgeShift B, IsConjugacy h ∧ Induces h φ

end

/-! ## The obstruction group

It depends only on the sequence `o` of orbit counts, which carries the same information as det(I - tA). -/

/-- The missing periods. -/
abbrev Missing (o : ℕ → ℕ) := {m : ℕ // 0 < m ∧ o m = 0}

open Classical in
/-- s_k: exchanging two orbits of length `k` adds half a turn to the residue modulo m, for m = 2k, 4k, 8k, … -/
def halfTurns (k : ℕ) (m : ℕ) : ZMod m := if ∃ i, m = 2 ^ (i + 1) * k then (m / 2 : ℕ) else 0

/-- Ob: a residue modulo each missing period, up to the exchanges that are available. -/
abbrev Ob (o : ℕ → ℕ) :=
  (∀ m : Missing o, ZMod m.1) ⧸ AddSubgroup.closure {s | ∃ k, 2 ≤ o k ∧ s = fun m : Missing o => halfTurns k m.1}

/-- The class of a sequence of residues. Those at periods that are present are ignored. -/
def Ob.mk (o : ℕ → ℕ) (residues : ∀ m : ℕ, ZMod m) : Ob o := QuotientAddGroup.mk fun m => residues m.1

end
end ShiftConjugacy
