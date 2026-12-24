import Mathlib
import Shared.Complexity.Definitions.PolyTime
/-!
# Choiceless polynomial time

The definitions of Section 4 of the paper: the abstract state machines of Blass, Gurevich and Shelah, with the
cardinality function. They are followed by the two kinds of input in the introduction, linear systems and colored
structures.
-/
namespace Choiceless
open FirstOrder
open scoped Classical Matrix
noncomputable section

/-! ## Finite structures -/

/-- A vocabulary is a first-order language. -/
abbrev Vocabulary := FirstOrder.Language.{0, 0}

/-- A finite set with an interpretation of the symbols. -/
structure FinStructure (τ : Vocabulary) where
  Elem : Type
  [fintype : Fintype Elem]
  [interpretation : τ.Structure Elem]

attribute [instance] FinStructure.fintype FinStructure.interpretation

variable {τ δ : Vocabulary} {A : Type}

def FinStructure.size (𝔄 : FinStructure τ) : ℕ := Fintype.card 𝔄.Elem

/-- The relation `R` holds of the tuple `x` in `𝔄`. -/
abbrev FinStructure.rel (𝔄 : FinStructure τ) {j : ℕ} (R : τ.Relations j) (x : Fin j → 𝔄.Elem) : Prop :=
  Language.Structure.RelMap R x

/-- The isomorphisms from `𝔄` to `𝔅`. -/
abbrev Iso (𝔄 𝔅 : FinStructure τ) := 𝔄.Elem ≃[τ] 𝔅.Elem

def ClosedUnderIso (K : Set (FinStructure τ)) : Prop := ∀ 𝔄 𝔅, Iso 𝔄 𝔅 → 𝔄 ∈ K → 𝔅 ∈ K

/-! ## Objects -/

/-- The *objects* over `A`: the atoms `A`, and all finite sets of objects. Mathlib builds them as nested lists, in
which order and repetition are ignored. The statement `ObjectsAreSets` says what `atom`, `set` and `elems` do, so their
definitions can be skipped. -/
def HF (A : Type) := Finsets A

namespace HF

instance : DecidableEq (HF A) := Classical.decEq _

/-- The object that a nested list stands for. -/
def ofLists (l : Lists A) : HF A := ⟦l⟧

def atom (a : A) : HF A := ofLists (.atom a)

def set (s : Finset (HF A)) : HF A := ofLists (.ofList (s.toList.map fun x : HF A => Quotient.out x))

/-- The elements of an object. An atom has none. -/
def elems (x : HF A) : Finset (HF A) := ((Quotient.out x).toList.map ofLists).toFinset

/-- Natural numbers are von Neumann ordinals. -/
def num : ℕ → HF A
  | 0 => set ∅
  | n + 1 => set (insert (num n) (num n).elems)

instance : Zero (HF A) := ⟨num 0⟩
instance : One (HF A) := ⟨num 1⟩

/-- False is 0 and true is 1. -/
def truth (P : Prop) : HF A := if P then 1 else 0

def IsTransitive (D : Set (HF A)) : Prop := ∀ y ∈ D, ∀ x ∈ y.elems, x ∈ D

/-- The transitive closure of `Y`: the smallest transitive set that includes it. -/
def tc (Y : Set (HF A)) : Set (HF A) := {x | ∀ D, IsTransitive D → Y ⊆ D → x ∈ D}

end HF

/-! ## Programs

A program uses the relation symbols of its input vocabulary `τ`, which is relational in all the lower bounds. Its memory
is given by the function symbols of a second vocabulary `δ`, which are called *dynamic*. -/

/-- The static function symbols, by number of arguments. -/
inductive Static (τ : Vocabulary) : ℕ → Type
  | zero : Static τ 0
  | one : Static τ 0
  | atoms : Static τ 0
  | pair : Static τ 2
  | union : Static τ 1
  | theUnique : Static τ 1
  | card : Static τ 1
  | eq : Static τ 2
  | mem : Static τ 2
  | rel {j} (R : τ.Relations j) : Static τ j
  | not : Static τ 1
  | and : Static τ 2
  | or : Static τ 2

/-- Terms in `n` variables. A binder adds a new variable number 0, and `comprehension body range guard` is
`{body : v₀ ∈ range : guard}`. -/
inductive Term (τ δ : Vocabulary) : ℕ → Type
  | var {n} (v : Fin n) : Term τ δ n
  | static {n j} (F : Static τ j) (args : Fin j → Term τ δ n) : Term τ δ n
  | dynamic {n j} (F : δ.Functions j) (args : Fin j → Term τ δ n) : Term τ δ n
  | comprehension {n} (body : Term τ δ (n + 1)) (range : Term τ δ n) (guard : Term τ δ (n + 1)) : Term τ δ n

/-- Rules in `n` variables. Two rules are executed in parallel by a `forAll` over `{0, 1}` and a conditional. Any term
may be a guard, which only enlarges the set of programs. -/
inductive Rule (τ δ : Vocabulary) : ℕ → Type
  | skip {n} : Rule τ δ n
  | assign {n j} (F : δ.Functions j) (args : Fin j → Term τ δ n) (value : Term τ δ n) : Rule τ δ n
  | ifThenElse {n} (guard : Term τ δ n) (yes no : Rule τ δ n) : Rule τ δ n
  | forAll {n} (range : Term τ δ n) (body : Rule τ δ (n + 1)) : Rule τ δ n

/-- A program has finitely many dynamic function symbols, among them the nullary symbols `halt` and `output`, and a rule
without free variables. The rule describes one step and is executed repeatedly. -/
structure Program (τ : Vocabulary) where
  dynamic : Vocabulary
  [finite : Finite dynamic.Symbols]
  (halt output : dynamic.Constants)
  rule : Rule τ dynamic 0

/-- A place in memory: a dynamic symbol and its arguments. -/
structure Location (δ : Vocabulary) (A : Type) where
  {arity : ℕ}
  symbol : δ.Functions arity
  args : Fin arity → HF A

/-- A state interprets the dynamic symbols. -/
abbrev State (δ : Vocabulary) (A : Type) := Location δ A → HF A

/-- The function that a static symbol denotes. -/
def Static.apply (𝔄 : FinStructure τ) : {j : ℕ} → Static τ j → (Fin j → HF 𝔄.Elem) → HF 𝔄.Elem
  | _, zero, _ => 0
  | _, one, _ => 1
  | _, atoms, _ => .set (Finset.univ.image .atom)
  | _, pair, x => .set {x 0, x 1}
  | _, union, x => .set ((x 0).elems.biUnion HF.elems)
  | _, theUnique, x => if h : ∃ w, (x 0).elems = {w} then h.choose else 0
  | _, card, x => .num (x 0).elems.card
  | _, eq, x => .truth (x 0 = x 1)
  | _, mem, x => .truth (x 0 ∈ (x 1).elems)
  | _, rel R, x => .truth (∃ a, x = HF.atom ∘ a ∧ 𝔄.rel R a)
  | _, not, x => .truth (x 0 = 0)
  | _, and, x => .truth (x 0 = 1 ∧ x 1 = 1)
  | _, or, x => .truth ((∀ i, x i = 0 ∨ x i = 1) ∧ (x 0 = 1 ∨ x 1 = 1))

/-- The value of a term on the input `𝔄` in the state `S`, under the assignment `α`. -/
def Term.value (𝔄 : FinStructure τ) (S : State δ 𝔄.Elem) : {n : ℕ} → Term τ δ n → (Fin n → HF 𝔄.Elem) → HF 𝔄.Elem
  | _, var v, α => α v
  | _, static F args, α => F.apply 𝔄 fun i => (args i).value 𝔄 S α
  | _, dynamic F args, α => S ⟨F, fun i => (args i).value 𝔄 S α⟩
  | _, comprehension body range guard, α =>
    .set (((range.value 𝔄 S α).elems.filter fun x => guard.value 𝔄 S (Fin.cons x α) = 1).image
      fun x => body.value 𝔄 S (Fin.cons x α))

/-- The updates that a rule produces. An update is a location and its new value. -/
def Rule.updates (𝔄 : FinStructure τ) (S : State δ 𝔄.Elem) :
    {n : ℕ} → Rule τ δ n → (Fin n → HF 𝔄.Elem) → Set (Location δ 𝔄.Elem × HF 𝔄.Elem)
  | _, skip, _ => ∅
  | _, assign F args t, α => {(⟨F, fun i => (args i).value 𝔄 S α⟩, t.value 𝔄 S α)}
  | _, ifThenElse guard yes no, α => if guard.value 𝔄 S α = 1 then yes.updates 𝔄 S α else no.updates 𝔄 S α
  | _, forAll range body, α => ⋃ x ∈ (range.value 𝔄 S α).elems, body.updates 𝔄 S (Fin.cons x α)

/-- Two of the updates give different values to the same location. -/
def Clash (Δ : Set (Location δ A × HF A)) : Prop := ∃ l y y', (l, y) ∈ Δ ∧ (l, y') ∈ Δ ∧ y ≠ y'

/-- Carry out the updates `Δ`. If they clash, nothing changes. -/
def successor (S : State δ A) (Δ : Set (Location δ A × HF A)) : State δ A := fun l =>
  if h : ¬Clash Δ ∧ ∃ y, (l, y) ∈ Δ then h.2.choose else S l

/-! ## Runs and polynomial bounds -/

/-- The *critical* objects of a state: the atoms, 0, 1, and the nonzero values in memory with their arguments. -/
def critical (S : State δ A) : Set (HF A) :=
  Set.range HF.atom ∪ {0, 1} ∪ {x | ∃ l, S l ≠ 0 ∧ (x = S l ∨ ∃ i, x = l.args i)}

/-- **Definition 4.1.** The *active* objects: the critical objects and everything nested inside them. -/
def active (S : State δ A) : Set (HF A) := HF.tc (critical S)

namespace Program
variable (P : Program τ) (𝔄 : FinStructure τ)

/-- The reachable states. The sequence goes on after the program has halted. -/
def state : ℕ → State P.dynamic 𝔄.Elem
  | 0 => fun _ => 0
  | i + 1 => successor (state i) (P.rule.updates 𝔄 (state i) Fin.elim0)

/-- The nullary symbol `F` has the value 1 after `i` steps. -/
def IsTrue (F : P.dynamic.Constants) (i : ℕ) : Prop := P.state 𝔄 i ⟨F, Fin.elim0⟩ = 1

/-- The state after `i` steps belongs to the run: the program has not halted earlier. -/
def InRun (i : ℕ) : Prop := ∀ j < i, ¬P.IsTrue 𝔄 P.halt j

/-- The run has length `n`. -/
def HaltsAt (n : ℕ) : Prop := P.InRun 𝔄 n ∧ P.IsTrue 𝔄 P.halt n

def Accepts : Prop := ∃ n, P.HaltsAt 𝔄 n ∧ P.IsTrue 𝔄 P.output n

/-- The objects that are active in some state of the run. -/
def activeInRun : Set (HF 𝔄.Elem) := {x | ∃ i, P.InRun 𝔄 i ∧ x ∈ active (P.state 𝔄 i)}

/-- The run has length at most `b` and at most `b` active objects. -/
def HaltsWithin (b : ℕ) : Prop := (∃ n ≤ b, P.HaltsAt 𝔄 n) ∧ (P.activeInRun 𝔄).ncard ≤ b

end Program

/-- **Definition 4.2.** The class `K` is *definable in CPT*: some program halts within a polynomial bound on every
structure, and accepts exactly those in `K`. -/
def Definable (K : Set (FinStructure τ)) : Prop :=
  ∃ (P : Program τ) (q : Polynomial ℕ), ∀ 𝔄, P.HaltsWithin 𝔄 (q.eval 𝔄.size) ∧ (P.Accepts 𝔄 ↔ 𝔄 ∈ K)

/-! ## Capturing polynomial time

This is defined only for finite relational vocabularies. -/

section
variable [Finite τ.Symbols]

/-- A structure as a Turing machine's input: its size `n`, and the truth tables of its relations on `0, …, n - 1`. -/
abbrev Tables (τ : Vocabulary) := Σ n : ℕ, (R : Σ j, τ.Relations j) → (Fin R.1 → Fin n) → Bool

instance : Finite (Σ j, τ.Relations j) := Finite.sum_right (Σ j, τ.Functions j)

/-- To write the tables down, the symbols of each arity are numbered in some fixed way. -/
instance (j : ℕ) : Complexity.Coded (τ.Relations j) :=
  have := Finite.of_injective _ (sigma_mk_injective (β := τ.Relations) (i := j))
  .comap (Finite.equivFin (τ.Relations j)) (Equiv.injective _)

variable [τ.IsRelational]

abbrev Tables.toStructure (T : Tables τ) : FinStructure τ :=
  { Elem := Fin T.1, interpretation.RelMap := fun R x => T.2 ⟨_, R⟩ x = true }

/-- The class is closed under isomorphism, and a Turing machine decides it in polynomial time. -/
def PolyTimeProperty (K : Set (FinStructure τ)) : Prop :=
  ClosedUnderIso K ∧ Complexity.PolyDecidable {T : Tables τ | T.toStructure ∈ K}

/-- CPT *captures polynomial time on* `C`: every polynomial-time property agrees on `C` with a definable one. -/
def CapturesOn (C : Set (FinStructure τ)) : Prop :=
  ∀ K, PolyTimeProperty K → ∃ K', Definable K' ∧ ∀ 𝔄 ∈ C, (𝔄 ∈ K ↔ 𝔄 ∈ K')

end

/-! ## Linear systems -/

variable {p : ℕ}

/-- A system of linear equations modulo `p`. -/
structure LinearSystem (p : ℕ) where
  (Unknown Equation : Type)
  [unknowns : Fintype Unknown]
  [equations : Fintype Equation]
  coeff : Matrix Equation Unknown (ZMod p)
  rhs : Equation → ZMod p

attribute [instance] LinearSystem.unknowns LinearSystem.equations

def LinearSystem.Solvable (L : LinearSystem p) : Prop := ∃ X, L.coeff *ᵥ X = L.rhs

/-- A unary symbol for each right-hand side, and a binary symbol for each nonzero coefficient. -/
inductive LinearRel (p : ℕ) : ℕ → Type
  | rhs (γ : ZMod p) : LinearRel p 1
  | coeff (γ : {γ : ZMod p // γ ≠ 0}) : LinearRel p 2

/-- The vocabulary of linear systems. -/
def linear (p : ℕ) : Vocabulary := ⟨fun _ => Empty, LinearRel p⟩
deriving Language.IsRelational

instance [NeZero p] : Finite (linear p).Symbols :=
  .of_surjective (Sum.elim (fun γ => .inr ⟨1, .rhs γ⟩) fun γ => .inr ⟨2, .coeff γ⟩) <| by
    rintro (⟨_, ⟨⟩⟩ | ⟨_, γ | γ⟩); exacts [⟨.inl γ, rfl⟩, ⟨.inr γ, rfl⟩]

/-- A system as a structure. Its elements are the unknowns and the equations. -/
instance LinearSystem.interpretation (L : LinearSystem p) : (linear p).Structure (L.Unknown ⊕ L.Equation) where
  RelMap
    | .rhs γ, x => ∃ q, x 0 = .inr q ∧ L.rhs q = γ
    | .coeff γ, x => ∃ q u, x 0 = .inr q ∧ x 1 = .inl u ∧ L.coeff q u = γ

abbrev LinearSystem.toStructure (L : LinearSystem p) : FinStructure (linear p) := { Elem := L.Unknown ⊕ L.Equation }

/-- The class of solvable systems modulo `p`. -/
def solvableSystems (p : ℕ) : Set (FinStructure (linear p)) :=
  {𝔄 | ∃ L : LinearSystem p, L.Solvable ∧ Nonempty (Iso L.toStructure 𝔄)}

/-! ## Colored structures -/

/-- The vocabulary of colored graphs has a symbol for the edges and the symbol `≤`. -/
abbrev coloredGraph : Vocabulary := Language.graph.sum Language.order

instance : Finite coloredGraph.Symbols :=
  .of_surjective ![.inr ⟨2, .inl .adj⟩, .inr ⟨2, .inr .le⟩] <| by
    rintro (⟨_, ⟨⟨⟩⟩ | ⟨⟨⟩⟩⟩ | ⟨_, ⟨⟨⟩⟩ | ⟨⟨⟩⟩⟩); exacts [⟨0, rfl⟩, ⟨1, rfl⟩]

namespace FinStructure

def Adj (𝔄 : FinStructure coloredGraph) (x y : 𝔄.Elem) : Prop := 𝔄.rel (.inl Language.adj) ![x, y]

/-- The edges are undirected, and there are no loops. -/
def IsGraph (𝔄 : FinStructure coloredGraph) : Prop := Std.Symm 𝔄.Adj ∧ Std.Irrefl 𝔄.Adj

-- `IsOrdered` says only that the vocabulary has the symbol `≤`.
variable [τ.IsOrdered] (𝔄 : FinStructure τ)

def Le (x y : 𝔄.Elem) : Prop := 𝔄.rel Language.leSymb ![x, y]

def colorClass (x : 𝔄.Elem) : Set 𝔄.Elem := {y | 𝔄.Le x y ∧ 𝔄.Le y x}

/-- `≤` is a total preorder, and each color class has at most `b` elements. -/
structure IsColored (b : ℕ) : Prop extends Std.Total 𝔄.Le, IsTrans 𝔄.Elem 𝔄.Le where
  small : ∀ x, (𝔄.colorClass x).ncard ≤ b

/-- The substructure induced on `s`. -/
abbrev induce [τ.IsRelational] (s : Set 𝔄.Elem) : FinStructure τ :=
  { Elem := (⟨s, isEmptyElim⟩ : τ.Substructure 𝔄.Elem), fintype := .ofFinite _ }

/-- The automorphism group. -/
abbrev Aut := Iso 𝔄 𝔄

/-- Automorphisms are multiplied by composing them. -/
instance [τ.Structure A] : Group (A ≃[τ] A) where
  mul := .comp
  one := .refl τ A
  inv := .symm
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel := Language.Equiv.symm_comp_self

end FinStructure

end
end Choiceless
