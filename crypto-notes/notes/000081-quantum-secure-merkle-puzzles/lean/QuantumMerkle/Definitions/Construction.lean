import QuantumMerkle.Definitions.Protocols

/-!
# The puzzle and the protocol (Sections 3.2 and 3.3)

Everything about the tree is defined for a subtree of any height `h`, whose leaves are numbered from `0` to `2 ^ h - 1`.
The whole tree has height `depth ℓ`.
-/

noncomputable section
namespace QuantumMerkle
open Cryptography

/-! ## The parameters (3.1)

A label has `ℓ` bits, and a list has length `m = 2 ^ ℓ`. -/

/-- The depth `d` of the tree. -/
def depth (ℓ : ℕ) : ℕ := ⌈Real.logb (3 / 2) (ℓ / 2)⌉₊

/-- The number `k` of its leaves. -/
abbrev leaves (ℓ : ℕ) : ℕ := 2 ^ depth ℓ

/-- The length `λ` of an entry, a tag or a key. -/
def entryBits (ℓ : ℕ) : ℕ := (leaves ℓ + depth ℓ - 1) * ℓ

/-- The values `Σ` of the oracle. -/
abbrev Entry (ℓ : ℕ) : Type := Str (entryBits ℓ)

/-- The two choices that the paper leaves open: a field of labels with `2 ^ ℓ` elements, and a way to read an entry as the
coefficients of affine functions `f₀, …, f_{d-1}`, where `f_h` has `2 ^ h` variables. -/
structure Setup (ℓ : ℕ) : Type 1 where
  Label : Type
  [field : Field Label]
  [fintype : Fintype Label]
  [decidableEq : DecidableEq Label]
  card_label : Fintype.card Label = 2 ^ ℓ
  coefficients : Entry ℓ ≃ ∀ h : Fin (depth ℓ), Label × (Fin (2 ^ h.val) → Label)

attribute [instance] Setup.field Setup.fintype Setup.decidableEq

/-! ## The tree -/

/-- Leaf number `j` of the left child (`side = false`) or of the right child, as a leaf of the parent. -/
def leafOf {h : ℕ} (side : Bool) (j : Fin (2 ^ h)) : Fin (2 ^ (h + 1)) :=
  ⟨if side then 2 ^ h + j else j, by have := j.2; split <;> omega⟩

/-- A target vector has a target at each internal node. -/
inductive Targets (Label : Type) : ℕ → Type
  | leaf : Targets Label 0
  | node {h : ℕ} (target : Label) (child : Bool → Targets Label h) : Targets Label (h + 1)

namespace Setup
variable {ℓ h : ℕ} (S : Setup ℓ)

/-- A position is a leaf and a place in the list at that leaf. -/
abbrev Position (h : ℕ) : Type := Fin (2 ^ h) × S.Label

/-- A table has an entry at every position. -/
abbrev Table (h : ℕ) : Type := S.Position h → Entry ℓ

/-- A tuple chooses a place at each leaf. -/
abbrev Tuple (h : ℕ) : Type := Fin (2 ^ h) → S.Label

/-- A tuple together with its entries: the paper's "partial table whose domain is a tuple". -/
abbrev Candidate (h : ℕ) : Type := Fin (2 ^ h) → S.Label × Entry ℓ

/-- The restriction `F|_z`. -/
def restrict (F : S.Table h) (z : S.Tuple h) : S.Candidate h := fun j => (z j, F (j, z j))

/-- The part of a table that lies below one child. -/
def below {α : Type} (side : Bool) (F : S.Position (h + 1) → α) : S.Position h → α := fun p => F (leafOf side p.1, p.2)

/-- The function `f_h` of the entry `σ`, evaluated at `z`. It is used only below the root. -/
def affine (σ : Entry ℓ) (z : S.Tuple h) : S.Label :=
  if lt : h < depth ℓ then (S.coefficients σ ⟨h, lt⟩).1 + ∑ j, (S.coefficients σ ⟨h, lt⟩).2 j * z j else 0

/-- The label of a tuple is the sum of the functions `f_h` of its entries, evaluated at the tuple (Definition 3.1(b)). -/
def label (C : S.Candidate h) : S.Label := ∑ j, S.affine (C j).2 fun j => (C j).1

/-- The one target vector for which a tuple is a solution: at each node, the sum of the labels of the two halves. -/
def targetsOf : {h : ℕ} → S.Candidate h → Targets S.Label h
  | 0, _ => .leaf
  | _ + 1, C => .node (S.label (C ∘ leafOf false) + S.label (C ∘ leafOf true)) fun side => targetsOf (C ∘ leafOf side)

open Classical in
/-- The list at the top of a subtree: the tuples that meet all its targets (Definition 3.1(c)). The elements of the list at
the root are the solutions. -/
def list (F : S.Table h) (s : Targets S.Label h) : Finset (S.Tuple h) := {z | S.targetsOf (S.restrict F z) = s}

/-- Some list of the subtree has more than `k m` elements. (A list at a leaf has exactly `m`.) -/
def Overflows : {h : ℕ} → S.Table h → Targets S.Label h → Prop
  | _, _, .leaf => False
  | _, F, .node a child =>
    leaves ℓ * 2 ^ ℓ < (S.list F (.node a child)).card ∨ ∃ side, Overflows (S.below side F) (child side)

/-! ## Construction 3.2 -/

/-- The domain of the oracle. The index `some i` names an inner puzzle, and `none` the outer one. -/
inductive Point
  | table (i p : S.Position (depth ℓ))
  | tag (i : Option (S.Position (depth ℓ))) (C : S.Candidate (depth ℓ))
  | key (i : Option (S.Position (depth ℓ))) (C : S.Candidate (depth ℓ))
  deriving DecidableEq, Fintype

/-- A puzzle is a target vector and a tag. -/
abbrev Puzzle : Type := Targets S.Label (depth ℓ) × Entry ℓ

section
variable (H : S.Point → Entry ℓ) (i : Option (S.Position (depth ℓ))) (F : S.Table (depth ℓ))

/-- `Make`, when it has chosen the tuple `z`. It returns a puzzle and its key. -/
def make (z : S.Tuple (depth ℓ)) : S.Puzzle × Entry ℓ :=
  ((S.targetsOf (S.restrict F z), H (.tag i (S.restrict F z))), H (.key i (S.restrict F z)))

open Classical in
/-- `Solve` returns the key of the only solution with the right tag, or aborts. -/
def solve (puzzle : S.Puzzle) : Option (Entry ℓ) :=
  if S.Overflows F puzzle.1 then none else
    match {z ∈ S.list F puzzle.1 | H (.tag i (S.restrict F z)) = puzzle.2}.toList with
    | [z] => some (H (.key i (S.restrict F z)))
    | _ => none

/-- The table of the inner puzzle `i`. -/
def innerTable (i : S.Position (depth ℓ)) : S.Table (depth ℓ) := fun p => H (.table i p)

/-- Alice makes a puzzle on each inner table. She sends the puzzles and keeps the table of their keys. -/
def alice (z : S.Position (depth ℓ) → S.Tuple (depth ℓ)) : (S.Position (depth ℓ) → S.Puzzle) × S.Table (depth ℓ) :=
  let made i := S.make H (some i) (S.innerTable H i) (z i)
  (fun i => (made i).1, fun i => (made i).2)

/-- Bob makes one puzzle on the table of keys, and reads each entry that he needs by solving one of Alice's puzzles. He sends
his puzzle and keeps its key. If a call to `Solve` aborts, he sends `none` and outputs a fresh string. -/
def bob (puzzles : S.Position (depth ℓ) → S.Puzzle) (z : S.Tuple (depth ℓ)) (fresh : Entry ℓ) : Option S.Puzzle × Entry ℓ :=
  let solved i := S.solve H (some i) (S.innerTable H i) (puzzles i)
  let made := S.make H none (fun i => (solved i).getD 0) z
  if ∃ j, solved (j, z j) = none then (none, fresh) else (some made.1, made.2)

end

/-- **Construction 3.2.** The tuples and the fresh string are uniform. In the end Alice solves Bob's puzzle on her table of
keys, and outputs zeros if that fails. -/
def protocol : Protocol S.Point (entryBits ℓ) (S.Position (depth ℓ) → S.Puzzle) (S.Table (depth ℓ)) (Option S.Puzzle) :=
  fun H =>
  { gen := law (S.alice H)
    encaps := fun puzzles => law fun coins : S.Tuple (depth ℓ) × Entry ℓ => S.bob H puzzles coins.1 coins.2
    decaps := fun keys reply => some ((reply.bind (S.solve H none keys)).getD 0) }

end Setup
end QuantumMerkle
