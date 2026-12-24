import LpnToLwe.Circuits.Building

/-!
# Readers

A reader is a redundant encoding of some bits, together with gates that multiply the whole encoding by any one of the
bits. Its size is what limits the modulus.
-/

noncomputable section
namespace LpnToLwe
open Complexity Finset

/-- **Definition 8.7.** A reader on the bits indexed by `B`. -/
structure Reader (R : Type) [CommRing R] (B : Type) [DecidableEq B] where
  Input : Type
  [fintype : Fintype Input]
  input : Input → (B → F2) → Prop
  gates : List (Gate (B → F2))
  isCircuit : IsCircuit ∅ (forms R (Set.range input)) gates
  /-- (Constant) The function 1 is a form in the input wires. -/
  constant : (fun _ => 1) ∈ forms R (Set.range input)
  /-- (Products) The product of a bit and an input wire is a form. -/
  products : ∀ i r, (fun y => 𝟙[y r = 1 ∧ input i y]) ∈ extend (forms R (Set.range input)) gates
  /-- (Writing) Overwriting a bit of known value is linear in the input wires. -/
  writing : ∀ i r β β', ∃ u ∈ forms R (Set.range input), ∀ y, y r = β → u y = 𝟙[input i (Function.update y r β')]

attribute [instance] Reader.fintype

variable {R B A : Type} [CommRing R] [AddCommGroup A]

/-- The number of wires. -/
def Reader.size [DecidableEq B] (ρ : Reader R B) : ℕ := Fintype.card ρ.Input + ρ.gates.length

/-- All gates have `h` checks and order `j`. -/
def Reader.Fits [DecidableEq B] (ρ : Reader R B) (h j : ℕ) : Prop := ∀ g ∈ ρ.gates, g.Fits h j

variable [Fintype B]

/-- The linear map `y ↦ ∑ yᵣ fᵣ`. -/
def linearMap (f : B → A) (y : B → F2) : A := ∑ r, (y r).val • f r

variable (R) in
/-- The forms in the wires `[f(y) = v]`, for the maps `f` of a list. -/
def linearForms {F : Type} (f : F → B → A) : Submodule R ((B → F2) → R) :=
  forms R (Set.range fun (p : F × A) y => linearMap (f p.1) y = p.2)

theorem known_linearMap {F : Type} (f : F → B → A) (i : F) : Known (linearForms R f) (linearMap (f i)) :=
  fun v => mem_forms ⟨(i, v), rfl⟩

variable (R B A) in
/-- A reader whose input wires are the conditions `f(y) = v`, for a list of linear maps `f` with values in `A`. For
`A = F₂^λ` these are the *parity readers* of Definition 10.1, and the matching reader has `A = F₃`. -/
structure LinearReader where
  Map : Type
  [fintype : Fintype Map]
  [nonempty : Nonempty Map]
  map : Map → B → A
  gates : List (Gate (B → F2))
  isCircuit : IsCircuit ∅ (linearForms R map) gates
  /-- The gates make each bit known together with each map. -/
  reads : ∀ f r, Known (extend (linearForms R map) gates) fun y => (linearMap (map f) y, y r)

attribute [instance] LinearReader.fintype LinearReader.nonempty

variable [DecidableEq B]

theorem linearMap_update (f : B → A) (y : B → F2) (r : B) (β : F2) :
    linearMap f (Function.update y r β) = linearMap f y + (β.val • f r - (y r).val • f r) := by
  rw [← sub_eq_iff_eq_add', linearMap, linearMap, ← sum_sub_distrib, sum_eq_single r] <;> simp +contextual

/-- (Constant) holds because `f(y)` has exactly one value, and (Writing) because flipping a bit adds a constant. -/
@[reducible] def LinearReader.toReader [Fintype A] (ρ : LinearReader R B A) : Reader R B where
  Input := ρ.Map × A
  input p y := linearMap (ρ.map p.1) y = p.2
  gates := ρ.gates
  isCircuit := ρ.isCircuit
  constant := (known_linearMap ρ.map (Classical.arbitrary _)).mem fun _ => 1
  products p r := (ρ.reads p.1 r).mem fun a => 𝟙[a.2 = 1 ∧ a.1 = p.2]
  writing p r β β' :=
    ⟨_, (known_linearMap ρ.map p.1).mem fun v => 𝟙[v + (β'.val • ρ.map p.1 r - β.val • ρ.map p.1 r) = p.2],
      fun y hy => by simp only [linearMap_update, hy]⟩

theorem LinearReader.card_map_le [Fintype A] (ρ : LinearReader R B A) : Fintype.card ρ.Map ≤ ρ.toReader.size :=
  (Fintype.card_le_of_injective _ (Prod.mk_left_injective (0 : A))).trans (Nat.le_add_right _ _)

end LpnToLwe
