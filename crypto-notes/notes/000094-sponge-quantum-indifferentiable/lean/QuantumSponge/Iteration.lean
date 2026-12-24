import Shared.Quantum.Permutation.Definitions

/-! # Iterated constructions

The sponge and Merkle–Damgård are treated at once (Definition 11.1), and so are a random permutation and a random function.
Blocks are in `M`, states in `X`, their inner parts in `G`, and the inputs of the primitive in `Ω`. -/

noncomputable section
namespace QuantumSponge
open Shared.Quantum

/-- A construction that feeds a state and a block to the primitive, and takes the answer as its next state. -/
structure Iteration (M Ω X G : Type) : Type where
  iv : X
  input : X → M → Ω
  input_injective : ∀ s, (input s).Injective
  /-- The inner part of a state. What `setInner` leaves alone is the outer part. -/
  inner : X → G
  setInner : X → G → X
  inner_setInner : ∀ s g, inner (setInner s g) = g
  setInner_inner : ∀ s, setInner s (inner s) = s
  setInner_setInner : ∀ s g g', setInner (setInner s g) g' = setInner s g'
  /-- An input shows the inner part of the state from which it was made. -/
  innerOfInput : Ω → G
  innerOfInput_input : ∀ s m, innerOfInput (input s m) = inner s
  /-- The paths at which the whole state is output. They are never extended. The sponge has none. -/
  Terminal : List M → Prop
  not_terminal_nil : ¬Terminal []

/-- A random function or permutation from `Ω` to `X`. -/
structure Primitive (Φ Z Ω X : Type) : Type extends IdealOracle Φ Z X (Ω × X) where
  /-- A query point is an input, for a forward query, or an output, for an inverse query. -/
  point : Z → Ω ⊕ X
  forward : Ω → Z
  point_forward : ∀ x, point (forward x) = .inl x
  /-- An input, as the answer to an inverse query. -/
  back : Ω → X
  entry_forward : ∀ {z x}, point z = .inl x → ∀ a, entry z a = (x, a)
  entry_inverse : ∀ {z w}, point z = .inr w → ∀ a e, e = entry z a ↔ e.2 = w ∧ back e.1 = a
  /-- An entry with a new input and a new output can be added to any database. -/
  exists_extension : ∀ {J x w}, toIdealOracle.IsDatabase J → (∀ e ∈ J, e.1 ≠ x ∧ e.2 ≠ w) →
    ∃ φ, toIdealOracle.Contains φ J ∧ Has φ (x, w)

/-- A construction, its primitive, and the finite tree of paths on which it is evaluated. -/
structure Setting (Φ Z M Ω X G : Type) : Type extends Iteration M Ω X G where
  prim : Primitive Φ Z Ω X
  paths : Finset (List M)
  nil_notMem : [] ∉ paths
  parent_mem : ∀ {p m}, p ++ [m] ∈ paths → p = [] ∨ p ∈ paths
  parent_not_terminal : ∀ {p m}, p ++ [m] ∈ paths → ¬Terminal p
  /-- If there are inverse queries, no state is output whole, and a block is no longer than the outer part. -/
  of_inverse : ∀ {z w}, prim.point z = .inr w → (∀ p, ¬Terminal p) ∧ Nat.card M * Nat.card G ≤ Nat.card X

variable {Φ Z M Ω X G : Type}

def Primitive.eval (P : Primitive Φ Z Ω X) (φ : Φ) (x : Ω) : X := P.answer φ (P.forward x)

namespace Iteration
variable (C : Iteration M Ω X G)

/-- The state to which a path leads in the real world. -/
def walk (φ : Ω → X) (p : List M) : X := p.foldl (fun s m => φ (C.input s m)) C.iv

open Classical in
/-- The state of `p` in the ideal world, if the oracle has the value `y` there and the simulator has the inner part `g`.
The oracle's own inner part is used only at a terminal path. -/
def stateAt (p : List M) (y : X) (g : G) : X := if p = [] then C.iv else if C.Terminal p then y else C.setInner y g

end Iteration

namespace Setting
variable (S : Setting Φ Z M Ω X G)

open Classical in
/-- A table on the paths of the tree, continued by `blank`. -/
def extend {α : Type} (blank : α) (f : S.paths → α) (p : List M) : α := if h : p ∈ S.paths then f ⟨p, h⟩ else blank

/-- `γ` depends only on what is output along one path of at most `ℓ` blocks (Definition 7.1). -/
def ReadsPath {B : Type} (ℓ : ℕ) (γ : (List M → X) → B) : Prop :=
  ∃ p, p.length ≤ ℓ ∧ (p = [] ∨ p ∈ S.paths) ∧
    ∀ f f', (∀ p', p' <+: p → S.stateAt p' (f p') = S.stateAt p' (f' p')) → γ f = γ f'

end Setting

end QuantumSponge
