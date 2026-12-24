import Mathlib

/-!
# Definitions

A bit is an element of the field with two elements, so addition is XOR and multiplication is AND.
-/

namespace SumsOfProducts

/-- The field with two elements. -/
scoped notation "𝔽₂" => ZMod 2

/-- The Boolean functions of the variables `X`. -/
abbrev BoolFun (X : Type) := (X → 𝔽₂) → 𝔽₂

variable {X : Type}

/-! ## Sums of products -/

/-- The function `h` does not depend on the variables in `B`. -/
abbrev Ignores (h : BoolFun X) (B : Set X) : Prop := DependsOn h Bᶜ

/-- No variable lies in two of the blocks. A variable may lie in none. -/
abbrev DisjointBlocks {T : ℕ} (B : Fin T → Set X) : Prop := Pairwise fun i i' => Disjoint (B i) (B i')

/-- The function `f` is a sum of at most `2 ^ Λ` products, in each of which the factor `i` ignores the block `B i`. -/
def IsSumOnBlocks {T : ℕ} (B : Fin T → Set X) (Λ : ℝ) (f : BoolFun X) : Prop :=
  ∃ (N : ℕ) (h : Fin N → Fin T → BoolFun X),
    N ≤ (2 : ℝ) ^ Λ ∧ (∀ j i, Ignores (h j i) (B i)) ∧ ∀ x, f x = ∑ j, ∏ i, h j i x

/-- Definition 1.1. A `(T, Λ)`-sum of products is such a sum for every choice of `T` disjoint blocks. -/
def IsSumOfProducts (T : ℕ) (Λ : ℝ) (f : BoolFun X) : Prop :=
  ∀ B : Fin T → Set X, DisjointBlocks B → IsSumOnBlocks B Λ f

/-- A sum of products with no cancellation: at each input, at most one of the products is 1. -/
def IsDisjointSumOnBlocks {T : ℕ} (B : Fin T → Set X) (Λ : ℝ) (f : BoolFun X) : Prop :=
  ∃ (N : ℕ) (h : Fin N → Fin T → BoolFun X),
    N ≤ (2 : ℝ) ^ Λ ∧ (∀ j i, Ignores (h j i) (B i)) ∧ (∀ x, f x = ∑ j, ∏ i, h j i x) ∧
    ∀ x j j', ∏ i, h j i x = 1 → ∏ i, h j' i x = 1 → j = j'

/-! ## Depth -/

/-- A formula whose gates are arbitrary functions of two bits. -/
inductive Formula (X : Type)
  | var (i : X)
  | const (b : 𝔽₂)
  | gate (op : 𝔽₂ → 𝔽₂ → 𝔽₂) (φ ψ : Formula X)

def Formula.eval : Formula X → BoolFun X
  | var i, x => x i
  | const b, _ => b
  | gate op φ ψ, x => op (φ.eval x) (ψ.eval x)

def Formula.depth : Formula X → ℕ
  | var _ | const _ => 0
  | gate _ φ ψ => max φ.depth ψ.depth + 1

/-- A formula of depth at most `D` computes `f`. -/
def HasDepth (f : BoolFun X) (D : ℝ) : Prop :=
  ∃ φ : Formula X, φ.depth ≤ D ∧ φ.eval = f

/-! ## Protocols -/

/-- A deterministic protocol for the players `P`, where the player `a` sees an element of `View a`. At an inner node one
player announces a bit that depends on nothing but that player's view, and everyone goes to the child that the bit
names. The answer is written on the leaf. -/
inductive Protocol {P : Type} (View : P → Type)
  | answer (b : 𝔽₂)
  | announce (a : P) (bit : View a → 𝔽₂) (next : 𝔽₂ → Protocol View)

def Protocol.run {P : Type} {View : P → Type} (view : ∀ a, View a) : Protocol View → 𝔽₂
  | answer b => b
  | announce a bit next => (next (bit (view a))).run view

/-- The largest number of bits announced on a path from the root. -/
def Protocol.cost {P : Type} {View : P → Type} : Protocol View → ℕ
  | answer _ => 0
  | announce _ _ next => max (next 0).cost (next 1).cost + 1

/-- Players who see `view a x` on the input `x` can compute `f` by announcing at most `Λ` bits. -/
def HasProtocol {P : Type} {View : P → Type} (view : ∀ a, (X → 𝔽₂) → View a) (Λ : ℝ) (f : BoolFun X) : Prop :=
  ∃ π : Protocol View, π.cost ≤ Λ ∧ ∀ x, π.run (fun a => view a x) = f x

/-- A player who has the block `B` on their forehead sees the rest of the input. -/
abbrev foreheadView (B : Set X) (x : X → 𝔽₂) : ↥Bᶜ → 𝔽₂ := Bᶜ.domRestrict x

/-! ## Layered functions and branching programs -/

/-- The bits of the input, as functions of the input. -/
def inputBits (X : Type) : Set (BoolFun X) := Set.range fun i x => x i

/-- The affine functions of the members of `S`: their sums, with or without the constant 1. -/
def affine {Ω : Type} (S : Set (Ω → 𝔽₂)) : Submodule 𝔽₂ (Ω → 𝔽₂) := Submodule.span 𝔽₂ (insert 1 S)

/-- The function `g` is an arbitrary function of `K` arguments, which are affine functions of the members of `S`. -/
def IsGateOn {Ω : Type} (K : ℕ) (S : Set (Ω → 𝔽₂)) (g : Ω → 𝔽₂) : Prop :=
  ∃ (φ : BoolFun (Fin K)) (arg : Fin K → Ω → 𝔽₂), (∀ k, arg k ∈ affine S) ∧ ∀ x, g x = φ fun k => arg k x

/-- The set `S` consists of the input bits and of `r` layers, each of at most `B` gates on everything below it. -/
inductive HasLayers (B K : ℕ) : (r : ℕ) → (S : Set (BoolFun X)) → Prop
  | inputs : HasLayers B K 0 (inputBits X)
  | layer {r S} (gates : Finset (BoolFun X)) :
    HasLayers B K r S → gates.card ≤ B → (∀ g ∈ gates, IsGateOn K S g) → HasLayers B K (r + 1) (S ∪ gates)

/-- Definition 6.1. The function `f` is computed by `r` layers of `B` gates with `K` arguments. Sums are free. -/
def IsLayered (r B K : ℕ) (f : BoolFun X) : Prop :=
  ∃ S, HasLayers B K r S ∧ f ∈ affine S

/-- The sum, over all increasing paths from `0` to a node, of the product of the labels along the path. -/
def pathSum {R : Type} [CommRing R] (label : ℕ → ℕ → R) : ℕ → R
  | 0 => 1
  | v + 1 => ∑ u : Fin (v + 1), pathSum label u * label u (v + 1)

/-- Definition 6.2. An algebraic branching program with the nodes `0, …, S` and affine labels computes `f`. -/
def HasBranchingProgram (S : ℕ) (f : BoolFun X) : Prop :=
  ∃ label : ℕ → ℕ → BoolFun X, (∀ u v, label u v ∈ affine (inputBits X)) ∧ pathSum label S = f

/-! ## Two functions of two blocks -/

/-- The two halves of an input that consists of two strings of `m` bits. -/
def halves (m : ℕ) (b : Fin 2) : Set (Fin 2 × Fin m) := {i | i.1 = b}

/-- The test whether the two strings are equal. -/
def equality (m : ℕ) : BoolFun (Fin 2 × Fin m) := fun x => if ∀ i, x (0, i) = x (1, i) then 1 else 0

/-- The inner product of the two strings. -/
def innerProduct (m : ℕ) : BoolFun (Fin 2 × Fin m) := fun x => ∑ i, x (0, i) * x (1, i)

end SumsOfProducts
