import HyperbolicNonsofic.Definitions
import Shared.Algebra.Fields.Defs

/-!
# The construction

The complex `X` of Section 3 and the group `E` of Section 4. Theorems 1.1 and 1.2 do not mention them; they are needed
only to read the statements about the explicit examples.

Indices start at 0. The paper's edge types 1, 2, 3 are `0, 1, 2 : Fin 3`, and its vertex types 12, 23, 31 are also
`0, 1, 2`. So the edges of types `i` and `i + 1` meet at a vertex of type `i`. Likewise `x 0` is the paper's `x₁`, and
`z 3` its `z₄`.
-/

noncomputable section

namespace HyperbolicNonsofic

open Finset

/-! ## A finite group (Section 3.1) -/

/-- The field with `q = 2¹⁶` elements. -/
abbrev K : Type := GaloisField 2 16

/-- The automorphism of `K` of order two. -/
def bar (t : K) : K := t ^ 2 ^ 8

theorem bar_add (s t : K) : bar (s + t) = bar s + bar t := add_pow_char_pow ..

/-- What a product adds to the extra coordinates. -/
def μ (x y : Fin 3 → K) : Fin 4 → K :=
  ![x 0 * bar (y 1), x 1 * bar (y 2), x 2 * bar (y 0), x 0 ^ 2 * bar (y 1)]

theorem μ_add_left (x x' y : Fin 3 → K) : μ (x + x') y = μ x y + μ x' y := by
  ext i; fin_cases i <;> simp [μ, add_pow_char, add_mul]

theorem μ_add_right (x y y' : Fin 3 → K) : μ x (y + y') = μ x y + μ x y' := by
  ext i; fin_cases i <;> simp [μ, bar_add, mul_add]

@[simp] theorem μ_zero_left (y : Fin 3 → K) : μ 0 y = 0 := by simpa using μ_add_left 0 0 y

@[simp] theorem μ_zero_right (x : Fin 3 → K) : μ x 0 = 0 := by simpa using μ_add_right x 0 0

/-- The group `G`. Its elements will be the triangles of the complex. -/
@[ext] structure G where
  x : Fin 3 → K
  z : Fin 4 → K

instance : Mul G := ⟨fun g h => ⟨g.x + h.x, g.z + h.z + μ g.x h.x⟩⟩
instance : One G := ⟨⟨0, 0⟩⟩
instance : Inv G := ⟨fun g => ⟨-g.x, -g.z - μ (-g.x) g.x⟩⟩

theorem G.mul_def (g h : G) : g * h = ⟨g.x + h.x, g.z + h.z + μ g.x h.x⟩ := rfl
theorem G.one_def : (1 : G) = ⟨0, 0⟩ := rfl
theorem G.inv_def (g : G) : g⁻¹ = ⟨-g.x, -g.z - μ (-g.x) g.x⟩ := rfl

instance : Group G where
  mul_assoc f g h := by ext1 <;> simp only [G.mul_def, μ_add_left, μ_add_right] <;> abel
  one_mul g := by simp [G.mul_def, G.one_def]
  mul_one g := by simp [G.mul_def, G.one_def]
  inv_mul_cancel g := by ext1 <;> simp only [G.mul_def, G.one_def, G.inv_def] <;> abel

/-- The element with `x i = t` and all other coordinates zero. -/
def u (i : Fin 3) (t : K) : G := ⟨Pi.single i t, 0⟩

/-- The paper's `U_i`. -/
def edgeGroup (i : Fin 3) : Subgroup G := Subgroup.closure (Set.range (u i))

/-- The paper's `U_ik`, where `k = i + 1`. -/
def vertexGroup (i : Fin 3) : Subgroup G := edgeGroup i ⊔ edgeGroup (i + 1)

/-! ## The coset complex (Section 3.2) -/

/-- A vertex is a coset of a vertex group. -/
structure Vertex where
  type : Fin 3
  coset : G ⧸ vertexGroup type

/-- An edge is a coset of an edge group. -/
structure Edge where
  type : Fin 3
  coset : G ⧸ edgeGroup type

/-- The vertex of type `i` of the triangle `g`. -/
def vertex (g : G) (i : Fin 3) : Vertex := ⟨i, g⟩

/-- The edge of type `i` of the triangle `g`. It runs from `vertex g (i - 1)` to `vertex g i`. -/
def edge (g : G) (i : Fin 3) : Edge := ⟨i, g⟩

theorem vertex_surjective : (Function.uncurry vertex).Surjective := by rintro ⟨i, ⟨g⟩⟩; exact ⟨(g, i), rfl⟩

instance : DecidableEq G := Classical.decEq _
instance : DecidableEq Vertex := Classical.decEq _
instance : Fintype G := .ofSurjective (Function.uncurry G.mk) fun g => ⟨(g.x, g.z), rfl⟩
instance : Fintype Vertex := .ofSurjective _ vertex_surjective

/-- The three vertices of the triangle `g`. -/
def triangle (g : G) : Finset Vertex := {vertex g 0, vertex g 1, vertex g 2}

/-- The complex `X`. -/
def X : AbstractSimplicialComplex Vertex where
  faces := {s | s.Nonempty ∧ ∃ g, s ⊆ triangle g}
  isRelLowerSet_faces := fun _ ⟨nonempty, g, hs⟩ => ⟨nonempty, fun _ ht nonempty => ⟨nonempty, g, ht.trans hs⟩⟩
  singleton_mem v := by
    obtain ⟨⟨g, i⟩, rfl⟩ := vertex_surjective v
    exact ⟨singleton_nonempty _, g, by fin_cases i <;> simp [triangle]⟩

/-! ## The central extension (Section 4)

It depends on two choices, a set `I` that contains half of `K` and a spanning tree `T` of `X`. -/

def IsHalf (I : Finset K) : Prop := #I = 2 ^ 15

def IsSpanningTree (T : SimpleGraph Vertex) : Prop := T ≤ X.skeleton ∧ T.IsTree

/-- A triangle is lit if its coordinates `x 0`, `x 1` and `x 2` all lie in `I`. -/
def φ (I : Finset K) (g : G) : ZMod 2 := if ∀ i, g.x i ∈ I then 1 else 0

/-- The same function as a simplicial cochain, which takes a triangle as a set of three vertices. -/
def cochain (I : Finset K) (t : Finset Vertex) : ZMod 2 := if ∃ g, t = triangle g ∧ φ I g = 1 then 1 else 0

open FreeGroup (of)

/-- The relators of the usual presentation of `π₁(X)`. -/
inductive Λ.Relator (T : SimpleGraph Vertex) : FreeGroup Edge → Prop
  | tree (g i) : T.Adj (vertex g (i - 1)) (vertex g i) → Relator T (of (edge g i))
  | triangle (g) : Relator T (of (edge g 0) * of (edge g 1) * of (edge g 2))

/-- The fundamental group of `X`, when `T` is a spanning tree. -/
abbrev Λ (T : SimpleGraph Vertex) : Type := PresentedGroup {r | Λ.Relator T r}

/-- The generators of `E`. -/
inductive E.Generator
  | γ (e : Edge)
  | ζ

open E.Generator in
/-- The relators of `E`. -/
inductive E.Relator (I : Finset K) (T : SimpleGraph Vertex) : FreeGroup E.Generator → Prop
  | tree (g i) : T.Adj (vertex g (i - 1)) (vertex g i) → Relator I T (of (γ (edge g i)))
  | involution : Relator I T (of ζ ^ 2)
  | central (e) : Relator I T (of ζ * of (γ e) / (of (γ e) * of ζ))
  | triangle (g) : Relator I T (of (γ (edge g 0)) * of (γ (edge g 1)) * of (γ (edge g 2)) / of ζ ^ (φ I g).val)

/-- The group `E` of Definition 4.1. -/
abbrev E (I : Finset K) (T : SimpleGraph Vertex) : Type := PresentedGroup {r | E.Relator I T r}

/-- The central element `ζ` of `E`. -/
def ζ (I : Finset K) (T : SimpleGraph Vertex) : E I T := .of .ζ

end HyperbolicNonsofic
