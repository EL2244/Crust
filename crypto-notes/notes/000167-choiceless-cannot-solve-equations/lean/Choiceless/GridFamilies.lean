import Choiceless.Grid.Chains
import Choiceless.Model.Structures
/-!
# The group and grid families

Sections 5.3 and 5.4. The labels on the faces enlarge the group of translations to a group `H` in which the translation
by the boundary of a face is a commutator. The lower bound holds for every family of structures on which `H` acts as it
does on the systems `𝔏_c`, and in which a change of `c` at a vertex is felt only at that vertex.
-/
namespace Choiceless
open scoped commutatorElement
noncomputable section

variable {p m : ℕ}

/-- The triple `(a, b, φ)` stands for the permutation `(r, z) ↦ (r + b, z + φ + ∂(a r))`, where `a r` is the
componentwise product. -/
@[ext] structure H (p m : ℕ) where
  (a b : C₂ p m)
  φ : C₁ p m

namespace H

instance : Mul (H p m) := ⟨fun g h => ⟨g.a + h.a, g.b + h.b, g.φ + h.φ + ∂₂ (g.a * h.b)⟩⟩
instance : One (H p m) := ⟨⟨0, 0, 0⟩⟩
instance : Inv (H p m) := ⟨fun g => ⟨-g.a, -g.b, ∂₂ (g.a * g.b) - g.φ⟩⟩

theorem mul_def (g h : H p m) : g * h = ⟨g.a + h.a, g.b + h.b, g.φ + h.φ + ∂₂ (g.a * h.b)⟩ := rfl
theorem one_def : (1 : H p m) = ⟨0, 0, 0⟩ := rfl
theorem inv_def (g : H p m) : g⁻¹ = ⟨-g.a, -g.b, ∂₂ (g.a * g.b) - g.φ⟩ := rfl

instance : Group (H p m) where
  mul_assoc f g h := by
    simp only [mul_def, add_mul, mul_add, map_add, mk.injEq]
    exact ⟨add_assoc .., add_assoc .., by abel⟩
  one_mul g := by simp [mul_def, one_def]
  mul_one g := by simp [mul_def, one_def]
  inv_mul_cancel g := by simp [mul_def, one_def, inv_def]

end H

/-! Three homomorphisms from chains into `H`. An `AddChar` is a map that turns sums into products. -/

/-- The *translation* by `φ` adds `φ` to the values on the edges. -/
def T : AddChar (C₁ p m) (H p m) := ⟨fun φ => ⟨0, 0, φ⟩, rfl, by simp [H.mul_def]⟩

/-- `U a` translates the copy with labels `r` by `∂(a r)`. -/
def U : AddChar (C₂ p m) (H p m) := ⟨fun a => ⟨a, 0, 0⟩, rfl, by simp [H.mul_def]⟩

/-- `V b` adds `b` to the labels. -/
def V : AddChar (C₂ p m) (H p m) := ⟨fun b => ⟨0, b, 0⟩, rfl, by simp [H.mul_def]⟩

/-- Translations lie in the center. -/
theorem T_central (φ : C₁ p m) (g : H p m) : T φ * g = g * T φ := by simp [T, H.mul_def, add_comm]

/-- **Equation 5.4.** Every commutator is the translation by a boundary. -/
theorem H.commutator (g h : H p m) : ⁅g, h⁆ = T (∂₂ (g.a * h.b - h.a * g.b)) := by
  rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  simp only [T, AddChar.coe_mk, H.mul_def, zero_add, zero_mul, map_zero, map_sub, H.mk.injEq]
  exact ⟨add_comm .., add_comm .., by abel⟩

/-- **The commutator of `U a` and `V b` is the translation by `∂(a b)`.** For `p = 2` the product `a b` is the
intersection of two sets of faces. -/
theorem commutator_U_V (a b : C₂ p m) : ⁅U a, V b⁆ = T (∂₂ (a * b)) := by simp [H.commutator, U, V]

/-- The subgroup `G` of the triples in which `φ` is a cycle. It acts by automorphisms. -/
def G (p m : ℕ) : Subgroup (H p m) where
  carrier := {g | ∂₁ g.φ = 0}
  one_mem' := map_zero ∂₁
  mul_mem' {g h} (hg : _ = _) (hh : _ = _) := by simp [H.mul_def, hg, hh]
  inv_mem' {g} (hg : _ = _) := by simp [H.inv_def, hg]

theorem mem_G {g : H p m} : g ∈ G p m ↔ ∂₁ g.φ = 0 := Iff.rfl

/-- What we use of a union of sets `A_σ`. The group acts on it, each atom sits at a cell that lies in an edge, and a
translation fixes an atom exactly when it vanishes on the edges that contain this cell. -/
class GridAtoms (p m : outParam ℕ) (A : Type) extends MulAction (H p m) A where
  cell : A → Finset (Vertex m)
  exists_edge : ∀ x, ∃ e : Edge m, cell x ⊆ e.vertices
  translation_fixes : ∀ (φ : C₁ p m) (x : A), T φ • x = x ↔ ∀ e : Edge m, cell x ⊆ e.vertices → φ e = 0

export GridAtoms (cell)

/-- **Definition 5.4.** A *grid family* has a structure with universe `A` for each 0-chain `c`. -/
structure GridFamily (p m : ℕ) (τ : Vocabulary) (A : Type) [GridAtoms p m A] where
  rel : C₀ p m → ∀ {j}, τ.Relations j → (Fin j → A) → Prop
  /-- The triple `(a, b, φ)` is an isomorphism from the structure for `c` to the structure for `c + ∂φ`. -/
  equivariance : ∀ (g : H p m) c {j} (R : τ.Relations j) x, rel (c + ∂₁ g.φ) R (fun i => g • x i) ↔ rel c R x
  /-- Changing `c` at `v` does not affect the atoms away from `v`. -/
  locality : ∀ c c' v, (∀ u ≠ v, c u = c' u) →
    ∀ {j} (R : τ.Relations j) x, (∀ i, v ∉ cell (x i)) → (rel c R x ↔ rel c' R x)

variable {τ : Vocabulary} [τ.IsRelational] {A : Type} [Fintype A] [GridAtoms p m A]

/-- The structure `𝔄_c`. -/
abbrev GridFamily.member (F : GridFamily p m τ A) (c : C₀ p m) : FinStructure τ :=
  { Elem := A, interpretation.RelMap := F.rel c }

/-- The group `G` acts by automorphisms on every member of a grid family. -/
def GridFamily.automorphism (F : GridFamily p m τ A) (c : C₀ p m) (g : G p m) : (F.member c).Aut :=
  Iso.ofEquiv (MulAction.toPerm g) fun R x => by
    have h := F.equivariance g c R x
    rwa [mem_G.1 g.2, add_zero] at h

end
end Choiceless
