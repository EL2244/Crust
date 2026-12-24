import PolynomialFactoring.Group.Tools
import PolynomialFactoring.Group.Lines

/-!
# Canonical bases (Lemma 11.6 and Corollary 11.7)

A type `tp(x/y)` of rank one may depend on only part of `y`. Join two conjugates of `y` if their copies of the type have
a large intersection. The connected component of `y` is that part.
-/

noncomputable section

namespace PolynomialFactoring.Coloring

open Classical Finset

variable {Ω A B C : Type} [Fintype Ω] [Coding Ω A] [Coding Ω B] [Coding Ω C] {M : Coloring Ω}

variable (M) in
/-- The copies of `tp(x/y)` over `y₁` and over `y₂` meet in a set of rank one. -/
def Overlap (x : A) (y y₁ y₂ : B) : Prop := ∃ x', M.Same (x, y) (x', y₁) ∧ M.Same (x, y) (x', y₂) ∧ M.rk x' (y₁, y₂) = 1

variable [M.Short 900 A] [M.Short 900 B] [M.Short 800 C] {x : A} {y y₀ y₁ y₂ : B}

@[invariant] theorem invariant_overlap (x : A) (y : B) : M.Invariant () fun p : B × B => M.Overlap x y p.1 p.2 := by
  unfold Overlap
  invariant

theorem Overlap.symm : M.Overlap x y y₁ y₂ → M.Overlap x y y₂ y₁ := fun ⟨x', h₁, h₂, one⟩ => ⟨x', h₂, h₁, by ranks⟩

/-- Two neighbors of a vertex that are independent over it are neighbors of each other. -/
theorem Overlap.triangle (deep : 2 * rounds Ω ≤ M.depth) (one : M.rk x y = 1) (h₁ : M.Overlap x y y₀ y₁)
    (h₂ : M.Overlap x y y₀ y₂) (independent : M.rk y₁ (y₀, y₂) = M.rk y₁ y₀) : M.Overlap x y y₁ y₂ := by
  obtain ⟨x₁, base₁, in₁, large₁⟩ := h₁
  obtain ⟨x₂, base₂, in₂, large₂⟩ := h₂
  obtain ⟨z, z₁, z₂, generic⟩ := M.mix deep (fun z => M.Same (x, y) (z, y₁)) (fun z => M.Same (x, y) (z, y₂))
    y₀ y₁ y₂ x₁ x₂ in₁ in₂ (base₁.symm.trans base₂) ⟨base₁.rk_eq ▸ one, large₁, large₂, independent⟩
  exact ⟨z, z₁, z₂, by ranks only [generic, z₁.rk_eq.symm.trans one]⟩

/-- A component has no larger rank than the set of neighbors of one vertex, because any two of its vertices have a
generic common neighbor. -/
theorem rk_le_of_connected (deep : 2 * rounds Ω ≤ M.depth) (one : M.rk x y = 1) (neighbor : M.Overlap x y y y₀)
    (largest : ∀ u v, M.Overlap x y u v → M.rk v u ≤ M.rk y₀ y)
    (path : Relation.ReflTransGen (M.Overlap x y) y y₂) : M.rk y₂ y ≤ M.rk y₀ y := by
  -- A generic common neighbor of `y` and one vertex of a path is also a neighbor of the next.
  have common : ∃ v, (M.Overlap x y y v ∧ M.Overlap x y y₂ v) ∧ M.rk y₀ y ≤ M.rk v (y, y₂) := by
    induction path with
    | refl => exact ⟨y₀, ⟨neighbor, neighbor⟩, by ranks only⟩
    | @tail y₁ y₂ _ step ih =>
      obtain ⟨v₀, both, large⟩ := ih
      obtain ⟨v, ⟨first, last⟩, generic⟩ :=
        M.exists_generic_with (fun v => M.Overlap x y y v ∧ M.Overlap x y y₁ v) (y, y₁) y₂ v₀ both
      rw [← generic] at large
      exact ⟨v, ⟨first, step.triangle deep one last (by ranks only [(largest _ _ last).trans large])⟩,
        large.trans (by ranks only)⟩
  obtain ⟨v, ⟨first, last⟩, large⟩ := common
  exact le_trans (by ranks only [(largest _ _ first).trans large]) (largest _ _ last.symm)

/-- All vertices look alike, so a neighbor of `y` of the largest rank bounds the neighbors of every vertex. -/
theorem exists_largest_neighbor (one : M.rk x y = 1) :
    ∃ y₀, M.Overlap x y y y₀ ∧ ∀ u v, M.Overlap x y u v → M.rk v u ≤ M.rk y₀ y := by
  have := Coding.finite Ω B
  have : Nonempty {v // M.Overlap x y y v} := ⟨y, x, .refl _, .refl _, by ranks⟩
  obtain ⟨⟨y₀, neighbor⟩, best⟩ := Finite.exists_max fun v : {v // M.Overlap x y y v} => M.rk v.val y
  refine ⟨y₀, neighbor, fun u v edge => ?_⟩
  have ⟨_, copy, _⟩ := edge
  obtain ⟨v', same⟩ := Same.extend (show M.Same u y by rearrange copy.symm) v
  rw [Same.rk_eq (show M.Same (v, u) (v', y) by rearrange same)]
  exact best ⟨v', ((invariant_overlap x y).eq_of_same same).mp edge⟩

section Component

variable {E : Type} [Coding Ω E] [M.Short 900 E] {component : B → E} {e : E} (map : M.InvariantMap () component)
  (members : ∀ {v}, component v = e ↔ Relation.ReflTransGen (M.Overlap x y) y v)

include map members

theorem determines_component {v : B} (path : Relation.ReflTransGen (M.Overlap x y) y v) : M.Determines v e :=
  members.2 path ▸ (by determined)

/-- The rank of `x` over the component `e` of `y` is still one. -/
theorem rk_component (deep : 2 * rounds Ω ≤ M.depth) (one : M.rk x y = 1) : M.rk x e = 1 := by
  -- A neighbor of the largest rank is independent from `y` over `e`,
  obtain ⟨y₀, neighbor, largest⟩ := exists_largest_neighbor one
  have small : M.rk y₀ e ≤ M.rk y₀ y := by
    obtain ⟨v, inside, generic⟩ := M.exists_generic_with (component · = e) e y y₀ (members.2 (.single neighbor))
    ranks only [generic, rk_le_of_connected deep one neighbor largest (members.1 inside)]
  have : M.Determines y₀ e := determines_component map members (.single neighbor)
  have ye : M.Determines y e := determines_component map members .refl
  -- and so it is independent over `e` from a copy `x'` of `x` that the two share.
  obtain ⟨x', same, same₀, large⟩ := neighbor
  rw [(ye.same same).rk_eq]
  ranks only [small, large, same.rk_eq.symm.trans one, same₀.rk_eq.symm.trans one]

/-- Any parameter `z` that confines `x` as `y` does determines the component `e` of `y`. -/
theorem determines_component_of_rk {z : C} (one : M.rk x y = 1) (xz : M.rk x z = 1) (xyz : M.rk x (y, z) = 1) :
    M.Determines z e := by
  -- A copy `y'` of `y` that is independent from it over `z` is a neighbor,
  obtain ⟨y', same, generic⟩ := M.exists_generic y (x, z) y
  rw [same.rk_eq] at generic
  have xy'z : M.rk x (y', z) = 1 := (Same.rk_eq (show M.Same (x, y', z) (x, y, z) by rearrange same.symm)).trans xyz
  have neighbor : M.Overlap x y y y' := ⟨x, .refl _, by rearrange same, by ranks [(y, y', z)]⟩
  -- and both determine `e`.
  have : M.Determines y e := determines_component map members .refl
  have : M.Determines y' e := determines_component map members (.single neighbor)
  ranks [(y, y', z)]

end Component

/-- **Lemma 11.6.** A type of rank one has a least parameter over which it still has rank one. -/
theorem exists_canonicalBase (deep : 2 * rounds Ω ≤ M.depth) (one : M.rk x y = 1) :
    ∃ (E : Type) (_ : Coding Ω E) (_ : M.Short 900 E) (e : E), M.Determines y e ∧ M.rk x e = 1 ∧
      ∀ (C : Type) [Coding Ω C] [M.Short 800 C] (z : C), M.rk x z = 1 → M.rk x (y, z) = 1 → M.Determines z e := by
  obtain ⟨E, coding, short, component, -, map, connected⟩ :=
    M.exists_components 900 (M.Overlap x y) Overlap.symm (invariant_overlap x y)
  have members {v : B} : component v = component y ↔ Relation.ReflTransGen (M.Overlap x y) y v :=
    eq_comm.trans connected
  exact ⟨E, coding, short, component y, by determined, rk_component map members deep one,
    fun _ _ _ _ => determines_component_of_rk map members one⟩

/-- **Corollary 11.7.** Three lines that are coplanar in pairs, but do not lie in one plane, meet in a point. -/
theorem meet_of_third_line (deep : 2 * rounds Ω ≤ M.depth) (x : A) (y : B) (z : C)
    (lines : M.rank x = 2 ∧ M.rank y = 2 ∧ M.rank z = 2) (plane : M.rank (y, z) = 3)
    (xy : M.rk x y = 1) (xz : M.rk x z = 1) (xyz : M.rk x (y, z) = 1) : M.Meet x y := by
  obtain ⟨E, coding, short, e, ye, xe, least⟩ := exists_canonicalBase deep xy
  have ze := least C z xz xyz
  exact ⟨E, coding, short, e, by ranks only [lines, plane, xe], by ranks only [lines, plane, xe], ye⟩

end PolynomialFactoring.Coloring
