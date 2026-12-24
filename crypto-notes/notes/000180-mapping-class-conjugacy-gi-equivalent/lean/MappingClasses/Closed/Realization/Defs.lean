import Mathlib

/-!
# The standard presentation of an orbifold group

The fundamental group of an orbifold has two generators `aᵢ, bᵢ` for each handle, and one generator `xⱼ` for each hole,
that is, for each cone point or puncture. Its relations are `∏ xⱼ ∏ [aᵢ, bᵢ] = 1` and the orders of the cone points.

A *shape* gives the number of handles and the list of the holes. It does not give the orders, which we read from the
elements `xⱼ` themselves. At a puncture `orderOf` is `0`, so the relation there says nothing.
-/

noncomputable section

namespace MappingClasses

open scoped commutatorElement

namespace Orbifold

/-- The names of the standard generators. -/
inductive Letter
  | a (i : ℕ)
  | b (i : ℕ)
  | x (j : ℕ)
  deriving DecidableEq

/-- The number of handles, and the names of the holes. -/
structure Shape where
  genus : ℕ
  holes : List ℕ
  nodup : holes.Nodup

namespace Shape

variable {G : Type} [Group G] (σ : Shape) (S : Letter → G)

/-- The letters that are in use. -/
def letters : Set Letter := {l | match l with | .a i | .b i => i < σ.genus | .x j => j ∈ σ.holes}

@[simp] theorem a_mem {σ : Shape} {i : ℕ} : .a i ∈ σ.letters ↔ i < σ.genus := Iff.rfl
@[simp] theorem b_mem {σ : Shape} {i : ℕ} : .b i ∈ σ.letters ↔ i < σ.genus := Iff.rfl
@[simp] theorem x_mem {σ : Shape} {j : ℕ} : .x j ∈ σ.letters ↔ j ∈ σ.holes := Iff.rfl

/-- The word `∏ xⱼ ∏ [aᵢ, bᵢ]`. -/
def relator : G :=
  (σ.holes.map fun j => S (.x j)).prod * ((List.range σ.genus).map fun i => ⁅S (.a i), S (.b i)⁆).prod

/-- The elements `S` generate the group, and all their relations follow from the relator and the orders of the holes. -/
structure Presents : Prop where
  relator : σ.relator S = 1
  generates : Subgroup.closure (S '' σ.letters) = ⊤
  exists_hom : ∀ {H : Type} [Group H] (S' : Letter → H), σ.relator S' = 1 →
    (∀ j ∈ σ.holes, S' (.x j) ^ orderOf (S (.x j)) = 1) → ∃ f : G →* H, ∀ l ∈ σ.letters, f (S l) = S' l

/-- The presentation is that of a closed orbifold: every hole is a cone point, possibly of order `1`. -/
structure PresentsClosed : Prop extends σ.Presents S where
  finite : ∀ j ∈ σ.holes, IsOfFinOrder (S (.x j))

/-- The orbifold has negative Euler characteristic. -/
def IsHyperbolic : Prop := 2 < 2 * (σ.genus : ℚ) + (σ.holes.map fun j => 1 - 1 / (orderOf (S (.x j)) : ℚ)).sum

variable {σ S} {H : Type} [Group H]

theorem map_relator (f : G →* H) : f (σ.relator S) = σ.relator fun l => f (S l) := by
  simp [relator, map_list_prod, map_commutatorElement, Function.comp_def]

/-- In an abelian group the handles contribute nothing. -/
theorem relator_eq_prod {A : Type} [CommGroup A] (S : Letter → A) :
    σ.relator S = (σ.holes.map fun j => S (.x j)).prod := by
  simp [relator, commutatorElement_def]

theorem relator_congr {S' : Letter → G} (h : ∀ l ∈ σ.letters, S l = S' l) : σ.relator S = σ.relator S' := by
  unfold relator
  congr 2
  · exact List.map_congr_left fun j hj => h (.x j) hj
  · exact List.map_congr_left fun i hi => by rw [h (.a i) (List.mem_range.1 hi), h (.b i) (List.mem_range.1 hi)]

/-- A subgroup that contains the generators contains everything. -/
theorem Presents.mem (h : σ.Presents S) {K : Subgroup G} (mem : ∀ l ∈ σ.letters, S l ∈ K) (g : G) : g ∈ K :=
  (Subgroup.closure_le K).2 (by rintro _ ⟨l, hl, rfl⟩; exact mem l hl) (h.generates ▸ Subgroup.mem_top g)

theorem Presents.hom_ext (h : σ.Presents S) {f f' : G →* H} (same : ∀ l ∈ σ.letters, f (S l) = f' (S l)) (g : G) :
    f g = f' g :=
  h.mem (K := f.eqLocus f') same g

end Shape

/-- `G` is the fundamental group of a closed oriented orbifold. -/
def IsOrbifoldGroup (G : Type) [Group G] : Prop := ∃ (σ : Shape) (S : Letter → G), σ.PresentsClosed S

end Orbifold

end MappingClasses
