import DualDistance.Explicit.Cosets
import Shared.Complexity.PolyTime.Calculus.Matrix
import Shared.Complexity.PolyTime.Search.Numbering

/-!
# Writing down a system of cosets

If a group can be listed, and its moves computed, in polynomial time, then its cosets can be listed too. Numbering the
elements and the cosets in the order of their codes gives the matrix of the system.
-/

noncomputable section
namespace DualDistance.CosetSystem
open Complexity Finset Function
variable {ι U : Type} [Group U]

/-- The number of the equation to which a move leads. -/
def next {G : Type} [Group G] {σ : ι → U →* G} (S : CosetSystem σ) (e : Fin S.M) (d : ι) (p : U) : Fin S.M :=
  S.equation.symm (S.equation e * σ d p)

open Classical in
/-- The members of a coset. -/
def members {G : Type} [Group G] [Fintype G] {H : Subgroup G} (c : G ⧸ H) : Finset G := {g : G | (g : G ⧸ H) = c}

/-- A coset is written as the set of its members. -/
@[reducible] def cosetCode {G : Type} [Group G] [Fintype G] [Coded G] (H : Subgroup G) : Coded (G ⧸ H) :=
  .comap members fun c c' h => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    simpa [members] using Finset.ext_iff.1 h g

attribute [local instance] cosetCode

variable [Fintype ι] [Coded ι] [Fintype U] [Coded U] {G : ℕ → Type} [∀ n, Group (G n)] {σ : ∀ n, ι → U →* G n}

/-- The `n`th system and the table of its moves are computed in time polynomial in `n`. -/
structure Computed (S : ∀ n, CosetSystem (σ n)) : Prop where
  system : PolyTime fun n => (S n).toSystem
  moves : PolyTime fun n => (S n).next

variable [∀ n, Fintype (G n)] [∀ n, Coded (G n)] (listed : Listed enc G)
  (move : PTime (ext enc fun n => G n × ι × U) fun a => a.2.1 * σ a.1 a.2.2.1 a.2.2.2)
include listed move

/-- The coset of an element is found by trying all moves in the given direction. -/
theorem polyTime_coset :
    PolyTime fun a : Σ n, ι × G n => (⟨a.2.1, a.2.2⟩ : Σ d, G a.1 ⧸ (σ a.1 d).range) := by
  classical
  have step : PolyTime fun a : Σ n, G n × ι × U => a.2.1 * σ a.1 a.2.2.1 a.2.2.2 := move.polyTime
  have search : PTime (ext enc fun n => ι × G n) fun a =>
      (a.2.1, ({g | ∃ p, a.2.2 * σ a.1 a.2.1 p = g} : Finset (G a.1))) := by polytime
  have code : PTime (ext enc fun n => ι × G n) fun a => (a.2.1, members (a.2.2 : G a.1 ⧸ (σ a.1 a.2.1).range)) :=
    search.congr fun a => Prod.ext rfl <| Finset.ext fun g => by
      simp only [members, mem_filter, mem_univ, true_and]
      rw [eq_comm]
      simp only [QuotientGroup.eq, MonoidHom.mem_range, eq_inv_mul_iff_mul_eq]
  exact PTime.polyTime code

/-- In some numbering, the systems of cosets are computed in polynomial time. -/
theorem exists_computed (injective : ∀ n d, Injective (σ n d)) : ∃ S : ∀ n, CosetSystem (σ n), Computed S := by
  classical
  have step : PolyTime fun a : Σ n, G n × ι × U => a.2.1 * σ a.1 a.2.2.1 a.2.2.2 := move.polyTime
  have coset := polyTime_coset listed move
  have cosets : Listed enc fun n => Σ d, G n ⧸ (σ n d).range :=
    .of_surjective (ι := fun n => ι × G n) (f := fun _ a => ⟨a.1, a.2⟩) (by polytime) coset.ptime fun n ⟨d, c⟩ =>
      let ⟨g, hg⟩ := QuotientGroup.mk_surjective c
      ⟨(d, g), hg ▸ rfl⟩
  obtain ⟨equation, number, element⟩ := listed.exists_equivFin
  obtain ⟨var, -, cosetOf⟩ := cosets.exists_equivFin
  refine ⟨fun n => ofEquiv (injective n) (equation n).symm (var n).symm, ?_, ?_⟩
  · -- The coset through an element is named, so that it is called as a subroutine.
    obtain ⟨through, fast, eq⟩ : ∃ f : ∀ n, ι → G n → Σ d, G n ⧸ (σ n d).range,
        (PolyTime fun a : Σ n, ι × G n => f a.1 a.2.1 a.2.2) ∧ ∀ n d (g : G n), ⟨d, g⟩ = f n d g :=
      ⟨fun _ d g => ⟨d, g⟩, coset, fun _ _ _ => rfl⟩
    simp only [ofEquiv, eq]
    polytime
  · change PolyTime fun n e d p => equation n ((equation n).symm e * σ n d p)
    polytime

end DualDistance.CosetSystem
