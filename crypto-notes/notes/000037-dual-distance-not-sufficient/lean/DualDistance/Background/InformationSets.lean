import DualDistance.Definitions
import Shared.Algebra.Codes.Basic
import Shared.LinearAlgebra.Subspaces

/-!
# Information sets

A space of functions has dimension `d` on a set `T` exactly when `d` is the size of the largest part of `T` on which its
members take all possible values.
-/

namespace DualDistance
open Finset LinearCode
variable {E F : Type} [Field F] {B : LinearCode F E} {I T : Finset E}

/-- The members of `B` take all possible values on `I`. -/
def FreeOn (B : LinearCode F E) (I : Finset E) : Prop := ∀ f : E → F, ∃ β ∈ B, ∀ e ∈ I, β e = f e

theorem FreeOn.subset (h : FreeOn B T) (hI : I ⊆ T) : FreeOn B I := fun f =>
  let ⟨β, hβ, agree⟩ := h f
  ⟨β, hβ, fun e he => agree e (hI he)⟩

/-- A position can be added if its value is not determined by the others. -/
theorem FreeOn.insert [DecidableEq E] (h : FreeOn B I) {β : E → F} {a : E} (hβ : β ∈ B) (zero : ∀ e ∈ I, β e = 0)
    (ha : β a ≠ 0) : FreeOn B (insert a I) := by
  intro f
  obtain ⟨β', hβ', agree⟩ := h f
  refine ⟨β' + ((f a - β' a) / β a) • β, B.add_mem hβ' (B.smul_mem _ hβ), fun e he => ?_⟩
  obtain rfl | he := mem_insert.1 he
  · simp [ha]
  · simp [zero e he, agree e he]

/-- The restriction to `T` has as its kernel the members that vanish on `T`. -/
theorem dimOn_add_dim_vanishingOn [Finite E] (B : LinearCode F E) (T : Finset E) :
    dimOn B T + (B.vanishingOn T).dim = B.dim := by
  have range : Set.range ((↑) : T → E) = T := by ext; simp
  have := B.dim_restrict_add_dim_vanishingOn ((↑) : T → E)
  rwa [range] at this

theorem dimOn_univ [Fintype E] (B : LinearCode F E) : dimOn B univ = B.dim :=
  Submodule.finrank_map_of_injective (fun _ _ h => funext fun e => congrFun h ⟨e, mem_univ e⟩) B

theorem FreeOn.dimOn_eq (h : FreeOn B I) : dimOn B I = #I := by
  have top : B.restrict ((↑) : I → E) = ⊤ := Submodule.eq_top_iff'.2 fun f => by
    obtain ⟨f, rfl⟩ := Subtype.val_injective.surjective_comp_right f
    obtain ⟨β, hβ, agree⟩ := h f
    exact mem_restrict.2 ⟨β, hβ, funext fun e => agree e e.2⟩
  rw [dimOn, top, dim, finrank_top, Module.finrank_pi, Fintype.card_coe]

variable [Finite E]

/-- If the values on `I` determine those on `T`, then the dimension on `T` is at most that on `I`. -/
theorem dimOn_le_dimOn (h : ∀ β ∈ B, (∀ e ∈ I, β e = 0) → ∀ e ∈ T, β e = 0) : dimOn B T ≤ dimOn B I := by
  have : (B.vanishingOn I).dim ≤ (B.vanishingOn T).dim := Submodule.finrank_mono fun β hβ => ⟨hβ.1, h β hβ.1 hβ.2⟩
  have := dimOn_add_dim_vanishingOn B T
  have := dimOn_add_dim_vanishingOn B I
  omega

/-- If the values on `I` determine those on `T`, then the dimension on `T` is at most the size of `I`. -/
theorem dimOn_le_card (h : ∀ β ∈ B, (∀ e ∈ I, β e = 0) → ∀ e ∈ T, β e = 0) : dimOn B T ≤ #I :=
  (dimOn_le_dimOn h).trans ((dim_le_card _).trans_eq (Fintype.card_coe I))

theorem FreeOn.card_le_dimOn (h : FreeOn B I) (hI : I ⊆ T) : #I ≤ dimOn B T :=
  h.dimOn_eq ▸ dimOn_le_dimOn fun _ _ zero e he => zero e (hI he)

/-- Every set contains an information set. -/
theorem exists_freeOn (B : LinearCode F E) (T : Finset E) : ∃ I ⊆ T, #I = dimOn B T ∧ FreeOn B I := by
  classical
  have empty : FreeOn B ∅ := fun _ => ⟨0, B.zero_mem, by simp⟩
  obtain ⟨I, hI, largest⟩ := exists_max_image {I ∈ T.powerset | FreeOn B I} card ⟨∅, by simpa using empty⟩
  simp only [mem_filter, mem_powerset] at hI largest
  refine ⟨I, hI.1, (hI.2.card_le_dimOn hI.1).antisymm (dimOn_le_card fun β hβ zero a ha => ?_), hI.2⟩
  by_contra nonzero
  have := largest (insert a I) ⟨insert_subset ha hI.1, hI.2.insert hβ zero nonzero⟩
  rw [card_insert_of_notMem fun h => nonzero (zero a h)] at this
  omega

end DualDistance
