import TwoRelators.Groups.HNN
import TwoRelators.Groups.InfiniteOrder

/-!
# Enlarging a group

The paper builds its groups by amalgams and HNN extensions. Of each it uses only that the old groups embed in the new one,
and that a central element stays central. We take these facts from Mathlib's `Monoid.PushoutI` and `HNNExtension`, and
state them as the existence of a larger group.
-/

namespace TwoRelators

open Function Subgroup Monoid

variable {C G H : Type} [Group C] [Group G] [Group H]

/-- Each factor embeds in an amalgam, and an element of the common subgroup that is central in every factor stays central. -/
theorem exists_amalgam_family {ι : Type} (F : ι → Type) [∀ i, Group (F i)] (γ : ∀ i, C →* F i)
    (hγ : ∀ i, Injective (γ i)) (i : ι) :
    ∃ (E : Type) (_ : Group E) (φ : ∀ j, F j →* E), Injective (φ i) ∧ (∀ j c, φ i (γ i c) = φ j (γ j c)) ∧
      ∀ c, (∀ j, γ j c ∈ center (F j)) → φ i (γ i c) ∈ center E := by
  refine ⟨PushoutI γ, inferInstance, PushoutI.of, PushoutI.of_injective hγ i, by simp [PushoutI.of_apply_eq_base],
    fun c h => ?_⟩
  have commute (j : ι) (g : F j) : Commute (PushoutI.of j g) (PushoutI.base γ c) :=
    PushoutI.of_apply_eq_base γ j c ▸ (mem_center_iff_commute.1 (h j) g).map (PushoutI.of (φ := γ) j)
  rw [PushoutI.of_apply_eq_base, mem_center_iff_commute]
  intro g
  induction g using PushoutI.induction_on with
  | of j g => exact commute j g
  | base d => exact PushoutI.of_apply_eq_base γ i d ▸ commute _ _
  | mul x y hx hy => exact hx.mul_left hy

/-- **Two groups can be glued along a common subgroup.** An element of it that is central on both sides stays central. -/
theorem exists_amalgam {α : C →* G} {β : C →* H} (hα : Injective α) (hβ : Injective β) :
    ∃ (E : Type) (_ : Group E) (φ : G →* E) (ψ : H →* E), Injective φ ∧ (∀ c, φ (α c) = ψ (β c)) ∧
      ∀ c, α c ∈ center G → β c ∈ center H → φ (α c) ∈ center E := by
  obtain ⟨E, _, φ, injective, glued, central⟩ :=
    exists_amalgam_family (C := C) (fun i => (cond i (GrpCat.of G) (.of H)).carrier) (Bool.rec β α) (Bool.rec hβ hα) true
  exact ⟨E, _, φ true, φ false, injective, glued false, fun c hG hH => central c (Bool.rec hH hG)⟩

/-- Two groups can be glued along elements of infinite order. -/
theorem exists_amalgam_cyclic {x : G} {y : H} (hx : ¬IsOfFinOrder x) (hy : ¬IsOfFinOrder y) :
    ∃ (E : Type) (_ : Group E) (φ : G →* E) (ψ : H →* E), Injective φ ∧ φ x = ψ y := by
  obtain ⟨E, _, φ, ψ, hφ, glued, -⟩ := exists_amalgam (α := zpowersHom G x) (β := zpowersHom H y)
    (injective_zpow_iff_not_isOfFinOrder.2 hx) (injective_zpow_iff_not_isOfFinOrder.2 hy)
  exact ⟨E, _, φ, ψ, hφ, by simpa using glued (.ofAdd 1)⟩

/-- Two groups can be glued along free abelian subgroups of rank two. -/
theorem HasRankTwo.exists_amalgam {x y : G} {x' y' : H} (h : HasRankTwo x y) (h' : HasRankTwo x' y') :
    ∃ (E : Type) (_ : Group E) (φ : G →* E) (ψ : H →* E), Injective φ ∧ φ x = ψ x' ∧ φ y = ψ y' ∧
      (y ∈ center G → y' ∈ center H → φ y ∈ center E) := by
  obtain ⟨α, hα, rfl, rfl⟩ := h.exists_embedding
  obtain ⟨β, hβ, rfl, rfl⟩ := h'.exists_embedding
  obtain ⟨E, _, φ, ψ, hφ, glued, central⟩ := TwoRelators.exists_amalgam hα hβ
  exact ⟨E, _, φ, ψ, hφ, glued _, glued _, central _⟩

/-- **Two elements can be made conjugate while a central element `c` stays central,** provided that each of them
generates a free abelian group of rank two with `c`. The stable letter `s` then does so as well. -/
theorem exists_stableLetter {x y c : G} (hc : c ∈ center G) (hx : HasRankTwo x c) (hy : HasRankTwo y c) :
    ∃ (E : Type) (_ : Group E) (φ : G →* E) (s : E),
      Injective φ ∧ φ x ^ᶜ s = φ y ∧ φ c ∈ center E ∧ HasRankTwo s (φ c) := by
  obtain ⟨α, hα, αx, αc⟩ := hx.exists_embedding
  obtain ⟨β, hβ, βy, βc⟩ := hy.exists_embedding
  have embeds : Injective (.of : G → HNN hα hβ) := HNNExtension.of_injective _
  have fixed : Commute (.t : HNN hα hβ) (.of c) :=
    .symm (conj_eq_self.1 (by simpa only [αc, βc] using HNN.of_conj_t hα hβ (1, .ofAdd 1)))
  refine ⟨HNN hα hβ, _, HNNExtension.of, .t, embeds, by rw [← αx, ← βy, HNN.of_conj_t hα hβ], ?_, ?_⟩
  · exact mem_center_iff_commute.2 fun g => g.induction_on (fun g => (mem_center_iff_commute.1 hc g).map _) fixed
      (fun _ _ => .mul_left) fun _ => .inv_left
  · exact .of_quotient fixed (mt embeds.isOfFinOrder_iff.1 hx.symm.left)
      (HNNExtension.lift 1 (Multiplicative.ofAdd (1 : ℤ)) (by simp)) (by simp)
      (by simpa using not_isOfFinOrder_ofAdd one_ne_zero)

end TwoRelators
