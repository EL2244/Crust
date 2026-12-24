import SymmetricActions.Classes.Sortable

/-! # Types and classes (Definition 11.4)

Local symmetries need not come from a group, but they can be composed, inverted and extended, and they preserve the sizes
of whatever is defined from them. So the types of points behave like the orbits of pointwise stabilizers. -/

noncomputable section
namespace SymmetricActions.LocalSymmetries
open Equiv Finset

variable {Ω : Type} [DecidableEq Ω] {k : ℕ} {L : LocalSymmetries Ω k} {F G : Finset Ω} {σ τ : Perm Ω} {p q : Ω}

/-! ## Composing and extending -/

theorem image_of_fixes (h : ∀ a ∈ F, σ a = a) : F.image σ = F := (image_congr h).trans image_id

theorem image_inv_image (σ : Perm Ω) (F : Finset Ω) : (F.image σ).image ⇑σ⁻¹ = F := by simp [image_image]

theorem Holds.mono (h : L.Holds F σ) (sub : G ⊆ F) : L.Holds G σ := L.restrict h sub fun _ _ => rfl

theorem Holds.congr (h : L.Holds F σ) (eq : ∀ a ∈ F, τ a = σ a) : L.Holds F τ := L.restrict h (Subset.refl _) eq

theorem Holds.trans (h : L.Holds F σ) (h' : L.Holds G τ) (maps : ∀ a ∈ F, σ a ∈ G) : L.Holds F (τ * σ) :=
  L.mul h (h'.mono (image_subset_iff.2 maps))

/-- A local symmetry extends along any further points, up to `k` in all. -/
theorem Holds.extendTo (h : L.Holds F σ) (sub : F ⊆ G) (small : #G ≤ k) :
    ∃ τ : Perm Ω, L.Holds G τ ∧ ∀ a ∈ F, τ a = σ a := by
  suffices ∀ S ⊆ G, ∃ τ : Perm Ω, L.Holds (S ∪ F) τ ∧ ∀ a ∈ F, τ a = σ a by
    simpa only [union_eq_left.2 sub] using this G (Subset.refl _)
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun _ => ⟨σ, by simpa using h, fun _ _ => rfl⟩
  | insert p S _ ih =>
    intro hS
    obtain ⟨τ, hτ, eq⟩ := ih ((subset_insert _ _).trans hS)
    have le := (card_le_card (union_subset hS sub)).trans small
    rw [insert_union] at le ⊢
    by_cases old : p ∈ S ∪ F
    · exact ⟨τ, by rwa [insert_eq_of_mem old], eq⟩
    · obtain ⟨ψ, eq', hψ⟩ := L.extend hτ (by rwa [card_insert_of_notMem old] at le)
      exact ⟨ψ, hψ p, fun a ha => (eq' a (mem_union_right _ ha)).trans (eq a ha)⟩

/-- The extension to one more point is a bijection, so it can be used for counting. -/
theorem Holds.card_le_card (h : L.Holds F σ) (small : #F < k) {S T : Finset Ω}
    (maps : ∀ ψ : Perm Ω, (∀ a ∈ F, ψ a = σ a) → ∀ p ∈ S, L.Holds (insert p F) ψ → ψ p ∈ T) : #S ≤ #T := by
  obtain ⟨ψ, eq, hψ⟩ := L.extend h small
  exact card_le_card_of_injOn ψ (fun p hp => maps ψ eq p hp (hψ p)) ψ.injective.injOn

/-! ## Types -/

variable [Fintype Ω]

open Classical in
/-- The points that cannot be told from `p` even when the points of `F` are named. -/
def typeOver (L : LocalSymmetries Ω k) (F : Finset Ω) (p : Ω) : Finset Ω :=
  {q | ∃ σ, L.Holds (insert p F) σ ∧ (∀ a ∈ F, σ a = a) ∧ σ p = q}

theorem mem_typeOver : q ∈ L.typeOver F p ↔ ∃ σ, L.Holds (insert p F) σ ∧ (∀ a ∈ F, σ a = a) ∧ σ p = q := by
  simp [typeOver]

/-- Two local symmetries that agree on `F` send `p` to points of the same type. -/
theorem Holds.mem_typeOver (h : L.Holds (insert p F) σ) (h' : L.Holds (insert p F) τ) (eq : ∀ a ∈ F, τ a = σ a) :
    τ p ∈ L.typeOver (F.image σ) (σ p) := by
  refine LocalSymmetries.mem_typeOver.2 ⟨τ * σ⁻¹, ?_, forall_mem_image.2 fun a ha => by simp [eq a ha], by simp⟩
  rw [← image_insert]
  exact (L.inv h).trans h' (forall_mem_image.2 fun a ha => by simpa using ha)

theorem mem_typeOver_symm (h : q ∈ L.typeOver F p) : p ∈ L.typeOver F q := by
  obtain ⟨σ, hσ, fix, rfl⟩ := mem_typeOver.1 h
  simpa [image_of_fixes fix] using hσ.mem_typeOver (L.one (L.card_le hσ)) fun a ha => (fix a ha).symm

/-- A local symmetry maps types into types. -/
theorem Holds.map_typeOver (h : L.Holds (insert p F) σ) (h' : L.Holds (insert q F) τ) (eq : ∀ a ∈ F, τ a = σ a)
    (hq : q ∈ L.typeOver F p) : τ q ∈ L.typeOver (F.image σ) (σ p) := by
  obtain ⟨ρ, hρ, fix, rfl⟩ := LocalSymmetries.mem_typeOver.1 hq
  exact h.mem_typeOver (L.mul hρ (by rwa [image_insert, image_of_fixes fix])) fun a ha => by simp [fix a ha, eq a ha]

theorem typeOver_eq (h : q ∈ L.typeOver F p) : L.typeOver F q = L.typeOver F p := by
  have sub {p q : Ω} (h : q ∈ L.typeOver F p) : L.typeOver F q ⊆ L.typeOver F p := fun r hr => by
    obtain ⟨σ, hσ, fix, rfl⟩ := mem_typeOver.1 h
    obtain ⟨τ, hτ, fix', rfl⟩ := mem_typeOver.1 hr
    exact mem_typeOver.2 ⟨τ * σ, L.mul hσ (by rwa [image_insert, image_of_fixes fix]),
      fun a ha => by simp [fix a ha, fix' a ha], rfl⟩
  exact Subset.antisymm (sub h) (sub (mem_typeOver_symm h))

/-- Naming more points makes the types finer. -/
theorem typeOver_subset (sub : F ⊆ G) : L.typeOver G p ⊆ L.typeOver F p := fun _ h =>
  let ⟨σ, hσ, fix, eq⟩ := mem_typeOver.1 h
  mem_typeOver.2 ⟨σ, hσ.mono (insert_subset_insert _ sub), fun a ha => fix a (sub ha), eq⟩

/-- A named point is alone in its type. -/
theorem card_typeOver_le_one (hp : p ∈ F) : #(L.typeOver F p) ≤ 1 := by
  refine (card_le_card fun q h => ?_).trans (card_singleton p).le
  obtain ⟨σ, -, fix, rfl⟩ := mem_typeOver.1 h
  simp [fix p hp]

theorem Holds.card_typeOver_le (h : L.Holds (insert p F) σ) : #(L.typeOver F p) ≤ #(L.typeOver (F.image σ) (σ p)) := by
  by_cases hp : p ∈ F
  · exact (card_typeOver_le_one hp).trans (card_pos.2 ⟨_, h.mem_typeOver h fun _ _ => rfl⟩)
  · exact (h.mono (subset_insert _ _)).card_le_card ((card_insert_of_notMem hp).ge.trans (L.card_le h))
      fun ψ eq q hq hψ => h.map_typeOver hψ eq hq

/-! ## Classes -/

theorem mem_classOf : q ∈ L.classOf p ↔ ∃ σ, L.Holds {p} σ ∧ σ p = q := by simp [classOf]

theorem typeOver_empty : L.typeOver ∅ p = L.classOf p := by
  ext q
  simp [mem_typeOver, mem_classOf]

theorem Holds.mem_classOf (h : L.Holds F σ) (hp : p ∈ F) : σ p ∈ L.classOf p :=
  LocalSymmetries.mem_classOf.2 ⟨σ, h.mono (singleton_subset_iff.2 hp), rfl⟩

theorem self_mem_classOf (pos : 0 < k) : p ∈ L.classOf p :=
  (L.one ((card_singleton p).le.trans pos)).mem_classOf (mem_singleton_self p)

theorem classOf_eq (h : q ∈ L.classOf p) : L.classOf q = L.classOf p := by
  simpa only [typeOver_empty] using typeOver_eq (F := ∅) (typeOver_empty (L := L) ▸ h)

theorem typeOver_subset_classOf : L.typeOver F p ⊆ L.classOf p := typeOver_empty (L := L) ▸ typeOver_subset (empty_subset F)

end SymmetricActions.LocalSymmetries
