import Shared.Complexity.PermGroups.Orbits

/-!
# Cosets

A coset is treated as a set that is closed under `a * b⁻¹ * c`, so that neither its group nor one of its elements has to
be named, and the empty set is no special case.
-/

noncomputable section

namespace PermGroups

open Pointwise

variable {A B X : Type} [Group A] [Group B] [MulAction A X] {S T C D : Set A} {G : Subgroup A} {b c g : A}

/-- The group of which `C` is a left coset. It is trivial if `C` is empty. -/
def groupOf (C : Set A) : Subgroup A := Subgroup.closure {g | ∃ a ∈ C, ∃ b ∈ C, a⁻¹ * b = g}

/-- The elements of `C` that send `p` to `q`. -/
def sending (C : Set A) (p q : X) : Set A := {g | g ∈ C ∧ g • p = q}

/-- The elements of `C` that agree with `f` on `S`. -/
def transporter (C : Set A) (S : Finset X) (f : X → X) : Set A := {g | g ∈ C ∧ ∀ p ∈ S, g • p = f p}

theorem mem_sending {p q : X} : g ∈ sending C p q ↔ g ∈ C ∧ g • p = q := Iff.rfl

theorem mem_transporter {S : Finset X} {f : X → X} : g ∈ transporter C S f ↔ g ∈ C ∧ ∀ p ∈ S, g • p = f p := Iff.rfl

theorem mem_smul_iff : g ∈ b • C ↔ b⁻¹ * g ∈ C := Set.mem_smul_set_iff_inv_smul_mem

/-! ## Sets that are cosets -/

theorem isCoset_empty : IsCoset (∅ : Set A) := fun _ h => nomatch h

theorem isCoset_univ : IsCoset (Set.univ : Set A) := fun _ _ _ _ _ _ => trivial

theorem isCoset_singleton (g : A) : IsCoset ({g} : Set A) := by
  intro a ha b hb c hc
  simp_all

theorem isCoset_coe (G : Subgroup A) : IsCoset (G : Set A) :=
  fun _ ha _ hb _ hc => G.mul_mem (G.mul_mem ha (G.inv_mem hb)) hc

theorem IsCoset.inter (hC : IsCoset C) (hD : IsCoset D) : IsCoset (C ∩ D) :=
  fun _ ha _ hb _ hc => ⟨hC ha.1 hb.1 hc.1, hD ha.2 hb.2 hc.2⟩

theorem IsCoset.smul (h : IsCoset C) (g : A) : IsCoset (g • C) := fun a ha b hb c hc => by
  rw [mem_smul_iff] at ha hb hc ⊢
  simpa [mul_assoc] using h ha hb hc

theorem isCoset_smul_iff : IsCoset (g • C) ↔ IsCoset C := ⟨fun h => by simpa using h.smul g⁻¹, (·.smul g)⟩

theorem smul_eq_of_smul_eq {a b c : A} {p q : X} (ha : a • p = q) (hb : b • p = c • p) : (a * b⁻¹ * c) • p = q := by
  rw [mul_smul, mul_smul, ← hb, inv_smul_smul, ha]

protected theorem IsCoset.sending (h : IsCoset C) (p q : X) : IsCoset (sending C p q) :=
  fun _ ha _ hb _ hc => ⟨h ha.1 hb.1 hc.1, smul_eq_of_smul_eq ha.2 (hb.2.trans hc.2.symm)⟩

protected theorem IsCoset.transporter (h : IsCoset C) (S : Finset X) (f : X → X) : IsCoset (transporter C S f) :=
  fun _ ha _ hb _ hc =>
    ⟨h ha.1 hb.1 hc.1, fun p hp => smul_eq_of_smul_eq (ha.2 p hp) ((hb.2 p hp).trans (hc.2 p hp).symm)⟩

/-- On `C`, the map `f` is a homomorphism up to translations. -/
def IsCosetHom (C : Set A) (f : A → B) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, f (a * b⁻¹ * c) = f a * (f b)⁻¹ * f c

theorem isCosetHom_of_map_mul {f : A → B} (sub : C ⊆ G) (mul : ∀ g ∈ G, ∀ h ∈ G, f (g * h) = f g * f h) :
    IsCosetHom C f := fun a ha b hb c hc => by
  have hab := G.mul_mem (sub ha) (G.inv_mem (sub hb))
  rw [mul _ hab _ (sub hc), mul_left_inj, eq_mul_inv_iff_mul_eq, ← mul _ hab _ (sub hb), inv_mul_cancel_right]

theorem IsCoset.image {f : A → B} (h : IsCoset C) (hf : IsCosetHom C f) : IsCoset (f '' C) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩
  exact ⟨_, h ha hb hc, hf a ha b hb c hc⟩

theorem IsCoset.preimage {f : A → B} {M : Set B} (h : IsCoset C) (hf : IsCosetHom C f) (hM : IsCoset M) :
    IsCoset {g | g ∈ C ∧ f g ∈ M} :=
  fun a ha b hb c hc => ⟨h ha.1 hb.1 hc.1, by rw [hf a ha.1 b hb.1 c hc.1]; exact hM ha.2 hb.2 hc.2⟩

/-! ## The coset that a set generates -/

theorem subset_hull : S ⊆ hull S := fun _ hg _ _ h => h hg

theorem IsCoset.hull_subset (h : IsCoset C) (sub : S ⊆ C) : hull S ⊆ C := fun _ hg => hg C h sub

theorem isCoset_hull : IsCoset (hull S) := fun _ ha _ hb _ hc C h sub => h (ha C h sub) (hb C h sub) (hc C h sub)

theorem IsCoset.hull_eq (h : IsCoset C) : hull C = C := Set.Subset.antisymm (h.hull_subset fun _ h => h) subset_hull

theorem hull_mono (h : S ⊆ T) : hull S ⊆ hull T := isCoset_hull.hull_subset fun _ hg => subset_hull (h hg)

theorem hull_eq_hull (h : S ⊆ hull T) (h' : T ⊆ hull S) : hull S = hull T :=
  Set.Subset.antisymm (isCoset_hull.hull_subset h) (isCoset_hull.hull_subset h')

@[simp] theorem hull_empty : hull (∅ : Set A) = ∅ := isCoset_empty.hull_eq

theorem hull_nonempty : (hull S).Nonempty ↔ S.Nonempty := by
  refine ⟨fun h => ?_, fun ⟨g, hg⟩ => ⟨g, subset_hull hg⟩⟩
  obtain rfl | ne := S.eq_empty_or_nonempty
  exacts [by rwa [hull_empty] at h, ne]

theorem IsCosetHom.image_hull {f : A → B} (hf : IsCosetHom (hull S) f) : f '' hull S = hull (f '' S) := by
  refine Set.Subset.antisymm ?_ ((isCoset_hull.image hf).hull_subset (Set.image_mono subset_hull))
  rintro _ ⟨g, hg, rfl⟩
  exact ((isCoset_hull.preimage hf (isCoset_hull (S := f '' S))).hull_subset
    (fun s hs => ⟨subset_hull hs, subset_hull ⟨s, hs, rfl⟩⟩) hg).2

theorem smul_hull (g : A) (S : Set A) : g • hull S = hull (g • S) :=
  IsCosetHom.image_hull (f := (g * ·)) fun _ _ _ _ _ _ => by simp [mul_assoc]

/-! ## The group of a coset -/

theorem inv_mul_mem_groupOf (hb : b ∈ S) (hc : c ∈ S) : b⁻¹ * c ∈ groupOf S :=
  Subgroup.subset_closure ⟨b, hb, c, hc, rfl⟩

theorem groupOf_le (h : ∀ a ∈ S, ∀ b ∈ S, a⁻¹ * b ∈ G) : groupOf S ≤ G :=
  (Subgroup.closure_le _).2 fun _ ⟨a, ha, b, hb, e⟩ => e ▸ h a ha b hb

theorem groupOf_mono (h : S ⊆ T) : groupOf S ≤ groupOf T :=
  groupOf_le fun _ ha _ hb => inv_mul_mem_groupOf (h ha) (h hb)

theorem IsCoset.mul_mem (h : IsCoset C) (hc : c ∈ C) (hg : g ∈ groupOf C) : c * g ∈ C := by
  induction hg using Subgroup.closure_induction_left generalizing c with
  | one => rwa [mul_one]
  | mul_left x hx y _ ih =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    simpa [mul_assoc] using ih (h hc ha hb)
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    simpa [mul_assoc] using ih (h hc hb ha)

theorem hull_eq_smul (hb : b ∈ S) : hull S = b • (groupOf S : Set A) := by
  refine Set.Subset.antisymm (((isCoset_coe _).smul b).hull_subset fun c hc => ?_) fun g hg => ?_
  · exact mem_smul_iff.2 (inv_mul_mem_groupOf hb hc)
  · simpa using isCoset_hull.mul_mem (subset_hull hb) (groupOf_mono subset_hull (mem_smul_iff.1 hg))

theorem IsCoset.eq_smul (h : IsCoset C) (hb : b ∈ C) : C = b • (groupOf C : Set A) :=
  h.hull_eq.symm.trans (hull_eq_smul hb)

theorem IsCoset.mem_iff (h : IsCoset C) (hb : b ∈ C) : g ∈ C ↔ b⁻¹ * g ∈ groupOf C :=
  (Set.ext_iff.1 (h.eq_smul hb) g).trans mem_smul_iff

@[simp] theorem groupOf_coe (G : Subgroup A) : groupOf (G : Set A) = G :=
  Subgroup.ext fun g => by simpa using ((isCoset_coe G).mem_iff (g := g) G.one_mem).symm

@[simp] theorem groupOf_smul (g : A) (S : Set A) : groupOf (g • S) = groupOf S := by
  have le (g : A) (S : Set A) : groupOf (g • S) ≤ groupOf S := groupOf_le fun a ha b hb => by
    simpa [mul_assoc] using inv_mul_mem_groupOf (mem_smul_iff.1 ha) (mem_smul_iff.1 hb)
  exact le_antisymm (le g S) (by simpa using le g⁻¹ (g • S))

@[simp] theorem groupOf_hull (S : Set A) : groupOf (hull S) = groupOf S := by
  obtain rfl | ⟨b, hb⟩ := S.eq_empty_or_nonempty
  · rw [hull_empty]
  · rw [hull_eq_smul hb, groupOf_smul, groupOf_coe]

theorem groupOf_eq_closure (hb : b ∈ S) : groupOf S = Subgroup.closure (b⁻¹ • S) := by
  refine le_antisymm (groupOf_le fun x hx y hy => ?_) ((Subgroup.closure_le _).2 ?_)
  · have mem {z} (hz : z ∈ S) : b⁻¹ * z ∈ Subgroup.closure (b⁻¹ • S) := Subgroup.subset_closure ⟨z, hz, rfl⟩
    simpa [mul_assoc] using Subgroup.mul_mem _ (Subgroup.inv_mem _ (mem hx)) (mem hy)
  · rintro _ ⟨c, hc, rfl⟩
    exact inv_mul_mem_groupOf hb hc

theorem closure_hull (S : Set A) : Subgroup.closure (hull S) = Subgroup.closure S :=
  le_antisymm ((Subgroup.closure_le _).2 ((isCoset_coe _).hull_subset Subgroup.subset_closure))
    (Subgroup.closure_mono subset_hull)

theorem hull_insert_one (S : Set A) : hull (insert 1 S) = Subgroup.closure S := by
  rw [hull_eq_smul (Set.mem_insert 1 S), groupOf_eq_closure (Set.mem_insert 1 S), inv_one, one_smul, one_smul,
    Set.insert_eq, Subgroup.closure_union, Subgroup.closure_singleton_one, bot_sup_eq]

theorem IsCoset.ncard_eq (h : IsCoset C) (hb : b ∈ C) : C.ncard = Nat.card (groupOf C) :=
  (congrArg Set.ncard (h.eq_smul hb)).trans ((Set.ncard_smul_set ..).trans (Nat.card_coe_set_eq _).symm)

end PermGroups
