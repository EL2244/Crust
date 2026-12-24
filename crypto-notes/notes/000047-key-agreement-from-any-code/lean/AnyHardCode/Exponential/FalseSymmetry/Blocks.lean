import AnyHardCode.Exponential.FalseSymmetry.Sorting
import SymmetricActions.Classes.Blocks

/-! # A class that does not split has many interchangeable domains

By the note `key-agreement-from-symmetric-actions`, a class that cannot be halved by naming a few points falls into blocks, each inside its own
domain, and the domains look interchangeable. If the blocks are few, marking one point in about half of them splits
the class at little cost. (The paper leaves these blocks to the final search, which then needs partitions with two
levels.) What remains is a class with many blocks. -/

noncomputable section
namespace AnyHardCode.LocalMaps
open Equiv Finset SymmetricActions

variable {Ω : Type} [DecidableEq Ω] {L : LocalMaps Ω} {k b e r N : ℕ} {C F F' M : Finset Ω} {σ : Perm Ω}
  {D : Ω → Finset Ω} {u v w : Ω}

/-- Stable local maps in the terms of `key-agreement-from-symmetric-actions`. -/
def Stable.symmetries (stable : L.Stable k) : LocalSymmetries Ω k where
  Holds F σ := #F ≤ k ∧ L.Holds F σ
  card_le h := h.1
  one h := ⟨h, L.one _⟩
  restrict h sub agree := ⟨(card_le_card sub).trans h.1, h.2.restrict fun p hp => ⟨sub hp, agree p hp⟩⟩
  inv h := ⟨card_image_le.trans h.1, h.2.inv (by simp)⟩
  mul h h' := ⟨h.1, h.2.comp h'.2 fun _ => mem_image_of_mem _⟩
  extend h small :=
    let ⟨ψ, agree, holds⟩ := stable h.2 small
    ⟨ψ, agree, fun p => ⟨(card_insert_le _ _).trans small, holds p⟩⟩

theorem Stable.extendTo (stable : L.Stable k) (h : L.Holds F σ) (sub : F ⊆ F') (small : #F' ≤ k) :
    ∃ τ : Perm Ω, L.Holds F' τ ∧ ∀ p ∈ F, τ p = σ p :=
  let ⟨τ, holds, agree⟩ :=
    LocalSymmetries.Holds.extendTo (L := stable.symmetries) ⟨(card_le_card sub).trans small, h⟩ sub small
  ⟨τ, holds.2, agree⟩

/-- `D u` is the domain of the point `u` of the class `C`. Any domain can be moved onto any other while `e` points outside
them are held. -/
structure HasDomains (L : LocalMaps Ω) (C : Finset Ω) (e : ℕ) (D : Ω → Finset Ω) : Prop where
  self_mem : ∀ u ∈ C, u ∈ D u
  card_le : ∀ u ∈ C, ∀ v ∈ C, #(D u) ≤ #(D v)
  disjoint : ∀ u ∈ C, ∀ v ∈ C, u ∉ D v → Disjoint (D u) (D v)
  minority : ∀ u ∈ C, 2 * #(C ∩ D u) ≤ #C
  invariant : ∀ {F σ}, L.Holds F σ → ∀ u ∈ F, ∀ p ∈ F, σ p ∈ D (σ u) ↔ p ∈ D u
  /-- If holding `p` holds a point of the domain, then `p` is in the domain too. -/
  closed : ∀ u p q, (∀ σ, L.Holds {p, q} σ → σ p = p → σ q = q) → q ∈ D u → p ∈ D u
  extend : ∀ {F σ}, L.Holds F σ → #F ≤ e → ∀ u ∈ C, ∀ v ∈ C, (∀ p ∈ F, p ∉ D u ∧ σ p ∉ D v) →
    ∃ τ : Perm Ω, L.Holds (insert u F) τ ∧ (∀ p ∈ F, τ p = σ p) ∧ τ u = v

section
variable [Fintype Ω]

theorem Stable.classOf_symmetries (stable : L.Stable k) (pos : 0 < k) (hv : v ∈ L.classOf u) :
    stable.symmetries.classOf v = L.classOf u := by
  ext q
  rw [← classOf_eq hv, mem_classOf, LocalSymmetries.mem_classOf]
  exact exists_congr fun σ => and_congr_left' (and_iff_right pos)

/-- A point is *generic* over `F` if it can go to more than half of its class while `F` is held. If no point of a class is
generic, then giving each point of `F` a mark of its own splits the class. -/
theorem Stable.splits_of_not_generic (stable : L.Stable k) (small : #F < k) (hb : k ≤ b)
    (hN : Fintype.card (FewPairs Ω k) ≤ N) (halves : ∀ p ∈ L.classOf u, ¬stable.symmetries.Generic F p) : L.Splits k b N u := by
  let χ : Marks Ω := fun p => if p ∈ F then some p else none
  have number := card_placements_le (χ := χ) (fun ρ => FewPairs.of F ρ small.le) fun ρ ρ' same => funext fun p => by
    have agree := (graphOn_eq.1 congr($same.1)).2
    have one (h : ρ.symm p ∈ F) : ρ'.symm p = ρ.symm p := ρ'.symm_apply_eq.2 (by simp [← agree _ h])
    have other (h : ρ'.symm p ∈ F) : ρ.symm p = ρ'.symm p := ρ.symm_apply_eq.2 (by simp [agree _ h])
    grind
  refine ⟨χ, (card_le_card (t := F) fun p => by simp [χ]).trans (by omega), number.trans hN, fun L' le stable' p hp => ?_⟩
  have fits : #(insert p F) ≤ k := (card_insert_le _ _).trans small
  have inside : L'.classOf p ⊆ stable.symmetries.typeOver F p := fun q hq => by
    obtain ⟨σ, hσ, rfl⟩ := mem_classOf.1 hq
    obtain ⟨τ, hτ, agree⟩ := stable'.extendTo hσ (by simp) fits
    refine LocalSymmetries.mem_typeOver.2 ⟨τ, ⟨fits, (le hτ).1⟩, fun a ha => ?_, agree p (by simp)⟩
    have := (le hτ).2 a (mem_insert_of_mem ha)
    grind
  have := card_le_card inside
  have half := halves p hp
  rw [LocalSymmetries.Generic, stable.classOf_symmetries (by omega) hp] at half
  omega

/-- The blocks that `key-agreement-from-symmetric-actions` finds in any other class have domains in our sense. -/
theorem Stable.hasDomains (stable : L.Stable k) (hk : 3 ≤ k) (blocks : stable.symmetries.HasBlocks C r e) :
    L.HasDomains C e stable.symmetries.domain where
  self_mem _ := blocks.self_mem_domain
  card_le _ hv _ := blocks.card_domain_le hv
  disjoint _ hv _ := blocks.disjoint_domain hv
  minority v hv := by
    obtain ⟨classes, -, -, resists⟩ := blocks.toResists
    obtain ⟨w, hw, generic⟩ := resists {v} (by simp)
    have outside : stable.symmetries.typeOver {v} w ⊆ C \ stable.symmetries.domain v := fun p hp => by
      have mem : p ∈ C := classes w hw ▸ LocalSymmetries.typeOver_subset_classOf hp
      have apart := blocks.disjoint_domain hv mem (LocalSymmetries.notMem_tied.2 (generic.of_mem_typeOver hp))
      exact mem_sdiff.2 ⟨mem, disjoint_right.1 apart (blocks.self_mem_domain mem)⟩
    have := card_le_card outside
    have := card_sdiff_add_card_inter C (stable.symmetries.domain v)
    rw [LocalSymmetries.Generic, classes w hw] at generic
    omega
  invariant {F σ} h v hv p hp := by
    have both : stable.symmetries.Holds {v, p} σ := ⟨card_le_two.trans (by omega), h.restrict (by simp [hv, hp])⟩
    exact both.mem_tied_iff (by simp) Subset.rfl
  closed v p q holds := by
    simp only [LocalSymmetries.domain, LocalSymmetries.mem_tied]
    refine mt fun generic => lt_of_lt_of_le generic (Nat.mul_le_mul_left 2 (card_le_card fun w hw => ?_))
    obtain ⟨σ, hσ, fixes, rfl⟩ := LocalSymmetries.mem_typeOver.1 hw
    obtain ⟨τ, hτ, agree⟩ := hσ.extendTo (subset_insert q _) (card_le_three.trans hk)
    have : τ q = q := holds τ (hτ.2.restrict (by simp)) ((agree p (by simp)).trans (fixes p (by simp)))
    exact LocalSymmetries.mem_typeOver.2 ⟨τ, hτ.mono (by simp [subset_iff]), by simpa using this, agree v (by simp)⟩
  extend h small v hv w hw outside := by
    obtain ⟨τ, holds, rest⟩ := LocalSymmetries.Holds.extend_generic (L := stable.symmetries)
      ⟨by have := blocks.le; omega, h⟩ (blocks.generic_of_disjoint hv small fun p hp => (outside p hp).1)
      (blocks.generic_of_disjoint hw (card_image_le.trans small) (by simpa using fun p hp => (outside p hp).2))
      (blocks.mem_classOf hv hw)
    exact ⟨τ, holds.2, rest⟩

/-- **Either naming a few points splits a class, or it has domains.** -/
theorem Stable.splits_or_hasDomains (stable : L.Stable k) (large : 1 < #(L.classOf u))
    (root : 2 * Fintype.card Ω ≤ r * r) (room : r + e + 4 ≤ k) (hb : k ≤ b) (hN : Fintype.card (FewPairs Ω k) ≤ N) :
    L.Splits k b N u ∨ ∃ D, L.HasDomains (L.classOf u) e D := by
  by_cases! resists : ∀ F : Finset Ω, #F < r + e + 4 → ∃ v ∈ L.classOf u, stable.symmetries.Generic F v
  · exact .inr ⟨_, stable.hasDomains (by omega) ⟨⟨fun _ => stable.classOf_symmetries (by omega), large, room, resists⟩, root⟩⟩
  · obtain ⟨F, small, halves⟩ := resists
    exact .inl (stable.splits_of_not_generic (by omega) hb hN halves)

end

namespace HasDomains

theorem symm (h : L.HasDomains C e D) (hu : u ∈ C) (hv : v ∈ C) (mem : u ∈ D v) : v ∈ D u :=
  by_contra fun out => disjoint_left.1 (h.disjoint v hv u hu out) mem (h.self_mem u hu)

theorem trans (h : L.HasDomains C e D) (hu : u ∈ C) (hv : v ∈ C) (hw : w ∈ C) (uv : u ∈ D v) (vw : v ∈ D w) : u ∈ D w :=
  by_contra fun out => disjoint_left.1 (h.disjoint u hu w hw out) (h.symm hu hv uv) vw

/-- **Either marking some blocks splits the class, or more than `b` of its domains are disjoint.** -/
theorem splits_or_many [Fintype Ω] (h : L.HasDomains (L.classOf u) e D) (hk : 2 ≤ k)
    (hN : Fintype.card {M : Finset Ω // #M ≤ b} ≤ N) :
    L.Splits k b N u ∨ ∃ M ⊆ L.classOf u, b < #M ∧ ∀ v ∈ M, ∀ w ∈ M, v ≠ w → v ∉ D w := by
  -- Take as few blocks as cover a quarter of the class.
  let cover (M : Finset Ω) : Finset Ω := {p ∈ L.classOf u | ∃ v ∈ M, p ∈ D v}
  obtain ⟨M, hM, least⟩ := exists_min_image {M : Finset Ω | M ⊆ L.classOf u ∧ #(L.classOf u) ≤ 4 * #(cover M)} card
    ⟨L.classOf u, mem_filter.2 ⟨mem_univ _, Subset.refl _, by
      have : L.classOf u ⊆ cover (L.classOf u) := fun p hp => mem_filter.2 ⟨hp, p, hp, h.self_mem p hp⟩
      have := card_le_card this
      omega⟩⟩
  obtain ⟨-, sub, quarter⟩ := mem_filter.1 hM
  have needed (v) (hv : v ∈ M) : 4 * #(cover (M.erase v)) < #(L.classOf u) := lt_of_not_ge fun le =>
    (card_erase_lt_of_mem hv).not_ge (least _ (mem_filter.2 ⟨mem_univ _, (erase_subset _ _).trans sub, le⟩))
  rcases lt_or_ge b #M with many | few
  · refine .inr ⟨M, sub, many, fun v hv w hw ne vw => ?_⟩
    have : cover M ⊆ cover (M.erase v) := fun p hp => by
      obtain ⟨mem, z, hz, pz⟩ := mem_filter.1 hp
      by_cases eq : z = v
      · exact mem_filter.2 ⟨mem, w, mem_erase.2 ⟨ne.symm, hw⟩, h.trans mem (sub hv) (sub hw) (eq ▸ pz) vw⟩
      · exact mem_filter.2 ⟨mem, z, mem_erase.2 ⟨eq, hz⟩, pz⟩
    have := card_le_card this
    have := needed v hv
    omega
  let χ : Marks Ω := fun p => if p ∈ M then some u else none
  have number := card_placements_le (χ := χ) (κ := {M : Finset Ω // #M ≤ b}) (fun ρ => ⟨M.map ρ.toEmbedding, by simpa⟩)
    fun ρ ρ' same => funext fun p => if_congr (by simpa using congr(p ∈ $same.1)) rfl rfl
  refine .inl ⟨χ, (card_le_card (t := M) fun p => by simp [χ]).trans few, number.trans hN, fun L' le stable p hp => ?_⟩
  have old : L'.classOf p ⊆ L.classOf u := classOf_eq hp ▸ classOf_mono (le.trans (L.mark_le χ)) p
  by_cases covered : ∃ q ∈ L'.classOf p, q ∈ cover M
  · -- The marks are preserved, so the whole new class is covered.
    obtain ⟨q, hq, mem⟩ := covered
    obtain ⟨-, v, hv, qv⟩ := mem_filter.1 mem
    have inside : L'.classOf p ⊆ cover (M.erase v) ∪ L.classOf u ∩ D v := fun z hz => by
      obtain ⟨σ, hσ, rfl⟩ := mem_classOf.1 ((classOf_eq hq).symm ▸ hz)
      obtain ⟨τ, hτ, agree⟩ := stable.extendTo hσ (subset_insert v _) ((card_insert_le _ _).trans hk)
      have marked : τ v ∈ M := by simpa [χ, hv] using (le hτ).2 v (by simp)
      have moved : σ q ∈ D (τ v) := agree q (by simp) ▸ (h.invariant (le hτ).1 v (by simp) q (by simp)).2 qv
      by_cases eq : τ v = v
      · exact mem_union_right _ (mem_inter.2 ⟨old hz, eq ▸ moved⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨old hz, τ v, mem_erase.2 ⟨eq, marked⟩, moved⟩)
    have := (card_le_card inside).trans (card_union_le _ _)
    have := needed v hv
    have := h.minority v (sub hv)
    omega
  · have apart : Disjoint (L'.classOf p) (cover M) := disjoint_left.2 fun q hq mem => covered ⟨q, hq, mem⟩
    have : #(L'.classOf p ∪ cover M) ≤ _ := card_le_card (union_subset old (filter_subset _ _))
    rw [card_union_of_disjoint apart] at this
    omega

/-! ## Using the domains -/

/-- **Exchanging domains** (Lemma 14.6 of `key-agreement-from-symmetric-actions`). Any three domains can be moved onto any three, while a few
points outside them stay fixed. -/
theorem exchange (h : L.HasDomains C e D) (stable : L.Stable k) {u' v' w' : Ω} (mem : ∀ p ∈ [u, v, w, u', v', w'], p ∈ C)
    (apart : u ∉ D v ∧ u ∉ D w ∧ v ∉ D w) (apart' : u' ∉ D v' ∧ u' ∉ D w' ∧ v' ∉ D w')
    (outside : ∀ p ∈ F, ∀ z ∈ [u, v, w, u', v', w'], p ∉ D z) (small : #F + 2 ≤ e)
    (fits : #(F ∪ (D u ∪ D v ∪ D w)) ≤ k) :
    ∃ σ : Perm Ω, L.Holds (F ∪ (D u ∪ D v ∪ D w)) σ ∧ (∀ p ∈ F, σ p = p) ∧ σ u = u' ∧ σ v = v' ∧ σ w = w' := by
  simp only [List.forall_mem_cons] at mem outside
  obtain ⟨hu, hv, hw, hu', hv', hw', -⟩ := mem
  have one := card_insert_le u F
  have two := card_insert_le v (insert u F)
  obtain ⟨σ₁, h₁, agree₁, eq₁⟩ := h.extend (L.one F) (by omega) u hu u' hu' fun p hp =>
    ⟨(outside p hp).1, (outside p hp).2.2.2.1⟩
  replace agree₁ : ∀ p ∈ F, σ₁ p = p := agree₁
  obtain ⟨σ₂, h₂, agree₂, eq₂⟩ := h.extend h₁ (by omega) v hv v' hv' (by grind)
  obtain ⟨σ₃, h₃, agree₃, eq₃⟩ := h.extend h₂ (by omega) w hw w' hw' (by grind)
  obtain ⟨σ, holds, agree⟩ := stable.extendTo h₃
    (by simp +contextual [subset_iff, h.self_mem u hu, h.self_mem v hv, h.self_mem w hw]) fits
  exact ⟨σ, holds, by grind, by grind, by grind, by grind⟩

/-- A class that meets one domain meets them all. -/
theorem card_le_classOf [Fintype Ω] (h : L.HasDomains C e D) (stable : L.Stable k) (hk : 2 ≤ k) (sub : M ⊆ C)
    (apart : ∀ v ∈ M, ∀ w ∈ M, v ≠ w → v ∉ D w) (hu : u ∈ C) {p : Ω} (hp : p ∈ D u) : #M ≤ #(L.classOf p) := by
  have meets (v) (hv : v ∈ M) : ∃ q ∈ L.classOf p, q ∈ D v := by
    obtain ⟨σ, hσ, -, rfl⟩ := h.extend (L.one ∅) (Nat.zero_le e) u hu v (sub hv) (by simp)
    obtain ⟨τ, hτ, agree⟩ := stable.extendTo hσ (subset_insert p _) ((card_insert_le _ _).trans hk)
    exact ⟨τ p, hτ.mem_classOf (by simp), agree u (by simp) ▸ (h.invariant hτ u (by simp) p (by simp)).2 hp⟩
  choose! q inClass inDomain using meets
  refine card_le_card_of_injOn q (fun v hv => inClass v hv) fun v hv w hw eq => by_contra fun ne => ?_
  exact disjoint_left.1 (h.disjoint v (sub hv) w (sub hw) (apart v hv w hw ne)) (inDomain v hv) (eq ▸ inDomain w hw)

/-- Among three disjoint domains, one avoids any two points. -/
theorem exists_third (h : L.HasDomains C e D) (sub : M ⊆ C) (apart : ∀ v ∈ M, ∀ w ∈ M, v ≠ w → v ∉ D w) (many : 2 < #M)
    (u v : Ω) : ∃ w ∈ C, u ∉ D w ∧ v ∉ D w := by
  have one (p : Ω) : #{w ∈ M | p ∈ D w} ≤ 1 := card_le_one.2 fun w hw w' hw' => by_contra fun ne => by
    rw [mem_filter] at hw hw'
    exact disjoint_left.1 (h.disjoint w (sub hw.1) w' (sub hw'.1) (apart w hw.1 w' hw'.1 ne)) hw.2 hw'.2
  by_contra none
  have : M ⊆ {w ∈ M | u ∈ D w} ∪ {w ∈ M | v ∈ D w} := fun w hw => by
    have := sub hw
    simp only [mem_union, mem_filter]
    grind
  have := (card_le_card this).trans ((card_union_le _ _).trans (Nat.add_le_add (one u) (one v)))
  omega

end HasDomains
end AnyHardCode.LocalMaps
