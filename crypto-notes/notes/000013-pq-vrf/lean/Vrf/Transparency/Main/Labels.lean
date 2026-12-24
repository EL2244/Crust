import Vrf.Transparency.Statement.Labels
/-! # Proofs of Lemma 1 and its corollary -/
namespace Vrf.Transparency

theorem label_bijective {K F : Type} [Field F] (E : K → Equiv.Perm F) (g : Gen K F) : (label E g).Bijective := by
  have h : Function.Bijective fun u : F => (g.α : F) * u + g.β :=
    ((Units.mulLeft g.α).trans (Equiv.addRight g.β)).bijective
  unfold label
  split
  · exact (E g.k).symm.bijective.comp h
  · exact (E g.k).bijective.comp h

theorem blockLabel_bijective {K B : Type} [AddCommGroup B] (E : K → Equiv.Perm B) (g : BlockGen K B) :
    (blockLabel E g).Bijective := (E g.k).bijective.comp (Equiv.addRight g.β).bijective

theorem Exact.keeps {U : Type} {L L' : U → U} {R : U → U → Prop} (h : Exact L L' R) : Keeps L L' R := by
  intro y y' r u
  obtain ⟨v, rfl, rfl⟩ := (h.2.2 y y').1 r
  rw [h.1.1.eq_iff, h.2.1.1.eq_iff]

theorem row_iff {K F : Type} [Field F] [CharP F 2] (E : K → Equiv.Perm F) (o e : Gen K F) (ho : o.odd = true)
    (he : e.odd = false) (yo ye : F) : Row E o e yo ye ↔ ∃ u, label E o u = yo ∧ label E e u = ye := by
  have key : ∀ u, E e.k (gamma o e * E o.k (label E o u) + delta o e) = label E e u := by
    intro u
    simp only [label, ho, he, if_true, Equiv.apply_symm_apply, delta, gamma, Bool.false_eq_true, if_false]
    congr 1
    have := o.α.ne_zero
    have h2 := CharTwo.add_self_eq_zero ((e.α : F) / o.α * o.β)
    have : (e.α : F) / o.α * (o.α * u) = e.α * u := by field_simp
    linear_combination h2 + this
  obtain ⟨v, rfl⟩ := (label_bijective E o).2 yo
  rw [Row, key]
  exact ⟨fun h => ⟨v, rfl, h.symm⟩, fun ⟨u, h, h'⟩ => by rw [← h', (label_bijective E o).1 h]⟩

theorem exact_label {K F : Type} [Field F] [CharP F 2] (E : K → Equiv.Perm F) (g g' : Gen K F) (h : g.odd ≠ g'.odd) :
    Exact (label E g) (label E g') (Rotates E g g') := by
  refine ⟨label_bijective E g, label_bijective E g', fun y y' => ?_⟩
  cases hg : g.odd <;> cases hg' : g'.odd <;> simp_all [Rotates]
  · rw [row_iff E g' g hg' hg]; simp [and_comm]
  · exact row_iff E g g' hg hg' y y'

theorem exact_block {K B : Type} [AddCommGroup B] (h2 : ∀ a : B, a + a = 0) (E : K → Equiv.Perm B) (g g' : BlockGen K B) :
    Exact (blockLabel E g) (blockLabel E g') (BlockRotates E g g') := by
  refine ⟨blockLabel_bijective E g, blockLabel_bijective E g', fun y y' => ?_⟩
  obtain ⟨v, rfl⟩ := (blockLabel_bijective E g).2 y
  obtain ⟨v', rfl⟩ := (blockLabel_bijective E g').2 y'
  have : v + g.β + (v' + g'.β) + (g.β + g'.β) = v - v' := by
    rw [sub_eq_add_neg, neg_eq_of_add_eq_zero_right (h2 v')]
    calc _ = v + v' + (g.β + g.β) + (g'.β + g'.β) := by abel
      _ = _ := by rw [h2, h2, add_zero, add_zero]
  simp only [BlockRotates, blockLabel, Equiv.symm_apply_apply, this, sub_eq_zero, Equiv.apply_eq_iff_eq, add_left_inj]
  exact ⟨fun h => ⟨v, rfl, h⟩, fun ⟨u, h, h'⟩ => h.symm.trans h'⟩

theorem Keeps.carries {U Y : Type} {L L' : U → Y} {R : Y → Y → Prop} (h : Keeps L L' R) : Carries L L' R := by
  intro V old new rows s pass u
  by_cases ho : old (L u) = none
  · by_contra hn
    obtain ⟨r, hr, e⟩ := List.mem_map.1 ((s.new_list (L' u)).1 (by rwa [ho] at hn))
    have := (h _ _ (pass r hr) u).2 e.symm
    exact hn (by rw [← e, s.leaves r hr, this])
  · obtain ⟨r, hr, e⟩ := List.mem_map.1 ((s.old_list (L u)).1 ho)
    rw [(h _ _ (pass r hr) u).1 e.symm, s.leaves r hr, e]

theorem lemma1 : Lemma1 := fun _ _ _ _ E g g' h => ⟨(exact_label E g g' h).keeps, exact_label E g g' h⟩
theorem lemma1_block : Lemma1Block := fun _ _ _ h E g g' => ⟨(exact_block h E g g').keeps, exact_block h E g g'⟩
theorem presence : Presence := fun _ _ _ _ _ E g g' H =>
  Keeps.carries fun y y' r x => (exact_label E g g' r.1).keeps y y' r (H x)
theorem presence_block : PresenceBlock := fun _ _ _ _ h E g g' pad =>
  Keeps.carries fun y y' r x => (exact_block h E g g').keeps y y' r (pad x)
theorem distinct : Distinct := ⟨fun _ _ _ E g => (label_bijective E g).1, fun _ _ _ E g => (blockLabel_bijective E g).1⟩

end Vrf.Transparency
