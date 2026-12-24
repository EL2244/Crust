import MappingClasses.Arcs.Defs
import MappingClasses.Cover.Lifts
import MappingClasses.Cover.Weight

/-!
# First facts about arcs

A permutation `φ` of the cusps takes the chord `a` to `φ • a`, and `a.swap` is the reverse of `a`. Lifts of classes
respect all relations between arcs. An arc system is best studied through the set of all its lifts, in which no two
chords cross. We call this set a *lifted system*.
-/

noncomputable section

namespace MappingClasses

open Equiv

theorem smul_chord (φ : Perm Cusp) (a : Chord) : φ • a = (φ a.1, φ a.2) := rfl

namespace Triangulation

/-- All lifts, in both directions, of the arcs in `A`. -/
def arcs (T : Triangulation) (A : Set Chord) : Set Chord := {b | ∃ a ∈ A, T.SameArc a b ∨ T.SameArc a.swap b}

/-- `E` consists of all lifts, in both directions, of an arc system. -/
structure IsLiftedSystem (T : Triangulation) (E : Set Chord) : Prop where
  ne : ∀ {x y}, (x, y) ∈ E → x ≠ y
  swap_mem : ∀ {x y}, (x, y) ∈ E → (y, x) ∈ E
  apply_mem : ∀ {x y γ}, γ ∈ T.deck → (x, y) ∈ E → (γ x, γ y) ∈ E
  not_linked : ∀ {x y u v}, (x, y) ∈ E → (u, v) ∈ E → ¬ Linked x y u v

variable {T T' : Triangulation} {φ γ : Perm Cusp} {a b c a' b' : Chord} {A B E : Set Chord} {x y u v : Cusp}

/-! ## Lifts of one arc -/

theorem sameArc_iff : T.SameArc a b ↔ ∃ γ ∈ T.deck, γ • a = b := by simp only [SameArc, smul_chord, Prod.ext_iff]

theorem orbit_eq_iff_sameArc : MulAction.orbit T.deck a = MulAction.orbit T.deck b ↔ T.SameArc a b := by
  rw [eq_comm, MulAction.orbit_eq_iff]
  simp [MulAction.mem_orbit_iff, sameArc_iff]

theorem SameArc.refl (a : Chord) : T.SameArc a a := orbit_eq_iff_sameArc.1 rfl

theorem SameArc.symm (h : T.SameArc a b) : T.SameArc b a := orbit_eq_iff_sameArc.1 (orbit_eq_iff_sameArc.2 h).symm

theorem SameArc.trans (h : T.SameArc a b) (h' : T.SameArc b c) : T.SameArc a c :=
  orbit_eq_iff_sameArc.1 ((orbit_eq_iff_sameArc.2 h).trans (orbit_eq_iff_sameArc.2 h'))

theorem SameArc.swap (h : T.SameArc a b) : T.SameArc a.swap b.swap :=
  let ⟨γ, mem, h₁, h₂⟩ := h
  ⟨γ, mem, h₂, h₁⟩

theorem SameArc.ne (h : T.SameArc a b) (ne : a.1 ≠ a.2) : b.1 ≠ b.2 :=
  let ⟨γ, _, h₁, h₂⟩ := h
  h₁ ▸ h₂ ▸ γ.injective.ne ne

theorem sameArc_smul (hγ : γ ∈ T.deck) (a : Chord) : T.SameArc a (γ • a) := ⟨γ, hγ, rfl, rfl⟩

theorem SameArc.map (h : T.SameArc a b) (hφ : IsLift T T' φ) : T'.SameArc (φ • a) (φ • b) :=
  let ⟨_, mem, h₁, h₂⟩ := h
  ⟨_, hφ.conj_mem mem, by simp [h₁], by simp [h₂]⟩

theorem sameArc_smul_iff (hφ : IsLift T T' φ) : T'.SameArc (φ • a) (φ • b) ↔ T.SameArc a b :=
  ⟨fun h => by simpa using h.map hφ.inv, (·.map hφ)⟩

/-- No arc is its own reverse. -/
theorem not_sameArc_swap (ne : a.1 ≠ a.2) : ¬ T.SameArc a a.swap := fun ⟨_, mem, h₁, h₂⟩ =>
  ne (eq_of_deck_swap mem h₁ h₂)

theorem SameArc.weight_eq (h : T.SameArc a b) : weight a.1 a.2 = weight b.1 b.2 := by
  obtain ⟨γ, mem, h₁, h₂⟩ := h
  rw [← h₁, ← h₂, modular.weight_apply (deck_le_modular mem)]

theorem SameArc.farey (h : T.SameArc a b) (edge : Farey a.1 a.2) : Farey b.1 b.2 :=
  let ⟨_, mem, h₁, h₂⟩ := h
  h₁ ▸ h₂ ▸ edge.map (deck_le_modular mem)

/-- The deck group acts freely on the lifts of an arc. -/
theorem injOn_smul_chord (T : Triangulation) (ne : a.1 ≠ a.2) : Set.InjOn (fun γ : Perm Cusp => γ • a) T.deck :=
  fun _ hγ _ hδ h => deck_ext (T := T) hγ hδ ne (congrArg Prod.fst h) (congrArg Prod.snd h)

/-! ## Arcs that do not cross -/

theorem Apart.not_linked (h : T.Apart a b) : ¬ Linked a.1 a.2 b.1 b.2 := h 1 (one_mem _)

theorem Apart.symm (h : T.Apart a b) : T.Apart b a := fun γ mem linked =>
  h γ⁻¹ (inv_mem mem) (by simpa using (preservesOrder_of_mem (inv_mem mem)).linked linked.symm)

theorem Apart.swap_left (h : T.Apart a b) : T.Apart a.swap b := fun γ mem linked => h γ mem linked.swap_left

theorem Apart.swap_right (h : T.Apart a b) : T.Apart a b.swap := h.symm.swap_left.symm

theorem Apart.congr_right (h : T.Apart a b) (hb : T.SameArc b b') : T.Apart a b' := by
  obtain ⟨δ, hδ, rfl⟩ := sameArc_iff.1 hb
  exact fun γ hγ => h (γ * δ) (mul_mem hγ hδ)

theorem Apart.congr (h : T.Apart a b) (ha : T.SameArc a a') (hb : T.SameArc b b') : T.Apart a' b' :=
  ((h.congr_right hb).symm.congr_right ha).symm

theorem Apart.map (h : T.Apart a b) (hφ : IsLift T T' φ) : T'.Apart (φ • a) (φ • b) := fun _ mem linked =>
  h _ (hφ.inv_conj_mem mem) (by simpa using hφ.inv.linked_iff.2 linked)

theorem apart_smul_iff (hφ : IsLift T T' φ) : T'.Apart (φ • a) (φ • b) ↔ T.Apart a b :=
  ⟨fun h => by simpa using h.map hφ.inv, (·.map hφ)⟩

theorem apart_of_farey (ha : Farey a.1 a.2) (hb : Farey b.1 b.2) : T.Apart a b := fun _ mem =>
  ha.not_linked (hb.map (deck_le_modular mem))

/-! ## Simple arcs and arc systems -/

theorem IsArc.swap (h : T.IsArc a) : T.IsArc a.swap := ⟨h.ne.symm, h.apart.swap_left.swap_right⟩

theorem IsArc.congr (h : T.IsArc a) (same : T.SameArc a b) : T.IsArc b := ⟨same.ne h.ne, h.apart.congr same same⟩

theorem IsArc.map (h : T.IsArc a) (hφ : IsLift T T' φ) : T'.IsArc (φ • a) := ⟨φ.injective.ne h.ne, h.apart.map hφ⟩

theorem isArc_smul_iff (hφ : IsLift T T' φ) : T'.IsArc (φ • a) ↔ T.IsArc a :=
  ⟨fun h => by simpa using h.map hφ.inv, (·.map hφ)⟩

theorem isArc_of_farey (h : Farey a.1 a.2) : T.IsArc a := ⟨h.ne, apart_of_farey h h⟩

theorem IsArc.isArcSystem (h : T.IsArc a) : T.IsArcSystem {a} := ⟨by simpa using h.ne, by simpa using h.apart⟩

theorem IsArcSystem.isArc (h : T.IsArcSystem A) (ha : a ∈ A) : T.IsArc a := ⟨h.ne a ha, h.apart a ha a ha⟩

theorem IsArcSystem.mono (h : T.IsArcSystem B) (sub : A ⊆ B) : T.IsArcSystem A :=
  ⟨fun a ha => h.ne a (sub ha), fun a ha b hb => h.apart a (sub ha) b (sub hb)⟩

theorem IsArcSystem.union (hA : T.IsArcSystem A) (hB : T.IsArcSystem B) (h : ∀ a ∈ A, ∀ b ∈ B, T.Apart a b) :
    T.IsArcSystem (A ∪ B) := by
  refine ⟨fun a ha => ha.elim (hA.ne a) (hB.ne a), ?_⟩
  rintro a (ha | ha) b (hb | hb)
  exacts [hA.apart a ha b hb, h a ha b hb, (h b hb a ha).symm, hB.apart a ha b hb]

protected theorem IsArcSystem.insert (hA : T.IsArcSystem A) (ha : T.IsArc a) (h : ∀ b ∈ A, T.Apart a b) :
    T.IsArcSystem (insert a A) :=
  ha.isArcSystem.union hA fun _ (eq : _ = a) => eq ▸ h

/-! ## All the lifts of a system -/

theorem subset_arcs : A ⊆ T.arcs A := fun a ha => ⟨a, ha, .inl (.refl a)⟩

theorem arcs_mono (h : A ⊆ B) : T.arcs A ⊆ T.arcs B := fun _ ⟨a, ha, same⟩ => ⟨a, h ha, same⟩

theorem swap_mem_arcs (h : a ∈ T.arcs A) : a.swap ∈ T.arcs A :=
  let ⟨b, hb, same⟩ := h
  ⟨b, hb, same.symm.imp SameArc.swap SameArc.swap⟩

theorem SameArc.mem_arcs (same : T.SameArc a b) (h : a ∈ T.arcs A) : b ∈ T.arcs A :=
  let ⟨c, hc, k⟩ := h
  ⟨c, hc, k.imp (·.trans same) (·.trans same)⟩

theorem smul_mem_arcs_image (hφ : IsLift T T' φ) : φ • a ∈ T'.arcs ((φ • ·) '' A) ↔ a ∈ T.arcs A :=
  Set.exists_mem_image.trans <| exists_congr fun b => and_congr_right fun _ =>
    or_congr (sameArc_smul_iff hφ) (sameArc_smul_iff (a := b.swap) hφ)

theorem forall_apart_iff : (∀ b ∈ A, T.Apart a b) ↔ ∀ b ∈ T.arcs A, ¬ Linked a.1 a.2 b.1 b.2 := by
  refine ⟨?_, fun h b hb γ mem => h _ ((sameArc_smul mem b).mem_arcs (subset_arcs hb))⟩
  rintro h b ⟨c, hc, same | same⟩
  exacts [((h c hc).congr_right same).not_linked, ((h c hc).swap_right.congr_right same).not_linked]

theorem apart_of_mem_arcs (h : ∀ b ∈ A, T.Apart a b) (hb : b ∈ T.arcs A) : T.Apart a b := fun _ mem =>
  forall_apart_iff.1 h _ ((sameArc_smul mem b).mem_arcs hb)

/-- The lifts of an arc system form a lifted system. -/
theorem IsArcSystem.lifted (h : T.IsArcSystem A) : T.IsLiftedSystem (T.arcs A) where
  ne := fun ⟨a, ha, same⟩ => same.elim (·.ne (h.ne a ha)) (·.ne (h.ne a ha).symm)
  swap_mem := swap_mem_arcs
  apply_mem {x y _} mem := (sameArc_smul mem (x, y)).mem_arcs
  not_linked h₁ h₂ := forall_apart_iff.1 (fun b hb => (apart_of_mem_arcs (h.apart b hb) h₁).symm) _ h₂

theorem IsLiftedSystem.apart (h : T.IsLiftedSystem E) (miss : ∀ w ∈ E, ¬ Linked a.1 a.2 w.1 w.2) (hb : b ∈ E) :
    T.Apart a b := fun _ mem => miss _ (h.apply_mem mem hb)

theorem IsLiftedSystem.isArcSystem (h : T.IsLiftedSystem E) : T.IsArcSystem E :=
  ⟨fun _ => h.ne, fun _ ha _ => h.apart fun _ => h.not_linked ha⟩

theorem IsLiftedSystem.mem_of_sameArc (h : T.IsLiftedSystem E) (same : T.SameArc a b) (ha : a ∈ E) : b ∈ E := by
  obtain ⟨γ, mem, rfl⟩ := sameArc_iff.1 same
  exact h.apply_mem mem ha

theorem IsLiftedSystem.arcs_subset (h : T.IsLiftedSystem E) (sub : A ⊆ E) : T.arcs A ⊆ E := by
  rintro b ⟨a, ha, same | same⟩
  exacts [h.mem_of_sameArc same (sub ha), h.mem_of_sameArc same (h.swap_mem (sub ha))]

end Triangulation

end MappingClasses
