import Shared.Complexity.PermGroups.Defs

/-! Invariant sets, orbits and pointwise stabilizers. -/

noncomputable section

namespace PermGroups

open Pointwise

variable {A X : Type} [Group A] [MulAction A X] {G H : Subgroup A} {W W' S S' : Finset X} {g : A} {p q : X}

theorem Invariant.mono (h : Invariant G W) (le : H ≤ G) : Invariant H W := fun g hg => h g (le hg)

theorem Invariant.smul_mem_iff (h : Invariant G W) (hg : g ∈ G) : g • p ∈ W ↔ p ∈ W :=
  ⟨fun hp => by simpa using h _ (G.inv_mem hg) _ hp, h g hg p⟩

theorem invariant_empty : Invariant G (∅ : Finset X) := by simp [Invariant]

theorem invariant_univ [Fintype X] : Invariant G (Finset.univ : Finset X) := by simp [Invariant]

section
variable [DecidableEq X]

theorem Invariant.smul_eq (h : Invariant G W) (hg : g ∈ G) : g • W = W :=
  MulAction.mem_stabilizer_finset'.2 (h g hg)

theorem invariant_iff_le_stabilizer : Invariant G W ↔ G ≤ MulAction.stabilizer A W :=
  ⟨fun h _ hg => h.smul_eq hg, fun h _ hg => MulAction.mem_stabilizer_finset'.1 (h hg)⟩

theorem Invariant.union (h : Invariant G W) (h' : Invariant G W') : Invariant G (W ∪ W') := fun g hg p => by
  simp [h.smul_mem_iff hg, h'.smul_mem_iff hg]

theorem Invariant.inter (h : Invariant G W) (h' : Invariant G W') : Invariant G (W ∩ W') := fun g hg p => by
  simp [h.smul_mem_iff hg, h'.smul_mem_iff hg]

theorem Invariant.sdiff (h : Invariant G W) (h' : Invariant G W') : Invariant G (W \ W') := fun g hg p => by
  simp [h.smul_mem_iff hg, h'.smul_mem_iff hg]

end

theorem fixing_le : fixing G S ≤ G := inf_le_left

theorem fixing_mono (le : H ≤ G) (sub : S' ⊆ S) : fixing H S ≤ fixing G S' := fun _ h =>
  mem_fixing.2 ⟨le (mem_fixing.1 h).1, fun p hp => (mem_fixing.1 h).2 p (sub hp)⟩

/-- The kernel on an invariant set is a normal subgroup. -/
theorem Invariant.conj_mem_fixing (h : Invariant G S) (hg : g ∈ G) {k : A} (hk : k ∈ fixing G S) :
    g * k * g⁻¹ ∈ fixing G S :=
  mem_fixing.2 ⟨G.mul_mem (G.mul_mem hg (fixing_le hk)) (G.inv_mem hg), fun p hp => by
    rw [mul_smul, mul_smul, (mem_fixing.1 hk).2 _ (h _ (G.inv_mem hg) p hp), smul_inv_smul]⟩

variable [Fintype X]

theorem coe_orb (G : Subgroup A) (p : X) : (orb G p : Set X) = MulAction.orbit G p := Set.ext fun _ =>
  ⟨fun h => let ⟨g, hg, h⟩ := mem_orb.1 h; ⟨⟨g, hg⟩, h⟩, fun ⟨g, h⟩ => mem_orb.2 ⟨g.1, g.2, h⟩⟩

theorem smul_mem_orb (hg : g ∈ G) : g • p ∈ orb G p := mem_orb.2 ⟨g, hg, rfl⟩

@[simp] theorem mem_orb_self : p ∈ orb G p := mem_orb.2 ⟨1, G.one_mem, one_smul ..⟩

theorem invariant_orb : Invariant G (orb G p) := fun g hg q hq => by
  obtain ⟨h, hh, rfl⟩ := mem_orb.1 hq
  exact mem_orb.2 ⟨g * h, G.mul_mem hg hh, mul_smul ..⟩

theorem Invariant.orb_subset (h : Invariant G W) (hp : p ∈ W) : orb G p ⊆ W := fun q hq => by
  obtain ⟨g, hg, rfl⟩ := mem_orb.1 hq
  exact h g hg p hp

theorem orb_mono (le : H ≤ G) : orb H p ⊆ orb G p := (invariant_orb.mono le).orb_subset mem_orb_self

theorem mem_orb_symm (h : q ∈ orb G p) : p ∈ orb G q := by
  obtain ⟨g, hg, rfl⟩ := mem_orb.1 h
  exact mem_orb.2 ⟨g⁻¹, G.inv_mem hg, inv_smul_smul ..⟩

theorem orb_eq (h : q ∈ orb G p) : orb G q = orb G p :=
  le_antisymm (invariant_orb.orb_subset h) (invariant_orb.orb_subset (mem_orb_symm h))

theorem card_orb_pos : 0 < (orb G p).card := Finset.card_pos.2 ⟨p, mem_orb_self⟩

end PermGroups
