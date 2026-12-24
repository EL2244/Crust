import NodeHiding.ByteGames
/-! The ledger rule with splices and mints lets pass what the plain rule lets pass (chains, box); releases name plans. -/
namespace NodeHiding.HidingResults
open PrunedLedger
variable {U : ℕ} (P : Params) (R : Rec U)
theorem plain_mined (cm B ch) (h : Rules P ch ∧ ∀ x ∈ forms ch, ∃ i ∈ B.v, ∀ j < x.2.eff.c, x.2.inst P i.an j ∈ B.v) :
    Mined P R cm B ch := ⟨⟨h.1.1, h.1.2.1, fun x m => .inl (h.1.2.2.1 x m), h.1.2.2.2⟩, fun x m => .inl (.inl
      ⟨fun e => by have := (h.1.2.2.1 x m).1; have a := this.2.2.1; have b := this.1; rw [e] at a; simp at a; omega,
        fun j l => (h.2 x m).elim fun _ q => ⟨_, q.2 j l, rfl⟩⟩)⟩

theorem plain_box (B : Box) (H x w D) (h : (.pub, [x.id]) :: w.calls P H x ⊆ D ∧ V P H x w) :
    (B.addV P H x w D).v = x :: B.v := by rw [Box.addV, if_pos (.inl h)]

/-- the names are valid: releases name plans, at the start and after each pair with valid names -/
theorem release_names : let Inv := fun R : Rec U => ∀ r ∈ R.rels, r.1 < R.plans.length
    Inv ⟨[], [], [], [], [], []⟩ ∧ (Inv R → ∀ t, ∀ N ∈ R.outs t, (R.note t N).isSome) ∧
    ∀ m r, Inv R → (∀ p ch ℓ fee, m = .release p ch ℓ fee → (R.note false (.change p fee)).isSome) → Inv (R.after m r) := by
  refine ⟨nofun, fun i t N m => ?_, fun m r i v => ?_⟩
  · obtain ⟨r, a, b⟩ := List.mem_flatMap.mp m
    have := i r a
    rcases List.mem_cons.mp b with rfl | b
    · simpa [Rec.note] using this
    · obtain ⟨j, c, rfl⟩ := List.mem_map.mp b
      simpa [Rec.note, this] using c
  · unfold Rec.after
    split <;> try exact i
    · exact fun r a => (i r a).trans_le (by simp)
    · exact List.forall_mem_cons.2 ⟨by simpa [Rec.note] using v _ _ _ _ rfl, i⟩
end NodeHiding.HidingResults
