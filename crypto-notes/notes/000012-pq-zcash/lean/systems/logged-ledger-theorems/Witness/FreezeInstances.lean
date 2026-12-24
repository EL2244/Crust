import Witness.SeamToy
/-! The relation of a group and the premise of freezing hold on the seam toy: a mint to a 2-of-3 file, spent by a request of three slots. -/
open TapeTheorems
namespace BranchLedgers.Toy
open Par
/-- The second group has a witness in range, with a real input. -/
theorem rel_met : ∃ w, Rel (stmt V.ch V.ms f) 1 (r.ports (90 + ·) 8 1) (1, 10) w ∧ w.Rng f ∧ (w.ins 0).real = true :=
  (wits 1 (by decide)).imp fun w h => ⟨h.1, h.2, by
    have e := hh_inj (h.1.y0 0 (by decide))
    cases c : (w.ins 0).real
    · simp only [Wit.ycall, c] at e; cases e
    · rfl⟩
/-- The chain before the spend, with the note and its file named. -/
def before : View P := ⟨8, [], V.ms, [], [o0], [φ]⟩
/-- The request, with different coins at a slot's tries. -/
def job : Job P := ⟨r, 8, 1, [], [], [], fun i t => 100 * i + t, id, id⟩
theorem premise (Hon) : job.Premise before Hon :=
  ⟨⟨ok, seated, by decide, by decide, by decide, ⟨2, rfl, by decide⟩, by decide, by decide,
    fun _ _ _ h => ⟨0, 1, by decide, rfl, by rw [(ins h).2]; exact List.mem_cons_self⟩,
    fun _ _ _ _ _ _ h h' _ => (ins h).1.trans (ins h').1.symm⟩, by decide,
    fun _ _ _ h => ⟨(ins h).2 ▸ List.mem_cons_self, List.mem_cons_self⟩, fun _ _ _ _ _ h => (nomatch h), fun _ h => nomatch h⟩
/-- The premise and all other hypotheses of `Fm.frz` hold together, with no theft and no repeated coin; so the job succeeds. -/
theorem succeeds (Hon) : job.Premise before Hon ∧ job.Succeeds before := by
  refine ⟨premise Hon, Classical.byContradiction fun n => ?_⟩
  have short : NoColl (fun x => P.bits (P.h x)) (before.short ++ job.short before) := s1 (by decide +kernel)
  rcases G.frz (V := before) v1 (fun _ _ h => by simp [F, slots, before, View.ch] at h)
    ⟨fun _ h => (nomatch h), fun _ h => (nomatch h), rng.named, rng.files⟩ job (nc _)
    (fun a ha b hb => short a (List.mem_filter.1 ha).1 b (List.mem_filter.1 hb).1) (List.Subset.refl _) (List.Subset.refl _) Hon ⟨premise Hon, n⟩ with
    ⟨_, -, _, -, -, _, h, -⟩ | ⟨_, -, _, -, _, -, a, b⟩
  exacts [(nomatch h), a (Nat.add_left_cancel b)]
/-- With one coin at all tries the search fails, so freezing occurs. -/
theorem freezes (Hon) : Job.Frz before {job with seq := fun _ _ => 0} Hon :=
  ⟨{premise Hon with}, fun ⟨_, h, _⟩ => nomatch h.symm.trans (by decide +kernel : Job.s before {job with seq := fun _ _ => 0} = none)⟩
/-- There all hypotheses of `Fm.frz` hold. -/
theorem frz_applies (Hon) : before.Thf Hon ∨ Job.Repeat before {job with seq := fun _ _ => 0} := by
  have short : NoColl (fun x => P.bits (P.h x)) (before.short ++ Job.short before {job with seq := fun _ _ => 0}) := s1 (by decide +kernel)
  exact G.frz (V := before) v1 (fun _ _ h => by simp [F, slots, before, View.ch] at h)
    ⟨fun _ h => (nomatch h), fun _ h => (nomatch h), rng.named, rng.files⟩ _ (nc _)
    (fun a ha b hb => short a (List.mem_filter.1 ha).1 b (List.mem_filter.1 hb).1) (List.Subset.refl _) (List.Subset.refl _) Hon (freezes Hon)
end BranchLedgers.Toy
#print axioms BranchLedgers.Toy.rel_met
#print axioms BranchLedgers.Toy.succeeds
#print axioms BranchLedgers.Toy.freezes
#print axioms BranchLedgers.Toy.frz_applies
