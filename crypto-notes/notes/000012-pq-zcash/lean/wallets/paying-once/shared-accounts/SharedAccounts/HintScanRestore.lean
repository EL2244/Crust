import SharedAccounts.HintExample
/-! Instance of heads_see (so of of_hit, hint_rel, see_live, found_tx): two found presses leave hintRelease; seed 11 restores by scan key and See. -/
namespace LedgerRules.Safe.GateInstances
open LedgerRules.ChainCircuits LedgerRules.Safe.Demo LedgerRules.Safe.SetupScenes List Fam
set_option maxRecDepth 100000
set_option maxHeartbeats 40000
theorem sH_of : sH.all (fun s => s.1.Lf.all fun f => (f.1.sd == 11 || f.1.sd == 12) && f.1.q == s.2.q && f.1.b == s.2.b && f.1.nk == s.2.nk) = true := by decide +kernel
theorem rowMem : ((E0 11).T.at? 1).isSome = true := by decide +kernel
theorem hint_run {d f y} (h : hint_found 0 d f = some y) : let g : GateRun E0 := ⟨d, aF d, 1, .found f.q f.b f.nk ([], []), y⟩; (E0 g.sd).m = xm ∧
    ((E0 g.sd).off 149 = false ∧ (E0 g.sd).off 128 = false) ∧ hintRelease o (E0 g.sd) hw g.sd g.act g.br g.a = some g.y := ⟨rfl, ⟨rfl, rfl⟩, h⟩
attribute [local irreducible] mix End ChainCircuits.hit Finds gateRelease hintRelease hint_found see opn Table.at?
theorem inst_restore : ∃ s : Sc, ∃ y ∈ scan s 11, ∃ w x v, gateRelease o (E0 11) 11 { kind := 12, who := w } 1 (.see y.b.toHd) = some (.seen x v) ∧ x.1.avk o 2 11 = s.x.avk o 2 11 := by
  obtain ⟨⟨s, f⟩, e, h⟩ := (Option.any_eq_true _ _).mp sH_ok
  have g := (Option.all_eq_true _ _).mp sH_of _ e
  simp only [okH, Bool.and_eq_true, any_eq_true, all_cons, all_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_true, bne_iff_ne, Option.isSome_iff_exists] at h g
  obtain ⟨⟨⟨⟨⟨⟨p, nc⟩, ⟨⟨⟨mi, sg⟩, v⟩, pl⟩, rt⟩, _⟩, ⟨lb, nb⟩, un⟩, _⟩, ⟨⟨⟨y1, r1⟩, _⟩, _⟩, ⟨⟨⟨y2, r2⟩, _⟩, _⟩, _⟩ := h
  have w := world p nc
  obtain ⟨_, hb⟩ := Option.isSome_iff_exists.1 rowMem
  have bD : s.B ⊆ s.D ++ s.E := fun _ a => mem_append_left _ (mem_append_left _ (mem_append_right _ a))
  simp only [Sc.B, append_subset] at bD
  obtain ⟨⟨⟨_, b⟩, _⟩, b7⟩ := bD
  simp only [shwC, cons_subset, append_subset] at b
  obtain ⟨J, _, jj, _, y, _, _, ye⟩ := ready w mi sg v b.1 b.2.1.2 b.2.2 pl ((climb_val ..).symm.trans rt)
  have l1 : (J.fill o P0 KL 11).label = lab := (congrArg Card.label (join_ok P0_ok jj).1).symm.trans lb
  obtain ⟨a, _, x, u, t⟩ := heads_see (hw := hw) (E := E0) (G := [⟨11, aF 11, 1, .found f.q f.b f.nk ([], []), y1⟩, ⟨12, aF 12, 1, .found f.q f.b f.nk ([], []), y2⟩]) P0_ok ye
    (fun k m => by
      obtain ⟨⟨⟨q, q1⟩, q2⟩, q3⟩ := g k m; rw [q1, q2, q3]
      exact q.elim (fun q => ⟨_, .head _, q.symm, ([], []), rfl⟩) fun q => ⟨_, .tail _ (.head _), q.symm, ([], []), rfl⟩)
    (forall_mem_cons.2 ⟨hint_run r1, forall_mem_cons.2 ⟨hint_run r2, fun _ q => absurd q not_mem_nil⟩⟩) (rows 11) hb
    (fill_own (o := o) P0_ok KL 11 (join_ok P0_ok jj).2.2.1).1 (l1 ▸ b7 (.head _)) (l1 ▸ nb) (l1 ▸ fun f m e => (un f m).resolve_left (· e))
  exact ⟨s, y, a, _, x, _, u, t.trans (by rw [(join_ok P0_ok jj).1, Jn.card, card_avk])⟩
end LedgerRules.Safe.GateInstances
#print axioms LedgerRules.Safe.GateInstances.inst_restore
