import PrunedLedger.DevicesAcceptPlans
/-! Outside Eo any thr places that fit complete a plan -/
namespace PrunedLedger.LedgerResults
open M
variable {T : Table} (H : Hash Nat) (S : Scheme Nat)
/-- the evidence of cell j with the signers sg in place of the planned ones -/
def other (J : Job) (sg : List Signer) (j : Nat) : Au :=
  { J.au T H S j with slots := (Job.cell { J with sg := sg } j).map (J.slot T H S) }
theorem spend_other_signers (hT : T.Ok) (hS : S.Correct) (G : Tokens) (J : Job) (sg) (n : J.r.file ≠ .Eo)
    (k : J.Fit T H S) (k' : Job.Fit T H S { J with sg := sg })
    (w3 : J.r.lam < J.A.thr → ∀ j < J.c T, let a := other (T := T) H S J sg j
      (0 < j → ∀ s ∈ (a.live J.r.lam j).head?, a.bd' < s.place) ∧
      (J.r.lam * j + J.r.lam < a.pol.thr → ∀ s ∈ (a.live J.r.lam j).getLast?, s.place ≤ a.bd)) :
    Files T H S G (J.eff T H) ⟨(List.range (J.c T)).map (other (T := T) H S J sg), []⟩ := by
  have f := k.sigs (G := G) hT hS n; have f' := k'.sigs (G := G) hT hS n
  rw [Files, Table.parOf, (k.rowOf hT).2] at f ⊢; rw [Files, Table.parOf, (k'.rowOf hT).2] at f'
  intro j hj
  have f := f j hj; rw [Job.eff_c] at hj; have f' := f' j (Job.eff_c ▸ hj)
  have a : (J.sigs T H S).a j = J.au T H S j := by simp [Ev.a, Job.sigs, List.getD, hj]
  have a' : (Job.sigs T H S { J with sg := sg }).a j = Job.au T H S { J with sg := sg } j := by
    simp [Ev.a, Job.sigs, List.getD, show j < Job.c T { J with sg := sg } from hj]
  have b : Ev.a ⟨(List.range (J.c T)).map (other (T := T) H S J sg), []⟩ j = other (T := T) H S J sg j := by
    simp [Ev.a, List.getD, hj]
  have pl : (other (T := T) H S J sg j).slots.map (·.place) = (Job.au T H S { J with sg := sg } j).slots.map (·.place) := by
    simp only [other, Job.au, List.map_map]; rfl
  have ln : (other (T := T) H S J sg j).slots.length = (Job.au T H S { J with sg := sg } j).slots.length := by
    simpa using congrArg List.length pl
  have ri : ∀ t, Rise ((Job.au T H S { J with sg := sg } j).slots.take t) → Rise ((other (T := T) H S J sg j).slots.take t) :=
    fun t h => List.pairwise_map.1 (by rw [List.map_take, pl, ← List.map_take]; exact List.pairwise_map.2 h)
  have sg' : (other (T := T) H S J sg j).AllSign H S ((J.eff T H).tx H) := by
    simp only [Au.AllSign, other, Job.cell, List.forall_mem_map]
    exact fun i _ => ⟨(k'.seat k'.who).1, hS _ _⟩
  dsimp only at f'
  cases e : J.r.file <;> simp only [e, CellOk, a, a', b] at f f' n ⊢
  · exact ⟨f.1, ln.trans f'.2.1, sg', f.2.2.2.1, ri _ f'.2.2.2.2⟩
  · refine ⟨f.1, ln.trans f'.2.1, sg', f'.2.2.2.imp (fun h => ⟨h.1, ri _ h.2⟩) fun h => ⟨h.1, ?_⟩⟩
    have g := (f.2.2.2.resolve_left fun q => Nat.not_lt.2 q.1 h.1).2
    exact ⟨g.1, g.2.1, ri _ h.2.2.2.1, w3 h.1 j hj⟩
  · exact ⟨f.1, f.2.1, ln.trans f'.2.2.1, sg', pl ▸ f'.2.2.2.2⟩
  · exact absurd rfl n
end PrunedLedger.LedgerResults
