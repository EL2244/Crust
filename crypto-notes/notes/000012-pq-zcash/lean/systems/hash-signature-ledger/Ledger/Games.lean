import Ledger.GameTable
import Ledger.Statements
namespace PrunedLedger
variable {P : Params} {H : Hash Nat} {S : Scheme Nat}
theorem games (hP : P.Ok) (hS : S.Correct) (a : Out) (c : Clean H (a.calls P H S)) (l : a.Legal P H S)
    (w : a.Wins P H S) (nf : NoForgery H S a.runs a.o.2.1 a.X) : False := by
  obtain ⟨G, i, g⟩ := transfer c
  simp only [Out.calls, ag_append] at g
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ch, xv, xs⟩, yv⟩, ns⟩, n⟩, n'⟩, o⟩, rs⟩, p⟩, s⟩ := g
  obtain ⟨W, rX, sX, rY, ok, of⟩ := l
  have t1 := loc_supply hP (ag_append.2 ⟨ch, ns⟩) (supply_ok hP i _ _) W
  have fX := WForm.locV xv
  have r := fun R hR => Run.loc (ag_flat.1 rs R hR)
  have ls := WForm.locS (P := P) (S := S) fX.tx xs
  have lo := Own.loc o
  have li := fun N' => listed (N' := N') hP i ((fX.ring _).2 rX) (ls.1.2 sX) (fun R hR => (r R hR).ok.2 (ok R hR))
    ((ls.2 _ _ r).2 nf) (lo.1.2 of)
  cases w with
  | balance h =>
    rcases h with h | ⟨x, hx, h⟩ | h
    exacts [h (loc_ring_balance xv (ring_balance hP i _ _) rX).1, h (t1.1 x hx), h t1.2.2.2.2.2.2]
  | oneSpend h =>
    rcases h with h | h | h
    exacts [h t1.2.2.1.1, h t1.2.2.1.2, h (List.pairwise_map.2 (t1.2.2.2.2.1.imp And.left))]
  | sharedNullifier b d e k => exact loc_distinct_nullifiers (ag_append.2 ⟨ag_append.2 ⟨ch, n⟩, n'⟩) (distinct_nullifiers hP i _ _ _ _ _) W b d e k
  | burn b d e =>
    obtain ⟨x, hx, m⟩ := d
    obtain ⟨q, hq, m⟩ := mem_shows.1 m
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hq
    obtain ⟨θ, h⟩ := loc_nullifier_only_spend (ag_append.2 ⟨ch, n⟩) (nf_ok hP i _ _ _) W b x hx j q hj m
    obtain ⟨u, hu, h⟩ := List.mem_flatMap.1 (List.mem_of_getElem? h)
    exact e (mem_spent.2 ⟨x, hx, List.mem_flatMap.2 ⟨u, hu, Cell.mem_ins.2 ⟨θ, h⟩⟩⟩)
  | preempt b d e u =>
    obtain ⟨x, hx, m⟩ := d
    rcases loc_no_preemption (ag_append.2 ⟨ch, yv⟩) (no_preemption hP i _ _ _) W b x hx (.inl m) with ⟨N, h, h'⟩ | ⟨h, h'⟩
    · exact e N h (mem_spent.2 ⟨x, hx, h'⟩)
    · exact u.elim h fun u => u _ (pub_mem hx) h'
  | authority m h =>
    obtain ⟨R, hR, e, t, b, k⟩ := li _ m rfl
    exact h ⟨R, hR, e, (disp_loc (r R hR) fX (ok R hR) ⟨t, b⟩).1, lo.2.note ▸ k⟩
  | unsigned m h =>
    obtain ⟨N', m', e⟩ := PairsOk.nf i (((fX.ring _).2 rX).pairs hP) (lo.2.nf a.f (by simp) ▸ m)
    have e := (Full.mk_inj i).1 e
    obtain ⟨R, hR, e, t, -⟩ := li _ m' ((Full.pk_inj i).2 ⟨e.2.1.symm, e.1.symm⟩)
    exact h ⟨R, hR, e, t.1⟩
  | differ h => exact h (loc_approval_same_tx (ag_append.2 ⟨xv, yv⟩) (approval_same_tx_ok hP i _ _ _ _))
  | stuck h =>
    exact h.elim (· (loc_spend_alone hP (ag_append.2 ⟨ch, p⟩) (spend_alone hP i hS (by rfl) _ _ _ _ _ _)))
      (· (loc_sweep_accepted hP (ag_append.2 ⟨ch, s⟩) (sweep_accepted hP i hS (by rfl) _ _ _ _ _)))
end PrunedLedger
