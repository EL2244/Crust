import PrunedLedger.LinkedFileTokens
import PrunedLedger.AuthorityLocality
namespace PrunedLedger.M.LinkedMode
variable {T : Table} {P : Params} {H H' : Hash Nat} {S : Scheme Nat} {G : Tokens} {cid : Nat} {x : Eff Nat} {e : Ev}
theorem quorum_backs (hH : Inj H) (p : Pass P H G cid x e) {j} (hj : j < x.c) {A : Roster} (a : (e.k j).a.avk H = A.avk H) :
    (A.Has (max 1 A.thr) fun _ => Backs H G x e j) ∧ (e.k j).c = x.c := by
  obtain ⟨c, -, -, l, nd, s⟩ := p.2 j hj
  simp only [cc, hH.eq, List.cons.injEq, true_and, and_true] at c
  simp only [Au.avk, Roster.avk, Pol.avk, hH.eq, List.cons.injEq, true_and, and_true] at a
  refine ⟨⟨_, nd, by rw [List.length_map, l, a.1]; rfl, List.forall_mem_map.2 fun y m => ?_⟩, c.2.2.symm⟩
  obtain ⟨i, hi⟩ := mem_zip 0 m
  obtain ⟨s1, s2⟩ := s _ hi
  refine ⟨_, seat hH (a.2.1 ▸ s1), y, m, rfl, ?_⟩
  split at s2
  exacts [⟨_, .tail _ (.head _), by rw [s2, ← c.1]; exact p.1⟩, ⟨_, .head _, c.2.1 ▸ s2⟩]
theorem loc (h : Agree H H' (e.calls H cid x)) : x.s H' 0 = x.s H 0 ∧ (Pass P H G cid x e → Pass P H' G cid x e) ∧
    ∀ j < x.c, (e.k j).a.avk H' = (e.k j).a.avk H ∧ ∀ k, Backs H' G x e j k → Backs H G x e j k := by
  simp only [Ev.calls, sCalls, Lk.calls, List.cons_append, List.nil_append, ag_cons, ag_append, ag_flat, List.mem_range] at h
  obtain ⟨h1, h2, h3, h⟩ := h
  have s : x.s H' 0 = x.s H 0 := by rw [Eff.s, Eff.tx, h2]; exact h3
  refine ⟨s, fun p => ⟨s ▸ p.1, fun j hj => ?_⟩, fun j hj => ⟨(Au.locAuth (P := P) (h j hj).2.2.1).1,
    fun k ⟨y, m, a, b⟩ => ⟨y, m, a, by rwa [s, Slot.ot, ((h j hj).2.2.2 y m).1] at b⟩⟩⟩
  obtain ⟨a, b, c, d⟩ := h j hj
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := p.2 j hj
  refine ⟨by rw [s, cc, cc, h1, a]; exact p1, ((Au.locAuth c).2 _).2 p2, p3.trans b.symm, p4, p5, fun y m => ?_⟩
  rw [Slot.loc (d _ (zip_fst m)).2, Slot.ot, (d _ (zip_fst m)).1]; exact p6 y m
theorem linked_authority (k : T.Ok) (hH : Inj H) (Y e runs lost A β N f f' j) :
    AuthorityBacks H G cid e T Y runs lost A β N f f' j := by
  intro r p ok nf hj h
  have s := (p.2 j hj).2.1
  have a : (e.k j).a.avk H = A.avk H := by
    rcases h with ⟨o, N', hN', h⟩ | ⟨R, hR, q, c, hc, e⟩
    swap; exact q ▸ (ok R hR).avk k hH hc (e ▸ s)
    have s1 := s.2
    rw [← r.2.desc hj] at s1
    simp only [WForm.op, Cell.opening, Opening.desc, Cell.rk, hH.eq, rkArgs, List.cons.injEq, true_and] at s1
    have : N'.ak = N.ak := by
      rcases h with h | h | h
      · exact ((Full.pk_inj hH).1 h).1
      · rw [(Full.cm_inj hH).1 h]
      · exact ((Full.mk_inj hH).1 ((Full.nf_inj hH).1 h).1).2.1
    have hb := Cell.ak_mem hN'
    rw [this, show N.ak = _ from o, s1.1.2] at hb; simp [hH.eq] at hb; tauto
  obtain ⟨l, nd, ln, q⟩ := (quorum_backs hH p hj a).1
  refine ⟨l, nd, ln, fun π m => ?_⟩
  obtain ⟨y, hy, b⟩ := q π m
  refine ⟨y, hy, or_iff_not_imp_left.2 fun n => ?_⟩
  obtain ⟨R, hR, g1, g2⟩ := nf y (List.mem_of_getElem? hy) n b
  have ef : R.eff = Y.eff := by
    simp [Eff.s, sItem, hH.eq, Eff.tx_inj hH] at g2; tauto
  obtain ⟨-, -, d, d2, -⟩ := ok R hR
  obtain ⟨c, hc⟩ := zip_mem (l := R.cells) (k := R.lo) (j := j) (by have := d2.1; omega)
    (by have := d.2.2.1; have := d2.2.1; rw [ef] at this; omega)
  exact ⟨R, hR, g1, ef, a ▸ ((ok R hR).avk k hH (zip_fst hc) (by rw [(d.2.2.2 _ hc).2.2, ef]; exact s)).symm⟩
theorem loc_authority_backs {Y : WForm} {e : Ev} {runs : List Press} {lost} {A : Roster} {β N f f' j}
    (h : Agree H H' (Y.callsV (T.parOf Y.eff) H ++ e.calls H cid Y.eff ++ runs.flatMap (·.calls T H) ++ A.calls H ++
      Own.calls H (N, A.avk H, β) [f] ++ (Y.v j).ins.flatMap (·.calls H [f'])))
    (c : AuthorityBacks H' G cid e T Y runs lost A β N f f' j) : AuthorityBacks H G cid e T Y runs lost A β N f f' j := by
  simp only [ag_append, ag_flat] at h
  obtain ⟨⟨⟨⟨⟨v, s⟩, r⟩, ro⟩, o⟩, i⟩ := h
  have o := Own.loc o
  rw [AuthorityBacks, Roster.loc ro] at c
  intro a b d e hj k
  refine c ((ringB_loc v).2 a) ((loc s).2.1 b) (fun R hR => (Press.loc (r R hR)).2.1 (d R hR)) (fun y m n q =>
    let ⟨R, hR, u, w⟩ := e y m n ((loc (P := T.P) s).2.2 j hj |>.2 y q); ⟨R, hR, u, by
      rw [(loc (P := T.P) (G := G) s).1, ← w, Eff.s, (Press.loc (r R hR)).1.tx]; exact (ag_cons.1 (ag_cons.1 (r R hR)).2).1⟩)
    hj (k.imp ?_ ?_)
  · rintro ⟨k, N', hN, k'⟩
    have := Full.loc (i N' hN)
    exact ⟨o.1.2 k, N', hN, by rwa [this.pk, this.cm, this.nf _ (by simp), o.2.pk, o.2.cm, o.2.nf _ (by simp)]⟩
  · rintro ⟨R, hR, k, x, hx, k'⟩
    have := (Press.loc (r R hR)).1.op x hx
    exact ⟨R, hR, k, x, hx, by rw [this.1, this.2.2, k']⟩
end PrunedLedger.M.LinkedMode
