import PrunedLedger.AuthorityResults
import PrunedLedger.DeviceClaims
import Ledger.PairCheck
/-! Authority for injective H, and locality -/
namespace PrunedLedger.M
variable {T : Table} {H H' : Hash Nat} {S : Scheme Nat} {G : Tokens}
theorem Table.Lists.mem {br} (h : T.Lists br) : T.byBr br ∈ T.rows ∧ (T.byBr br).br = br := by
  unfold Table.byBr
  cases q : T.rows.find? (·.br = br) with
  | none => obtain ⟨r, a, b⟩ := h; simpa [b] using List.find?_eq_none.1 q r a
  | some r => exact ⟨List.mem_of_find?_eq_some q, by simpa using List.find?_some q⟩
theorem Table.Ok.row_mem (k : T.Ok) (h) : T.row h ∈ T.rows := by
  obtain ⟨r, a, b⟩ := k.zero
  have : T.rows.filter (·.first ≤ h) ≠ [] := List.ne_nil_of_mem (List.mem_filter.2 ⟨a, by simp [b]⟩)
  rw [Table.row, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast this]
  exact (List.mem_filter.1 (List.getLast_mem this)).1
theorem Table.Ok.n7 (k : T.Ok) {h} {x : Eff Nat} (e : x.br = (T.row h).br) : T.Lists x.br ∧ T.rowOf x = T.row h := by
  have l : T.Lists x.br := ⟨_, k.row_mem h, e.symm⟩
  exact ⟨l, List.inj_on_of_nodup_map (List.pairwise_map.2 (k.rise.imp And.right)) l.mem.1 (k.row_mem h) (l.mem.2.trans e)⟩
theorem Table.Ok.parOf (k : T.Ok) {x : Eff Nat} (l : T.Lists x.br) : (T.parOf x).Ok := k.par _ l.mem.1
theorem Press.Ok.run {R : Press} (o : R.Ok T H) : R.toRun.Ok (T.parOf R.eff) H := by
  obtain ⟨-, -, d, ⟨-, -, -, -, a, b⟩, -⟩ := o
  exact ⟨d, fun _ => b.le, fun n => by simp [Option.isNone_iff_eq_none.1 n] at a, fun _ => b.le⟩
theorem Press.Ok.on (hH : Inj H) {R : Press} {Y : WForm} (o : R.Ok T H) (e : R.eff.tx H = Y.eff.tx H) :
    On (T.parOf Y.eff) H R.toRun Y := ⟨(Eff.tx_inj hH).1 e ▸ o.run, e⟩
theorem Press.Ok.avk (k : T.Ok) (hH : Inj H) {R : Press} (o : R.Ok T H) {c} (hc : c ∈ R.cells) {a : Au} {P}
    (s : a.S1 P H ((R.opening (T.parOf R.eff) H c).desc H)) : a.avk H = R.avk := by
  obtain ⟨i, hi⟩ := mem_zip R.lo hc
  have l := (o.2.2.1.2.2.2 _ hi).2.1
  have := (k.parOf o.1).C
  have s := s.2
  simp only [Run.opening, Opening.desc, hH.eq, rkArgs, List.cons.injEq, true_and] at s
  cases q : c.β <;> cases q' : a.β <;> simp [q, q', hH.eq] at s l <;> omega
theorem authority_backs (k : T.Ok) (hl : ∀ r ∈ T.rows, 1 ≤ r.lam) (hH : Inj H) (Y e runs lost A β N f f' j) :
    AuthorityBacks T H S G Y e runs lost A β N f f' j := by
  intro r p ok nf hj h
  have s := (p.sRange hj).1
  have a : (e.a j).avk H = A.avk H := by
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
  obtain ⟨l, nd, ln, q⟩ := quorum_backs hH (hl _ r.1.mem.1) p hj a
  refine ⟨l, nd, ln, fun π m => ?_⟩
  obtain ⟨y, hy, m, i, b⟩ := q π m
  refine ⟨y, hy, or_iff_not_imp_left.2 fun n => ?_⟩
  obtain ⟨R, hR, g1, g2⟩ := nf y (List.mem_of_getElem? hy) n j m i b
  have ef : R.eff = Y.eff := by
    unfold Press.gives at g2
    split at g2 <;> split at g2 <;>
      simp [Eff.s, sItem, Au.msg, Run.msg, msg, hH.eq, Eff.tx_inj hH] at g2 <;> tauto
  obtain ⟨-, -, d, d2, -⟩ := ok R hR
  obtain ⟨c, hc⟩ := zip_mem (l := R.cells) (k := R.lo) (j := j) (by have := d2.1; omega)
    (by have := d.2.2.1; have := d2.2.1; rw [ef] at this; omega)
  exact ⟨R, hR, g1, ef, a ▸ ((ok R hR).avk k hH (zip_fst hc) (by rw [(d.2.2.2 _ hc).2.2, ef]; exact s)).symm⟩
theorem authority_display (k : T.Ok) (hH : Inj H) (Y R R') : AuthorityDisplay T H Y R R' := by
  intro r o e
  have ef := (Eff.tx_inj hH).1 e
  have t := RingOnly.approval_truth_obeys (k.parOf r.1) hH 0 Y R.toRun r.2 (o.on hH e)
  refine ⟨⟨t.1, t.2, o.2.2.2.1.1, ef ▸ o.2.2.2.1.2.1⟩, fun o' e' => ?_, fun h n =>
    ⟨ef ▸ (k.n7 n.1).2.symm, ef ▸ n.2.resolve_left⟩⟩
  have := (RingOnly.approval_runs_disjoint (k.parOf r.1) hH 0 Y R'.toRun R.toRun r.2 (o'.on hH e') (o.on hH e)).1
  have := o.2.2.1.1; have := o'.2.2.1.1; have := o.2.2.2.1.1; have := o'.2.2.2.1.1
  omega
theorem authority_tx_eq (k : T.Ok) (hH : Inj H) (X Y) : AuthorityTxEq T H X Y := fun r r' e =>
  RingOnly.approval_tx_binding (k.parOf r.1) hH 0 0 X Y r.2 ((Eff.tx_inj hH).1 e ▸ r'.2) e
theorem Truth.lists {R : Run Nat} {Y : WForm} {P N} (t : Truth H R Y) (d : R.D1 P H) (lo : R.lo = 0) (hi : R.hi = Y.eff.c)
    (m : N ∈ Y.ins) : R.Lists (N.note H) ∧ ∃ c ∈ R.cells, ∃ β ∈ c.β, N.Of H R.avk β := by
  obtain ⟨j, hj, m⟩ := mem_Yins.1 m
  obtain ⟨c, hc⟩ := zip_mem (l := R.cells) (k := R.lo) (j := j) (by omega) (by have := d.2.2.1; omega)
  have : N.note H ∈ (c.acts.filter (·.spend)).map (·.N) := by
    rw [(t.2 _ hc).2.1]; exact List.mem_map.2 ⟨_, m, rfl⟩
  obtain ⟨x, hx, e⟩ := List.mem_map.1 this
  rw [List.mem_filter] at hx
  exact ⟨⟨x, List.mem_flatMap.2 ⟨c, zip_fst hc, hx.1⟩, hx.2, e⟩, c, zip_fst hc, (t.2 _ hc).2.2.1 N m⟩
theorem authority_roster (k : T.Ok) (hH : Inj H) (Y R A β N) : AuthorityRoster T H Y R A β N := by
  intro r o e m of
  obtain ⟨⟨t, -, lo, hi⟩, -⟩ := authority_display k hH Y R R r o e
  obtain ⟨-, _, -, b, -, q⟩ := Truth.lists t o.2.2.1 lo hi m
  have := (show N.ak = _ from q).symm.trans of
  simp [o.2.1, hH.eq, Roster.avk, Pol.avk, Press.pol, Roster.pol] at this; tauto
/-- a safe account's spend has a run on a true display that lists it -/
theorem listed (k : T.Ok) (hl : ∀ r ∈ T.rows, 1 ≤ r.lam) (hH : Inj H) {Y e runs lost A β} {N N' : Full Nat}
    (r : RingB T H Y) (p : Files T H S G Y.eff e) (ok : ∀ R ∈ runs, R.Ok T H) (nf : NoForg T H S G runs lost A Y.eff e)
    (sf : A.Safe lost) (o : N.Of H (A.avk H) β) (m : N' ∈ Y.ins) (q : N'.pk H = N.pk H) : ∃ R ∈ runs, R.avk = A.avk H ∧
      Truth H R.toRun Y ∧ Obeys (T.parOf Y.eff) H R.toRun Y ∧ R.Lists (N'.note H) := by
  obtain ⟨j, hj, m'⟩ := mem_Yins.1 m
  obtain ⟨l, nd, ln, g⟩ := authority_backs k hl hH Y e runs lost A β N 0 0 j r p ok nf hj (.inl ⟨o, N', m', .inl q⟩)
  by_contra c
  refine sf ⟨l, nd, ln, fun π hπ => (g π hπ).imp fun y a => ⟨a.1, a.2.resolve_right ?_⟩⟩
  rintro ⟨R, hR, -, ef, a⟩
  obtain ⟨⟨t, b, lo, hi⟩, -⟩ := authority_display k hH Y R R r (ok R hR) (by rw [ef])
  exact c ⟨R, hR, a, t, b, (Truth.lists t (ok R hR).2.2.1 lo hi m).1⟩
theorem owners_enrol_eq {seed} {A A' : Shared} {π π'} (c : Clean H (A.calls H ++ A'.calls H)) (a : Enrols T H S seed A π)
    (b : Enrols T H S seed A' π') (e : A.avk H = A'.avk H) : π = π' := by
  obtain ⟨H', hH, g⟩ := transfer c
  simp only [Shared.calls, ag_append, ag_cons] at g
  rw [← Roster.loc g.1.2, ← Roster.loc g.2.2] at e
  have e := Pol.inj hH e
  have v : A.vr = A'.vr := by simpa [Roster.pol, hH.eq] using congrArg Pol.hv e
  rw [a.1, b.1, ← g.1.1, ← g.2.1, hH.eq] at v
  obtain ⟨-, -, -, -, -, nd, -, a, -⟩ := a
  obtain ⟨-, -, -, l, -, -, -, b, -⟩ := b
  rw [← (List.cons.inj v.2).1] at b
  generalize pairOf H S seed 1 A.lab = y at a b
  have := sibs_ok (h := H' .mem) 4 (A'.leaves H') π' (H' .lf [y.1, y.2])
    (by have := (List.getElem?_eq_some_iff.1 b).1; omega) (by simp [Roster.leaves, b])
  have s := seat hH (R := A.toRoster) (s := ⟨y.1, y.2, sibs (H' .mem) 4 (A'.leaves H') π', 0, 0⟩)
    ⟨sibs_len .., by rw [e]; exact this.1⟩
  rw [Slot.place, this.2] at s
  exact (List.getElem?_inj (List.getElem?_eq_some_iff.1 a).1 nd.of_map).1 (a.trans s.symm)

/-! Locality -/
theorem Press.loc {R : Press} (h : Agree H H' (R.calls T H)) : RunL (T.parOf R.eff) H H' R.toRun ∧
    (R.Ok T H → R.Ok T H') ∧ R.gives T H' = R.gives T H := by
  simp only [Press.calls, Pol.calls, List.cons_append, List.nil_append, ag_cons] at h
  have r := Run.loc h.2.2.2
  refine ⟨r, fun o => ⟨o.1, ?_, (r.ok.2 o.run).1, o.2.2.2⟩, ?_⟩
  · rw [o.2.1, Press.pol, Press.pol, h.1]; exact h.2.2.1.symm
  · rw [Press.gives, r.msg, Eff.s, r.tx, sItem, h.2.1]; rfl
theorem ringB_loc {Y : WForm} (h : Agree H H' (Y.callsV (T.parOf Y.eff) H)) : RingB T H' Y ↔ RingB T H Y :=
  and_congr_right' (RingOnly.ring_loc h 0)
theorem noForg_loc {runs : List Press} {lost A x e} (h : Agree H H' (evCalls T H x e))
    (r : ∀ R ∈ runs, Agree H H' (R.calls T H)) (n : NoForg T H S G runs lost A x e) : NoForg T H' S G runs lost A x e := by
  have l := Ev.loc (P := T.parOf x) (S := S) (G := G) h
  intro k a b j m i c
  obtain ⟨R, hR, g1, g2⟩ := n k a b j m i (l.backs _ _ _ _ c)
  refine ⟨R, hR, g1, ?_⟩
  rw [(Press.loc (r R hR)).2.2, g2]
  split <;> rename_i q
  · rw [l.s q m c.1]
  · rw [l.msg q m c.1]
theorem loc_authority_backs {Y : WForm} {e} {runs : List Press} {lost} {A : Roster} {β N f f' j}
    (h : Agree H H' (Y.callsV (T.parOf Y.eff) H ++ evCalls T H Y.eff e ++ runs.flatMap (·.calls T H) ++ A.calls H ++
      Own.calls H (N, A.avk H, β) [f] ++ (Y.v j).ins.flatMap (·.calls H [f'])))
    (c : AuthorityBacks T H' S G Y e runs lost A β N f f' j) : AuthorityBacks T H S G Y e runs lost A β N f f' j := by
  simp only [ag_append, ag_flat] at h
  obtain ⟨⟨⟨⟨⟨v, s⟩, r⟩, ro⟩, o⟩, i⟩ := h
  have o := Own.loc o
  rw [AuthorityBacks, Roster.loc ro] at c
  intro a b d e hj k
  refine c ((ringB_loc v).2 a) ((Ev.loc s).pass b) (fun R hR => (Press.loc (r R hR)).2.1 (d R hR)) (noForg_loc s r e)
    hj (k.imp ?_ ?_)
  · rintro ⟨k, N', hN, k'⟩
    have := Full.loc (i N' hN)
    exact ⟨o.1.2 k, N', hN, by rwa [this.pk, this.cm, this.nf _ (by simp), o.2.pk, o.2.cm, o.2.nf _ (by simp)]⟩
  · rintro ⟨R, hR, k, x, hx, k'⟩
    have := (Press.loc (r R hR)).1.op x hx
    exact ⟨R, hR, k, x, hx, by rw [this.1, this.2.2, k']⟩
theorem dispAgree {Y : WForm} {R : Press} (v : Agree H H' (Y.callsV (T.parOf Y.eff) H)) (r : Agree H H' (R.calls T H))
    (o : R.Ok T H) (c : Truth H' R.toRun Y ∧ Obeys (T.parOf Y.eff) H' R.toRun Y) :
    Truth H R.toRun Y ∧ Obeys (T.parOf Y.eff) H R.toRun Y :=
  disp_loc (c.1.1 ▸ (Press.loc r).1) (WForm.locV v) (c.1.1 ▸ o.run) c
theorem loc_authority_display {Y : WForm} {R R' : Press} (h : Agree H H' (Y.callsV (T.parOf Y.eff) H ++ R.calls T H ++ R'.calls T H))
    (c : AuthorityDisplay T H' Y R R') : AuthorityDisplay T H Y R R' := by
  simp only [ag_append] at h
  have r := Press.loc h.1.2; have r' := Press.loc h.2
  rw [AuthorityDisplay, r.1.tx, r'.1.tx, (WForm.locV h.1.1).tx] at c
  intro a o e
  obtain ⟨⟨t, b, d⟩, g, n⟩ := c ((ringB_loc h.1.1).2 a) (r.2.1 o) e
  have := dispAgree h.1.1 h.1.2 o ⟨t, b⟩
  exact ⟨⟨this.1, this.2, d⟩, fun o' => g (r'.2.1 o'), n⟩
theorem loc_authority_tx_eq {X Y : WForm} (h : Agree H H' (X.callsV (T.parOf X.eff) H ++ Y.callsV (T.parOf Y.eff) H))
    (c : AuthorityTxEq T H' X Y) : AuthorityTxEq T H X Y := by
  have f := WForm.locV (ag_append.1 h).1; have g := WForm.locV (ag_append.1 h).2
  rwa [AuthorityTxEq, ringB_loc (ag_append.1 h).1, ringB_loc (ag_append.1 h).2, f.tx, g.tx, f.outs, g.outs] at c
theorem loc_authority_roster {Y : WForm} {R : Press} {A : Roster} {β N}
    (h : Agree H H' (Y.callsV (T.parOf Y.eff) H ++ R.calls T H ++ A.calls H ++ [(.ak, [A.avk H, β])]))
    (c : AuthorityRoster T H' Y R A β N) : AuthorityRoster T H Y R A β N := by
  simp only [ag_append, ag_cons] at h
  have r := Press.loc h.1.1.2
  rw [AuthorityRoster, r.1.tx, (WForm.locV h.1.1.1).tx, Roster.loc h.1.2, Full.Of, h.2.1] at c
  exact fun a o => c ((ringB_loc h.1.1.1).2 a) (r.2.1 o)
end PrunedLedger.M
