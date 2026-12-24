import Ledger.LiftedAnchorProofs
/-! Locality for lifted anchors -/
namespace PrunedLedger.LiftedAnchors
variable {P : Params} {H H' : Hash Nat} {S : Scheme Nat}
theorem lifted_loc {ch : WChain} {Y : WForm} (an : ∀ ℓ, AnL P H H' (ch.pub.take ℓ)) (h : Agree H H' (Y.callsV P H)) (k) :
    Lifted P H' ch k Y ↔ Lifted P H ch k Y :=
  forall₂_congr fun j hj => exists_congr fun ℓ => and_congr_right' (by
    rw [(an ℓ).an]; exact ((WForm.locV h).w _ j hj).v (h (.pub, [Y.eff.id]) (by simp [WForm.callsV, Eff.calls])))
structure ChL (P : Params) (H H' : Hash Nat) (ch : WChain) : Prop where
  an : ∀ ℓ, AnL P H H' (ch.pub.take ℓ)
  f : ∀ x ∈ forms ch, FormL P H H' x.2
  witV : WitV P H' ch ↔ WitV P H ch
  wd : Wd P H' ch ↔ Wd P H ch
  spent : ∀ N ∈ spent ch, N.cm H' = N.cm H ∧ N.mk' H' = N.mk' H
  made : made H' ch = made H ch
  mcm : P.Ok → Rules P ch.pub → ∀ t ∈ PrunedLedger.made H ch, t.cm H' = t.cm H
  unspent : P.Ok → Rules P ch.pub → unspent H' ch = unspent H ch
  apart : Apart H' ch.pub ↔ Apart H ch.pub
theorem chain_loc {ch : WChain} (h : Agree H H' (callsV P H ch)) : ChL P H H' ch := by
  simp only [callsV, ag_append, ag_flat, List.mem_range] at h
  have an : ∀ ℓ, AnL P H H' (ch.pub.take ℓ) := fun ℓ => by
    have := anchor_loc (h.1 (min ℓ ch.length) (by omega))
    rwa [← pub_len', ← List.take_eq_take_min] at this
  have f : ∀ x ∈ forms ch, FormL P H H' x.2 := fun x hx => WForm.locV (h.2 x hx)
  have wv : WitV P H' ch ↔ WitV P H ch :=
    and_congr_right' (forall₂_congr fun x hx => lifted_loc an (h.2 x hx) _)
  have sp : ∀ N ∈ spent ch, N.cm H' = N.cm H ∧ N.mk' H' = N.mk' H := fun N hN =>
    let ⟨x, hx, h⟩ := List.mem_flatMap.1 hN; ⟨((f x hx).ins N h).cm, ((f x hx).ins N h).mk'⟩
  have md : made H' ch = made H ch := List.flatMap_congr fun x hx => (f x hx).makes
  have mcm : P.Ok → Rules P ch.pub → ∀ t ∈ made H ch, t.cm H' = t.cm H := fun hP r t ht =>
    let ⟨x, hx, h⟩ := List.mem_flatMap.1 ht; (f x hx).mcm (cpos hP (r.2.2.1 _ (pub_mem hx)).1) t h
  refine ⟨an, f, wv, and_congr_left' wv, sp, md, mcm, fun hP r => ?_, ?_⟩
  · rw [unspent, md, List.map_congr_left fun N hN => (sp N hN).1]
    exact List.filter_congr fun t ht => by rw [mcm hP r t ht]
  · simp only [Apart, forms_pub', List.pairwise_map]
    exact List.Pairwise.iff_of_mem fun ha hb => by rw [(f _ ha).tx, (f _ hb).tx]
theorem cred_loc {ch : WChain} {N fs} (hP : P.Ok) (hH : Inj H') (r : WitV P H' ch) (h : FullL H H' N fs)
    (s : epochs P ch.pub ⊆ fs) : Credited P H' ch.pub N ↔ Credited P H ch.pub N := by
  rw [Credited, h.cm]
  refine and_congr_right' (forall₂_congr fun a ha => ?_)
  obtain ⟨y, hy, p, _, rfl⟩ := mem_shown.1 ha
  obtain ⟨x, hx, rfl⟩ := of_mem_pub hy
  have := r.le hP hH hx; have l := forms_lt hx
  have : x.1 / P.E ≤ (ch.length - 1) / P.E := Nat.div_le_div_right (by omega)
  rw [h.nf _ (s (by simp [epochs]; omega))]
theorem loc_birth_epoch_spends {ch ℓ x w} (h : Agree H H' (callsV P H ch ++ (.pub, [x.id]) :: w.calls P H x))
    (c : BirthEpochSpends P H' ch ℓ x w) : BirthEpochSpends P H ch ℓ x w := by
  simp only [ag_append, ag_cons] at h
  have f := chain_loc h.1; have g := Wit.loc h.2.2
  rw [BirthEpochSpends, f.witV, (f.an _).an, g.v h.2.1] at c
  intro a b d v; refine (c a b d v).imp_right fun c s hs => ?_
  obtain ⟨⟨i, Y, hY, m⟩, n⟩ := c s hs
  refine ⟨⟨i, Y, hY, ?_⟩, fun e he hb => ?_⟩
  · rwa [(f.f _ hY).makes, (g.ins _ (List.of_mem_zip hs).1).tri] at m
  · obtain ⟨r, hr, o⟩ := v.2.2.2.2.2.2.2.1 s hs e he hb
    have := g.nf s hs r hr; rw [o.1] at this; rw [← this]; exact n e he hb
theorem loc_birth_leaf_made {ch t} (h : Agree H H' (callsV P H ch ++ t.calls)) (c : BirthLeafMade P H' ch t) : BirthLeafMade P H ch t := by
  have f := chain_loc (ag_append.1 h).1
  rwa [BirthLeafMade, f.witV, f.made, Tri.loc (ag_append.1 h).2] at c
theorem loc_spend_window {ch} (h : Agree H H' (callsV P H ch)) (c : SpendWindow P H' ch) : SpendWindow P H ch := by
  have f := chain_loc h
  have k : ∀ a ∈ (forms ch).flatMap fun x => x.2.spends.map fun s => (x.1, s), a.2.1.mk' H' = a.2.1.mk' H := by
    intro a ha
    obtain ⟨x, hx, ha⟩ := List.mem_flatMap.1 ha
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ha
    exact ((f.f x hx).ins _ (spends_ins hs)).mk'
  intro a; exact (c (f.witV.2 a)).imp_of_mem fun ha hb c => by rwa [k _ ha, k _ hb] at c
theorem loc_distinct_nullifiers {ch N N' f f'} (h : Agree H H' (callsV P H ch ++ N.calls H [f] ++ N'.calls H [f']))
    (c : DistinctNullifiers P H' ch N N' f f') : DistinctNullifiers P H ch N N' f f' := by
  simp only [ag_append] at h
  have a := Full.loc h.1.2; have b := Full.loc h.2
  rwa [DistinctNullifiers, (chain_loc h.1.1).wd, a.cm, b.cm, a.nf _ (by simp), b.nf _ (by simp)] at c
theorem loc_nullifier_needs_spend {ch N f} (h : Agree H H' (callsV P H ch ++ N.calls H [f]))
    (c : NullifierNeedsSpend P H' ch N f) : NullifierNeedsSpend P H ch N f := by
  simp only [ag_append] at h
  have a := Full.loc h.2
  rwa [NullifierNeedsSpend, (chain_loc h.1).wd, a.cm, a.nf _ (by simp)] at c
structure HonL (P : Params) (H H' : Hash Nat) (S : Scheme Nat) (ch : WChain) (runs : List (Run Nat))
    (os : List Own) (fs : List Nat) : Prop where
  c : ChL P H H' ch
  r : ∀ R ∈ runs, RunL P H H' R
  o : ∀ o ∈ os, FullL H H' o.1 fs
  hon : Honest P H S ch runs os → Honest P H' S ch runs os
  app : Honest P H S ch runs os → ∀ o ∈ os, ∀ x ∈ forms ch, Approved P H' ch runs o x.2 → Approved P H ch runs o x.2
theorem hon_loc {ch} {runs : List (Run Nat)} {os : List Own} {fs} (h : Agree H H' (calls P H ch ++
    runs.flatMap (·.calls P H) ++ os.flatMap (·.calls H fs))) : HonL P H H' S ch runs os fs := by
  simp only [calls, ag_append, ag_flat] at h
  obtain ⟨⟨⟨v, s⟩, r⟩, o⟩ := h
  have v := chain_loc v; have r := fun R hR => Run.loc (r R hR); have o := fun x hx => Own.loc (o x hx)
  have s := fun x hx => WForm.locS (P := P) (S := S) (v.f x hx).tx (s x hx)
  refine ⟨v, r, fun x hx => (o x hx).2, fun ⟨a, b, c, d⟩ => ⟨v.wd.2 a, fun x hx => (s x hx).1.2 (b x hx),
    fun R hR => (r R hR).ok.2 (c R hR), fun y hy => ⟨(o y hy).1.2 (d y hy).1,
      fun x hx => ((s x hx).2 _ _ r).2 ((d y hy).2 x hx)⟩⟩, ?_⟩
  rintro ⟨-, -, c, -⟩ y hy x hx ⟨⟨R, hR, e, t, b, l⟩, n⟩
  have := disp_loc (r R hR) (v.f x hx) (c R hR) ⟨t, b⟩
  refine ⟨⟨R, hR, e, this.1, this.2, by rwa [(o y hy).2.note] at l⟩, ?_⟩
  rw [← n]; congr 1
  exact List.filter_congr fun u hu => by rw [(v.f u hu).tx, (v.f x hx).tx]
theorem loc_foreign_theft_bound (hP : P.Ok) {ch} {runs : List (Run Nat)} {os : List Own} (h : Agree H H' (calls P H ch ++
    runs.flatMap (·.calls P H) ++ os.flatMap (·.calls H [])))
    (c : ForeignTheftBound P H' S ch runs os) : ForeignTheftBound P H S ch runs os := by
  have l := hon_loc (S := S) h
  have fo : ∀ x ∈ forms ch, decide (∀ R ∈ runs, R.eff.tx H' ≠ x.2.eff.tx H') =
      decide (∀ R ∈ runs, R.eff.tx H ≠ x.2.eff.tx H) := fun x hx =>
    decide_eq_decide.2 (forall₂_congr fun R hR => by rw [(l.r R hR).tx, (l.c.f x hx).tx])
  have mk : ∀ p : Nat × WForm → Bool, ((forms ch).filter p).flatMap (·.2.makes H') = ((forms ch).filter p).flatMap (·.2.makes H) :=
    fun p => List.flatMap_congr fun x hx => (l.c.f x (List.mem_filter.1 hx).1).makes
  intro a b d
  obtain ⟨e, g⟩ := c (l.hon a) b fun x hx k => d x hx (by simpa only [fo x hx] using k)
  refine ⟨?_, fun x hx k => ?_⟩
  · simp only [mk, l.c.unspent hP a.1.1.1, List.map_congr_left fun o ho => (l.o o ho).tri] at e
    rw [List.filter_congr fo, List.filter_congr fun x hx => congrArg not (fo x hx)] at e
    exact e
  · obtain ⟨R, hR, t⟩ := g x hx (by simpa only [fo x hx] using k)
    exact ⟨R, hR, disp_loc (l.r R hR) (l.c.f x hx) (a.2.2.1 R hR) t⟩
theorem loc_public_nf_unlinked {ch N N' f f'} (h : Agree H H' (callsV P H ch ++ N.calls H [f, f'] ++ N'.calls H [f']))
    (c : PublicNfUnlinked P H' ch N N' f f') : PublicNfUnlinked P H ch N N' f f' := by
  simp only [ag_append] at h
  have a := Full.loc h.1.2; have b := Full.loc h.2
  rwa [PublicNfUnlinked, (chain_loc h.1.1).wd, a.cm, b.cm, a.nf f (by simp), a.nf f' (by simp), b.nf _ (by simp)] at c
theorem loc_public_show_owner {ch} {runs : List (Run Nat)} {o : Own} {f} (h : Agree H H' (calls P H ch ++
    runs.flatMap (·.calls P H) ++ o.calls H [f])) (c : PublicShowOwner P H' S ch runs o f) : PublicShowOwner P H S ch runs o f := by
  have l := hon_loc (P := P) (H := H) (H' := H') (S := S) (ch := ch) (runs := runs) (os := [o]) (fs := [f])
    (by simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using h)
  have g := l.o o (by simp)
  intro a; have := c (l.hon a)
  rwa [g.nf _ (by simp), g.note, g.cm] at this
theorem at_loc {ch ℓ Y} (f : ChL P H H' ch) (g : Agree H H' (Y.callsV P H)) :
    AtAnchor P H' ch ℓ Y ↔ AtAnchor P H ch ℓ Y := by rw [AtAnchor, lifted_loc f.an g]
theorem loc_no_preemption {ch ℓ Y} (h : Agree H H' (callsV P H ch ++ Y.callsV P H))
    (c : NoPreemption P H' ch ℓ Y) : NoPreemption P H ch ℓ Y := by
  have f := chain_loc (ag_append.1 h).1; have g := WForm.locV (ag_append.1 h).2
  intro a b x hx d
  exact c (f.wd.2 a) ((at_loc f (ag_append.1 h).2).2 b) x hx (d.imp_right (psi_loc (f.f x hx) g).2)
theorem loc_public_run_match (hP : P.Ok) {ch R R'} (h : Agree H H' (callsV P H ch ++ R.calls P H ++ R'.calls P H))
    (hH : Inj H') (c : PublicRunMatch P H' ch R R') : PublicRunMatch P H ch R R' := by
  simp only [ag_append] at h
  have f := chain_loc h.1.1; have r := Run.loc h.1.2; have r' := Run.loc h.2
  intro a b b' x hx e
  have a' := f.witV.2 a
  have c := c a' (r.ok.2 b) (r'.ok.2 b') x hx
  rw [forms_pub'] at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  have g := f.f y hy
  rw [r.tx, r'.tx, g.tx] at c
  refine (c e).imp_right (And.imp_left fun c u hu => ?_)
  have m := List.fst_mem_of_mem_zipIdx hu
  obtain ⟨c1, c2, c3⟩ := c u hu
  refine ⟨fun i hi n => ?_, fun i hi => ?_, c3⟩
  · have := r.act _ m _ (List.fst_mem_of_mem_zipIdx hi)
    rw [c1 i hi n, this.1, this.2]
  · refine (c2 i hi).imp_left fun k => ?_
    have hc := cpos hP (a.1.2.2.1 _ (pub_mem hy)).1
    have v : y.2.cms = y.2.change.cm H' := ((a'.ring hy).last hP).2.2.2
    have k2 := hH.eq.1 (k.symm.trans v)
    rw [r.fee _ m i hi] at k2
    exact v.trans ((g.chg hc).trans (congrArg (H .cm) k2.2.symm))
variable (hP : P.Ok) (hH : Inj H')
include hP hH
theorem covers_loc {ch : WChain} {Ns : List (Full Nat)} (r : WitV P H' ch)
    (h : Agree H H' (Ns.flatMap (·.calls H (epochs P ch)))) (c : Covers P H' ch.pub Ns) : Covers P H ch.pub Ns := by
  have g := fun N hN => Full.loc (ag_flat.1 h N hN)
  intro a b
  exact c (fun N hN => (cred_loc hP hH r (g N hN) (by rw [epochs_pub])).2 (a N hN))
    (by rwa [List.map_congr_left fun N hN => (g N hN).cm])
theorem loc_supply {ch} {Ns : List (Full Nat)}
    (h : Agree H H' (callsV P H ch ++ Ns.flatMap (·.calls H (epochs P ch)))) (c : SupplyForm P H' ch Ns) : SupplyForm P H ch Ns := by
  have f := chain_loc (ag_append.1 h).1
  intro w
  obtain ⟨a, b, c, d, e, g, i⟩ := c (f.wd.2 w)
  rw [List.map_congr_left fun N hN => (f.spent N hN).1, List.map_congr_left fun N hN => (f.spent N hN).2] at c
  rw [f.made, List.map_congr_left (f.mcm hP w.1.1)] at d
  rw [f.unspent hP w.1.1] at g
  refine ⟨fun x hx => (f.f x hx).bal.1 (a x hx), fun x hx N hN => ?_, c, d, f.apart.1 e, g,
    covers_loc hP hH (f.witV.2 w.1) (ag_append.1 h).2 i⟩
  obtain ⟨y, hy, l, m⟩ := b x hx N hN
  exact ⟨y, hy, l, by rwa [(f.f y hy).makes, ((f.f x hx).ins N hN).tri] at m⟩
theorem loc_owner_decides {ch} {runs : List (Run Nat)} {os : List Own} {ℓ Y} (h : Agree H H' (calls P H ch ++
    runs.flatMap (·.calls P H) ++ os.flatMap (·.calls H (epochs P ch)) ++ Y.callsV P H))
    (c : OwnerDecides P H' S ch runs os ℓ Y) : OwnerDecides P H S ch runs os ℓ Y := by
  have l := hon_loc (S := S) (ag_append.1 h).1; have g := WForm.locV (ag_append.1 h).2
  intro a
  obtain ⟨c, d⟩ := c (l.hon a)
  refine ⟨fun o ho k => (c o ho (by rwa [(l.o o ho).cm])).imp
    (cred_loc hP hH (l.c.witV.2 a.1.1) (l.o o ho) (by rw [epochs_pub])).1 fun ⟨x, hx, p⟩ => ⟨x, hx, l.app a o ho x hx p⟩,
    fun b i x hx m => (d ((at_loc l.c (ag_append.1 h).2).2 b) i x hx m).imp_left fun ⟨o, ho, p, p'⟩ => ⟨o, ho, p, l.app a o ho x hx p'⟩⟩
theorem loc_public_covers_apart {ch} {Ns : List (Full Nat)}
    (h : Agree H H' (callsV P H ch ++ Ns.flatMap (·.calls H (epochs P ch)))) (c : PublicCoversApart P H' ch Ns) :
    PublicCoversApart P H ch Ns := fun w =>
  have f := chain_loc (ag_append.1 h).1
  (c (f.wd.2 w)).imp (covers_loc hP hH (f.witV.2 w.1) (ag_append.1 h).2) (And.imp_right f.apart.1)
theorem loc_public_fresh_unmet {ch ℓ Y} (h : Agree H H' (callsV P H ch ++ Y.callsV P H ++ Y.ins.flatMap (·.calls H (epochs P ch))))
    (c : PublicFreshUnmet P H' ch ℓ Y) : PublicFreshUnmet P H ch ℓ Y := by
  simp only [ag_append, ag_flat] at h
  have f := chain_loc h.1.1
  exact fun a b d => c (f.wd.2 a) ((at_loc f h.1.2).2 b) fun N hN =>
    (cred_loc hP hH (f.witV.2 a.1) (Full.loc (h.2 N hN)) (by rw [epochs_pub])).2 (d N hN)
end PrunedLedger.LiftedAnchors
