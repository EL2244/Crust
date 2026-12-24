import PrunedLedger.LiftsAnchors
/-! Locality of the claims over M.Wd -/
namespace PrunedLedger.M
variable {T : Table} {P : Params} {H H' : Hash Nat} {ch : WChain} {r : Row}
theorem v_loc {x : Inst} {w : Wit} (h : Agree H H' (w.calls P H x)) :
    (V2 H' x w ↔ V2 H x w) ∧ (V3 P H' x w ↔ V3 P H x w) ∧ (V5 P H' x w ↔ V5 P H x w) ∧ (V6 H' x w ↔ V6 H x w) ∧
    (V7 P H' w ↔ V7 P H w) ∧ (V8 P H' x w ↔ V8 P H x w) := by
  simp only [Wit.calls, List.cons_append, ag_cons, ag_append, ag_flat, List.nil_append] at h
  obtain ⟨an, rk, ac, ⟨⟨⟨⟨pr, op⟩, rh⟩, la⟩, as⟩, sp⟩ := h
  have ins : ∀ N ∈ w.ins, FullL H H' N [x.e, x.e + 1] := fun N hN =>
    let ⟨θ, h⟩ := mem_ins' hN; Full.loc (ag_cons.1 (as _ h)).2
  have rho : w.clear → H' .rho [w.τ, w.g] = H .rho [w.τ, w.g] := fun c => by simpa [c] using rh
  have la' : ∀ l ∈ x.last, H' .fee [w.κs, w.w, w.cap] = H .fee [w.κs, w.w, w.cap] ∧
      Tri.cm H' ⟨w.κs, x.A, w.w - l.1⟩ = Tri.cm H ⟨w.κs, x.A, w.w - l.1⟩ := fun l hl => by
    rw [Option.mem_def.1 hl] at la; exact ⟨(ag_cons.1 la).1, Tri.loc (ag_cons.1 la).2⟩
  have sp' : ∀ s ∈ w.spends, climb (H' .nd) (s.1.cm H') s.2.π = climb (H .nd) (s.1.cm H) s.2.π ∧
      ∀ r ∈ s.2.reads, s.1.nf H' (index P r.π) = s.1.nf H (index P r.π) ∧
        climb (H' .hn) (H' .gap [r.lo, r.hi]) r.π = climb (H .hn) (H .gap [r.lo, r.hi]) r.π := fun s hs => by
    have i := ins s.1 (List.of_mem_zip hs).1
    have := sp s hs
    simp only [Evid.calls, ag_append, ag_flat, ag_cons] at this
    refine ⟨by rw [i.cm]; exact climb_loc this.1, fun r hr => ⟨?_, ?_⟩⟩
    · rw [Full.nf, i.mk']; exact (this.2 r hr).1
    · rw [(this.2 r hr).2.1]; exact climb_loc (this.2 r hr).2.2
  have ba : w.bArgs P H' x.last.isSome = w.bArgs P H x.last.isSome := by
    unfold Cell.bArgs; congr 1
    · exact List.map_congr_left fun a ha => by
        have := Act.loc (as a ha); rw [this.1, this.2.1, this.2.2.1]
    · cases hl : x.last with
      | none => rfl
      | some l => exact (la' l hl).1
  have op' : w.opening P H' (x.first.getD 0) x.last.isSome = w.opening P H (x.first.getD 0) x.last.isSome := by
    unfold Cell.opening Cell.rk; rw [ba, ac, rk]
  refine ⟨by rw [V2, (Opening.loc pr).2], by rw [V3, op', (Opening.loc op).2], ?_, ?_, ?_, ?_⟩
  · exact and_congr_right' (and_congr_right' (forall₂_congr fun l hl => by rw [(la' l hl).2]))
  · rw [V6, List.map_congr_left fun a ha => (Act.loc (as a ha)).2.2.2]
  · exact and_congr_right' (forall₂_congr fun s hs => by rw [Climbs, (sp' s hs).1])
  · refine and_congr_left' (forall₂_congr fun s hs => forall₃_congr fun f _ _ => exists_congr fun r =>
      and_congr_right fun hr => and_congr_right fun e => ?_)
    rw [← e, ((sp' s hs).2 r hr).1, Climbs, ((sp' s hs).2 r hr).2]
theorem cell_ag {Y : WForm} (g : Agree H H' (Y.callsV P H)) : H' .pub [Y.eff.id] = H .pub [Y.eff.id] ∧
    ∀ a, ∀ j < Y.eff.c, Agree H H' ((Y.v j).calls P H (Y.inst P a j)) := by
  simp only [WForm.callsV, Eff.calls, ag_append, ag_cons, ag_flat, List.mem_range] at g
  exact ⟨g.1.2.1, fun _ => g.2⟩
theorem ring_loc {Y} (g : Agree H H' (Y.callsV (T.par r) H)) (R : Ring T H r Y) : Ring T H' r Y :=
  ⟨R.1, fun j hj => let ⟨a, b, c, d, e⟩ := R.2 j hj; have k := (cell_ag g).2 0 j hj; have v := v_loc k
    ⟨v.1.2 a, v.2.1.2 b, ((Wit.loc k).v4 (cell_ag g).1).2 c, v.2.2.1.2 d, v.2.2.2.1.2 e⟩⟩
theorem form_ag {c Y} (g : Agree H H' (formCalls T H P c Y)) : Agree H H' (Y.callsV P H) :=
  (ag_append.1 (ag_append.1 (ag_append.1 g).1).1).1
theorem cells_loc {c h Y} (a : Agree H H' (anCalls T H c)) (g : Agree H H' (formCalls T H P c Y)) (hh : h ≤ c.length) :
    (CellsW T H P c h Y → CellsW T H' P c h Y) ∧ (Cells T H P c h Y → Cells T H' P c h Y) := by
  have k := cell_ag (form_ag g)
  simp only [formCalls, ag_append, ag_flat, List.mem_range] at g
  obtain ⟨⟨⟨-, g1⟩, g2⟩, -⟩ := g
  have w : CellsW T H P c h Y → CellsW T H' P c h Y := fun C j hj => by
    obtain ⟨ℓ, l, ⟨v1, v2, v3, v5, v6, v7⟩, b⟩ := C j hj
    have n := an_loc a ℓ (l.trans hh); have v := v_loc (k.2 (an T H c ℓ) j hj)
    refine ⟨ℓ, l, ?_, fun s hs f hf hb => ?_⟩
    · rw [n.an, n.span]
      refine ⟨v1.trans (g1 j hj _ (List.mem_filter.2 ⟨List.mem_map_of_mem (a := ℓ) (List.mem_range.2 (by omega)),
        decide_eq_true (Eq.subst (motive := (· ∈ ancs T H c (c.length + 1))) v1 ?_)⟩)).symm, v.1.2 v2, v.2.1.2 v3, v.2.2.1.2 v5,
        v.2.2.2.1.2 v6, v.2.2.2.2.1.2 v7⟩
      rw [ancs_eq]; exact List.mem_map_of_mem (List.mem_range.2 (by omega))
    · rw [(Full.loc (g2 _ (mem_Yins.2 ⟨j, hj, (List.of_mem_zip hs).1⟩))).nf f (List.mem_range.2 hf)]
      exact b s hs f hf hb
  refine ⟨w, fun C j hj => ?_⟩
  obtain ⟨ℓ, l, ⟨v1, v2, v3, v⟩, b⟩ := w C.w j hj
  exact ⟨ℓ, l, ⟨v1, v2, v3, ((Wit.loc (k.2 0 j hj)).v4 k.1).2 (C j hj).choose_spec.2.1.2.2.2.1, v⟩, b⟩
theorem mint_loc {c Y} (g : Agree H H' (formCalls T H P c Y)) (m : Mint H Y) : Mint H' Y := by
  have p : H' .mint [Y.eff.id] = H .mint [Y.eff.id] := by
    have := (ag_append.1 g).2; rw [if_pos (m.facts (P := P)).2.1] at this; exact (ag_cons.1 this).1
  obtain ⟨κ, v, a, e⟩ := m
  refine ⟨κ, v, a, e.trans ?_⟩
  have c := (WForm.locV (form_ag g)).chg; rw [e] at c
  simp only [mint, p]
  rw [show Tri.cm H' ⟨κ, H .mint [Y.eff.id], v⟩ = Tri.cm H ⟨κ, H .mint [Y.eff.id], v⟩ from c Nat.one_pos]
structure ChL (T : Table) (H H' : Hash Nat) (ch : WChain) : Prop where
  an : Agree H H' (anCalls T H ch.pub)
  f : ∀ x ∈ forms ch, FormL (T.at x.1) H H' x.2
  wv : Wv T H ch → Wv T H' ch
  wd : Wd T H ch → Wd T H' ch
  spent : ∀ N ∈ spent ch, N.cm H' = N.cm H ∧ N.mk' H' = N.mk' H
  made : made H' ch = made H ch
  mcm : T.Ok → Wd T H ch → ∀ t ∈ PrunedLedger.made H ch, t.cm H' = t.cm H
  unspent : T.Ok → Wd T H ch → unspent H' ch = unspent H ch
  apart : Apart H' ch.pub ↔ Apart H ch.pub
theorem chain_loc (h : Agree H H' (calls T H ch)) : ChL T H H' ch := by
  simp only [calls, ag_append, ag_flat] at h
  have f := fun x hx => WForm.locV (form_ag (h.2 x hx))
  have c := fun x hx => cells_loc (h := x.1) h.1 (h.2 x hx) (by rw [pub_len]; exact (forms_lt hx).le)
  have sp : ∀ N ∈ spent ch, N.cm H' = N.cm H ∧ N.mk' H' = N.mk' H := fun N hN =>
    let ⟨x, hx, h⟩ := List.mem_flatMap.1 hN; ⟨((f x hx).ins N h).cm, ((f x hx).ins N h).mk'⟩
  have md : made H' ch = made H ch := List.flatMap_congr fun x hx => (f x hx).makes
  have mcm : T.Ok → Wd T H ch → ∀ t ∈ made H ch, t.cm H' = t.cm H := fun hT w t ht =>
    let ⟨x, hx, h⟩ := List.mem_flatMap.1 ht; (f x hx).mcm ((w.2.2 x hx).elim
      (fun m => by rw [Eff.c, (m.facts (P := T.P)).2.2.1]; exact Nat.one_pos) fun r => cpos (hT.at _) r.1.1) t h
  refine ⟨h.1, f, fun w => ⟨w.1, fun x hx => (w.2 x hx).imp (mint_loc (h.2 x hx)) fun a => ⟨a.1, a.2.1, (c x hx).1 a.2.2⟩⟩,
    fun w => ⟨w.1, w.2.1, fun x hx => (w.2.2 x hx).imp (mint_loc (h.2 x hx)) (.imp_right (c x hx).2)⟩,
    sp, md, mcm, fun hP r => ?_, ?_⟩
  · rw [unspent, md, List.map_congr_left fun N hN => (sp N hN).1]
    exact List.filter_congr fun t ht => by rw [mcm hP r t ht]
  · simp only [Apart, forms_pub', List.pairwise_map]
    exact List.Pairwise.iff_of_mem fun ha hb => by rw [(f _ ha).tx, (f _ hb).tx]
theorem at_loc {ℓ Y} (f : ChL T H H' ch) (g : Agree H H' (formCalls T H (T.par r) ch.pub Y))
    (A : AtAnchor T H r ch ℓ Y) : AtAnchor T H' r ch ℓ Y :=
  ⟨A.1, A.2.1, A.2.2.1, (cells_loc f.an g (by rw [pub_len]; exact A.2.1)).2 A.2.2.2⟩
theorem psi_loc {P' X Y} (f : FormL P H H' X) (g : FormL P' H H' Y) : SamePsi H' X Y ↔ SamePsi H X Y := by
  rw [SamePsi, f.makes, g.makes, SamePsi]
theorem loc_read_fresh {ℓ q f} {r : Read} (h : Agree H H' (calls T H ch ++ AnchorClaims.calls H r)) (c : ReadFresh T H' ch ℓ q f r) :
    ReadFresh T H ch ℓ q f r := fun m hl o =>
  have k := chain_loc (ag_append.1 h).1
  c (fun x hx => (m x hx).trans (List.flatMap_congr fun j hj => List.map_congr_left fun a ha =>
      ((((k.f x hx).w 0 j (List.mem_range.1 hj)).act a ha).2.2).symm)) hl
    ((an_loc k.an ℓ (by rwa [pub_len])).hist ▸ AnchorClaims.loc (ag_append.1 h).2 o)
theorem loc_ring_balance {Y} (h : Agree H H' (Y.callsV (T.par r) H)) (c : RingBalance T H' r Y) : RingBalance T H r Y := by
  have f := WForm.locV h; intro m r
  obtain ⟨a, b⟩ := c m (ring_loc h r)
  refine ⟨f.bal.1 a, fun j hj => ?_⟩
  obtain ⟨i, hi, x, y, z⟩ := b j hj
  exact ⟨i, hi, x, by rw [y, (f.w 0 i hi).rho x], f.grounds ▸ z⟩
theorem loc_ring_overlap {r' X Y} (h : Agree H H' (X.callsV (T.par r) H ++ Y.callsV (T.par r') H)) (c : RingOverlap T H' r r' X Y) :
    RingOverlap T H r r' X Y := by
  have f := WForm.locV (ag_append.1 h).1; have g := WForm.locV (ag_append.1 h).2
  rw [RingOverlap, psi_loc f g, f.tx, g.tx, f.grounds, g.grounds] at c
  intro m m' a b d
  refine (c m m' (ring_loc (ag_append.1 h).1 a) (ring_loc (ag_append.1 h).2 b) d).imp_right (Or.imp_left ?_)
  rintro ⟨N, hN, N', hN', e⟩
  exact ⟨N, hN, N', hN', by rw [← (f.ins N hN).cm, e, (g.ins N' hN').cm]⟩
theorem loc_anchor_spends {ℓ x w sp} (h : Agree H H' (calls T H ch ++ (.an, [x.e, w.rt, w.hist, sp]) :: (.pub, [x.id]) ::
    w.calls (T.par r) H x)) (c : AnchorSpends T H' r ch ℓ x w sp) : AnchorSpends T H r ch ℓ x w sp := by
  simp only [ag_append, ag_cons] at h
  have f := chain_loc h.1; have g := Wit.loc h.2.2.2; have v := v_loc h.2.2.2
  rintro a b d ⟨v1, v2, v3, v4, v5, v6, v7⟩
  have n := an_loc f.an ℓ (by rwa [pub_len])
  obtain ⟨c1, c2, c3, c4⟩ := c (f.wd a) b (n.an ▸ d) ⟨h.2.1 ▸ v1, v.1.2 v2, v.2.1.2 v3, (g.v4 h.2.2.1).2 v4,
    v.2.2.1.2 v5, v.2.2.2.1.2 v6, v.2.2.2.2.1.2 v7⟩
  refine ⟨c1, n.span ▸ c2, fun s hs => ?_, fun v8 s hs e he hb => ?_⟩
  · obtain ⟨i, Y, hY, m⟩ := c3 s hs
    exact ⟨i, Y, hY, by rwa [(f.f _ hY).makes, (g.ins _ (List.of_mem_zip hs).1).tri] at m⟩
  · obtain ⟨r, hr, o⟩ := v8.1 s hs e he hb
    have := g.nf s hs r hr; rw [o.1] at this; rw [← this]; exact c4 (v.2.2.2.2.2.2 v8) s hs e he hb
theorem loc_leaf_made {t} (h : Agree H H' (calls T H ch ++ t.calls)) (c : LeafMade T H' ch t) : LeafMade T H ch t := by
  have f := chain_loc (ag_append.1 h).1
  rw [LeafMade, f.made, Tri.loc (ag_append.1 h).2] at c; exact fun w => c (f.wd w)
theorem loc_spend_once {ch} (h : Agree H H' (calls T H ch)) (c : SpendOnce T H' ch) : SpendOnce T H ch := by
  have f := chain_loc h
  have k : ∀ a ∈ (forms ch).flatMap fun x => x.2.spends.map fun s => (x.1, s), a.2.1.mk' H' = a.2.1.mk' H := by
    intro a ha
    obtain ⟨x, hx, ha⟩ := List.mem_flatMap.1 ha
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ha
    exact ((f.f x hx).ins _ (spends_ins hs)).mk'
  intro a; exact (c (f.wd a)).imp_of_mem fun ha hb c => by rwa [k _ ha, k _ hb] at c
theorem cred_loc {ch : WChain} {N fs} (hT : T.Ok) (hH : Inj H') (r : Wv T H' ch) (h : FullL H H' N fs)
    (s : epochs T.P ch.pub ⊆ fs) : Credited T.P H' ch.pub N ↔ Credited T.P H ch.pub N := by
  rw [Credited, h.cm]
  refine and_congr_right' (forall₂_congr fun a ha => ?_)
  obtain ⟨y, hy, p, _, rfl⟩ := mem_shown.1 ha
  obtain ⟨x, hx, rfl⟩ := of_mem_pub hy
  have := r.le hT hH hx; have l := forms_lt hx
  have : x.1 / T.P.E ≤ (ch.length - 1) / T.P.E := Nat.div_le_div_right (by omega)
  rw [h.nf _ (s (by simp [epochs]; omega))]
theorem loc_nf_distinct {N N' f f'} (h : Agree H H' (calls T H ch ++ N.calls H [f] ++ N'.calls H [f']))
    (c : NfDistinct T H' ch N N' f f') : NfDistinct T H ch N N' f f' := by
  simp only [ag_append] at h
  have a := Full.loc h.1.2; have b := Full.loc h.2
  rw [NfDistinct, a.cm, b.cm, a.nf _ (by simp), b.nf _ (by simp)] at c
  exact fun w => c ((chain_loc h.1.1).wd w)
theorem loc_nf_spend_only {N f} (h : Agree H H' (calls T H ch ++ N.calls H [f]))
    (c : NfSpendOnly T H' ch N f) : NfSpendOnly T H ch N f := by
  simp only [ag_append] at h
  have a := Full.loc h.2
  rw [NfSpendOnly, a.cm, a.nf _ (by simp)] at c
  exact fun w => c ((chain_loc h.1).wd w)
theorem covers_loc (hT : T.Ok) (hH : Inj H') {ch : WChain} {Ns : List (Full Nat)} (r : Wv T H' ch)
    (h : Agree H H' (Ns.flatMap (·.calls H (epochs T.P ch)))) (c : Covers T.P H' ch.pub Ns) : Covers T.P H ch.pub Ns := by
  have g := fun N hN => Full.loc (ag_flat.1 h N hN)
  intro a b
  exact c (fun N hN => (cred_loc hT hH r (g N hN) (by rw [epochs_pub])).2 (a N hN))
    (by rwa [List.map_congr_left fun N hN => (g N hN).cm])
theorem loc_supply_balance (hT : T.Ok) (hH : Inj H') {Ns : List (Full Nat)}
    (h : Agree H H' (calls T H ch ++ Ns.flatMap (·.calls H (epochs T.P ch)))) (c : SupplyBalance T H' ch Ns) : SupplyBalance T H ch Ns := by
  have f := chain_loc (ag_append.1 h).1
  intro w
  have w' := (chain_loc (ag_append.1 h).1).wd w
  have mcm := f.mcm hT w
  have un := f.unspent hT w
  obtain ⟨a, b, c, d, e, g, i⟩ := c w'
  rw [List.map_congr_left fun N hN => (f.spent N hN).1, List.map_congr_left fun N hN => (f.spent N hN).2] at c
  rw [f.made, List.map_congr_left mcm] at d
  rw [un] at g
  refine ⟨fun x hx => (f.f x hx).bal.1 (a x hx), fun x hx N hN => ?_, c, d, f.apart.1 e, g,
    covers_loc hT hH w'.wv (ag_append.1 h).2 i⟩
  obtain ⟨y, hy, l, m⟩ := b x hx N hN
  exact ⟨y, hy, l, by rwa [(f.f y hy).makes, ((f.f x hx).ins N hN).tri] at m⟩
theorem loc_covers_weak (hT : T.Ok) (hH : Inj H') {Ns : List (Full Nat)}
    (h : Agree H H' (calls T H ch ++ Ns.flatMap (·.calls H (epochs T.P ch)))) (c : CoversWeak T H' ch Ns) : CoversWeak T H ch Ns :=
  fun w => have w := (chain_loc (ag_append.1 h).1).wv w; covers_loc hT hH w (ag_append.1 h).2 (c w)
theorem loc_meet_shared_input {ℓ Y} (h : Agree H H' (calls T H ch ++ formCalls T H (T.par r) ch.pub Y))
    (c : MeetSharedInput T H' r ch ℓ Y) : MeetSharedInput T H r ch ℓ Y := fun a b x hx d =>
  have f := chain_loc (ag_append.1 h).1
  c (f.wd a) (at_loc f (ag_append.1 h).2 b) x hx
    (d.imp_right (psi_loc (f.f x hx) (WForm.locV (form_ag (ag_append.1 h).2))).2)
theorem loc_covers_apart (hT : T.Ok) (hH : Inj H') {Ns : List (Full Nat)}
    (h : Agree H H' (calls T H ch ++ Ns.flatMap (·.calls H (epochs T.P ch)))) (c : CoversApart T H' ch Ns) :
    CoversApart T H ch Ns := fun w =>
  have f := chain_loc (ag_append.1 h).1
  (c (f.wd w)).imp (covers_loc hT hH (f.wd w).wv (ag_append.1 h).2) (And.imp_right f.apart.1)
theorem loc_tags_distinct {N N' f f'} (h : Agree H H' (calls T H ch ++ N.calls H [f, f'] ++ N'.calls H [f']))
    (c : TagsDistinct T H' ch N N' f f') : TagsDistinct T H ch N N' f f' := by
  simp only [ag_append] at h
  have a := Full.loc h.1.2; have b := Full.loc h.2
  rw [TagsDistinct, a.cm, b.cm, a.nf f (by simp), a.nf f' (by simp), b.nf _ (by simp)] at c
  exact fun w => c ((chain_loc h.1.1).wd w)
theorem loc_fresh_form (hT : T.Ok) (hH : Inj H') {ℓ Y} (h : Agree H H' (calls T H ch ++ formCalls T H (T.par r) ch.pub Y ++
    Y.ins.flatMap (·.calls H (epochs T.P ch)))) (c : FreshForm T H' r ch ℓ Y) : FreshForm T H r ch ℓ Y := by
  simp only [ag_append, ag_flat] at h
  have f := chain_loc h.1.1
  exact fun a b d => c (f.wd a) (at_loc f h.1.2 b) fun N hN =>
    (cred_loc hT hH (f.wd a).wv (Full.loc (h.2 N hN)) (by rw [epochs_pub])).2 (d N hN)
end PrunedLedger.M
