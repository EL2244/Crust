import PrunedLedger.PlanLocality
/-! Locality of the claims -/
namespace PrunedLedger
variable {P : Params} {H H' : Hash Nat} {S : Scheme Nat}

theorem loc_ring_balance {an Y} (h : Agree H H' (Y.callsV P H)) (c : RingBalance P H' an Y) : RingBalance P H an Y := by
  have f := WForm.locV h; intro r
  obtain ⟨a, b⟩ := c ((f.ring an).2 r)
  refine ⟨f.bal.1 a, fun j hj => ?_⟩
  obtain ⟨i, hi, x, y, z⟩ := b j hj
  exact ⟨i, hi, x, by rw [y, (f.w 0 i hi).rho x], f.grounds ▸ z⟩
theorem psi_loc {X Y} (f : FormL P H H' X) (g : FormL P H H' Y) : SamePsi H' X Y ↔ SamePsi H X Y := by
  rw [SamePsi, f.makes, g.makes, SamePsi]
theorem loc_ring_sharing {an an' X Y} (h : Agree H H' (X.callsV P H ++ Y.callsV P H)) (c : RingSharing P H' an an' X Y) :
    RingSharing P H an an' X Y := by
  have f := WForm.locV (ag_append.1 h).1; have g := WForm.locV (ag_append.1 h).2
  rw [RingSharing, f.ring, g.ring, psi_loc f g, f.tx, g.tx, f.grounds, g.grounds] at c
  intro a b d; refine (c a b d).imp_right (Or.imp_left ?_)
  rintro ⟨N, hN, N', hN', e⟩
  exact ⟨N, hN, N', hN', by rw [← (f.ins N hN).cm, e, (g.ins N' hN').cm]⟩
theorem loc_birth_order {ch ℓ x w} (h : Agree H H' (callsV P H ch ++ (.pub, [x.id]) :: w.calls P H x))
    (c : BirthOrder P H' ch ℓ x w) : BirthOrder P H ch ℓ x w := by
  simp only [ag_append, ag_cons] at h
  have f := chain_loc h.1; have g := Wit.loc h.2.2
  rw [BirthOrder, f.witV, (f.an _).an, g.v h.2.1] at c
  intro a b d v; refine (c a b d v).imp_right fun c s hs => ?_
  obtain ⟨⟨i, Y, hY, m⟩, n⟩ := c s hs
  refine ⟨⟨i, Y, hY, ?_⟩, fun e he hb => ?_⟩
  · rwa [(f.f _ hY).makes, (g.ins _ (List.of_mem_zip hs).1).tri] at m
  · obtain ⟨r, hr, o⟩ := v.2.2.2.2.2.2.2.1 s hs e he hb
    have := g.nf s hs r hr; rw [o.1] at this; rw [← this]; exact n e he hb
theorem loc_leaf_made {ch t} (h : Agree H H' (callsV P H ch ++ t.calls)) (c : LeafMade P H' ch t) : LeafMade P H ch t := by
  have f := chain_loc (ag_append.1 h).1
  rwa [LeafMade, f.witV, f.made, Tri.loc (ag_append.1 h).2] at c
theorem spends_ins {Y : WForm} {s} (h : s ∈ Y.spends) : s.1 ∈ Y.ins :=
  let ⟨j, hj, h⟩ := List.mem_flatMap.1 h; List.mem_flatMap.2 ⟨j, hj, (List.of_mem_zip h).1⟩
theorem loc_spend_window {ch} (h : Agree H H' (callsV P H ch)) (c : SpendWindow P H' ch) : SpendWindow P H ch := by
  have f := chain_loc h
  have k : ∀ a ∈ (forms ch).flatMap fun x => x.2.spends.map fun s => (x.1, s), a.2.1.mk' H' = a.2.1.mk' H := by
    intro a ha
    obtain ⟨x, hx, ha⟩ := List.mem_flatMap.1 ha
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ha
    exact ((f.f x hx).ins _ (spends_ins hs)).mk'
  intro a; exact (c (f.witV.2 a)).imp_of_mem fun ha hb c => by rwa [k _ ha, k _ hb] at c
theorem covers_loc {ch : WChain} {Ns : List (Full Nat)} (r : Rules P ch.pub)
    (h : Agree H H' (Ns.flatMap (·.calls H (epochs P ch)))) (c : Covers P H' ch.pub Ns) : Covers P H ch.pub Ns := by
  have g := fun N hN => Full.loc (ag_flat.1 h N hN)
  intro a b
  exact c (fun N hN => (cred_loc r (g N hN) (by rw [epochs_pub])).2 (a N hN))
    (by rwa [List.map_congr_left fun N hN => (g N hN).cm])
theorem loc_supply (hP : P.Ok) {ch} {Ns : List (Full Nat)}
    (h : Agree H H' (callsV P H ch ++ Ns.flatMap (·.calls H (epochs P ch)))) (c : SupplyForm P H' ch Ns) : SupplyForm P H ch Ns := by
  have f := chain_loc (ag_append.1 h).1
  intro w
  obtain ⟨a, b, c, d, e, g, i⟩ := c (f.wd.2 w)
  rw [List.map_congr_left fun N hN => (f.spent N hN).1, List.map_congr_left fun N hN => (f.spent N hN).2] at c
  rw [f.made, List.map_congr_left (f.mcm hP w.1.1)] at d
  rw [f.unspent hP w.1.1] at g
  refine ⟨fun x hx => (f.f x hx).bal.1 (a x hx), fun x hx N hN => ?_, c, d, f.apart.1 e, g,
    covers_loc w.1.1 (ag_append.1 h).2 i⟩
  obtain ⟨y, hy, l, m⟩ := b x hx N hN
  exact ⟨y, hy, l, by rwa [(f.f y hy).makes, ((f.f x hx).ins N hN).tri] at m⟩
theorem loc_covers_weak {ch} {Ns : List (Full Nat)}
    (h : Agree H H' (callsV P H ch ++ Ns.flatMap (·.calls H (epochs P ch)))) (c : CoversWeak P H' ch Ns) : CoversWeak P H ch Ns := by
  have f := chain_loc (ag_append.1 h).1
  have g := fun N hN => Full.loc (ag_flat.1 (ag_append.1 h).2 N hN)
  intro w n a b
  refine c (fun x hx => ⟨(w x hx).1, (w x hx).2.1, fun j hj => ?_⟩) n
    (fun N hN => (cred_loc' (fun y hy => ?_) (g N hN) (by rw [epochs_pub])).2 (a N hN))
    (by rwa [List.map_congr_left fun N hN => (g N hN).cm])
  · rw [(f.an _).an]; exact ((f.f x hx).w _ j hj).vw.2 ((w x hx).2.2 j hj)
  · rw [forms_pub'] at hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; exact (w x hx).2.1
theorem loc_distinct_nullifiers {ch N N' f f'} (h : Agree H H' (callsV P H ch ++ N.calls H [f] ++ N'.calls H [f']))
    (c : DistinctNullifiers P H' ch N N' f f') : DistinctNullifiers P H ch N N' f f' := by
  simp only [ag_append] at h
  have a := Full.loc h.1.2; have b := Full.loc h.2
  rwa [DistinctNullifiers, (chain_loc h.1.1).wd, a.cm, b.cm, a.nf _ (by simp), b.nf _ (by simp)] at c
theorem loc_nullifier_only_spend {ch N f} (h : Agree H H' (callsV P H ch ++ N.calls H [f]))
    (c : NullifierOnlySpend P H' ch N f) : NullifierOnlySpend P H ch N f := by
  simp only [ag_append] at h
  have a := Full.loc h.2
  rwa [NullifierOnlySpend, (chain_loc h.1).wd, a.cm, a.nf _ (by simp)] at c
theorem at_loc {ch ℓ Y} (f : ChL P H H' ch) (g : FormL P H H' Y) : AtAnchor P H' ch ℓ Y ↔ AtAnchor P H ch ℓ Y := by
  rw [AtAnchor, (f.an _).an, g.ring]
theorem loc_no_preemption {ch ℓ Y} (h : Agree H H' (callsV P H ch ++ Y.callsV P H))
    (c : NoPreemption P H' ch ℓ Y) : NoPreemption P H ch ℓ Y := by
  have f := chain_loc (ag_append.1 h).1; have g := WForm.locV (ag_append.1 h).2
  intro a b x hx d
  exact c (f.wd.2 a) ((at_loc f g).2 b) x hx (d.imp_right (psi_loc (f.f x hx) g).2)
theorem Own.loc {o : Own} {fs} (h : Agree H H' (o.calls H fs)) :
    (o.1.Of H' o.2.1 o.2.2 ↔ o.1.Of H o.2.1 o.2.2) ∧ FullL H H' o.1 fs :=
  ⟨by rw [Full.Of, (ag_cons.1 h).1, Full.Of], Full.loc (ag_cons.1 h).2⟩
theorem loc_approval_owner {an Y} {runs : List (Run Nat)} {avk β N f f' j} (h : Agree H H' (Y.calls P H ++ runs.flatMap (·.calls P H) ++
    Own.calls H (N, avk, β) [f] ++ (Y.v j).ins.flatMap (·.calls H [f'])))
    (c : ApprovalOwner P H' S an Y runs avk β N f f' j) : ApprovalOwner P H S an Y runs avk β N f f' j := by
  simp only [WForm.calls, ag_append, ag_flat] at h
  obtain ⟨⟨⟨⟨v, s⟩, r⟩, o⟩, i⟩ := h
  have v := WForm.locV v; have s := WForm.locS (P := P) (S := S) v.tx s; have o := Own.loc o
  have r := fun R hR => Run.loc (r R hR)
  intro a b d e hj k
  refine c ((v.ring _).2 a) (s.1.2 b) (fun R hR => (r R hR).ok.2 (d R hR)) ((s.2 _ _ r).2 e) hj (k.imp ?_ ?_)
  · rintro ⟨k, N', hN, k'⟩
    have := Full.loc (i N' hN)
    exact ⟨o.1.2 k, N', hN, by rwa [this.pk, this.cm, this.nf _ (by simp), o.2.pk, o.2.cm, o.2.nf _ (by simp)]⟩
  · rintro ⟨R, hR, k, x, hx, k'⟩
    exact ⟨R, hR, k, x, hx, by rw [((r R hR).op x hx).1, ((r R hR).op x hx).2.2, k']⟩
theorem on_loc {R Y} (r : RunL P H H' R) (f : FormL P H H' Y) : On P H' R Y ↔ On P H R Y := by
  rw [On, r.ok, r.tx, f.tx]
theorem disp_loc {R Y} (r : RunL P H H' R) (f : FormL P H H' Y) (ok : R.Ok P H)
    (c : Truth H' R Y ∧ Obeys P H' R Y) : Truth H R Y ∧ Obeys P H R Y := by
  obtain ⟨⟨e, t⟩, o, w⟩ := c
  obtain ⟨⟨o1, o2, o3, -⟩, -⟩ := ok
  rw [e] at o2
  refine ⟨⟨e, fun x hx => ?_⟩, fun x hx => ⟨fun g hg => ?_, (o x hx).2⟩, fun a b => ?_⟩
  · have m := List.fst_mem_of_mem_zipIdx hx
    have l := f.w 0 x.2 (by have := List.snd_lt_of_mem_zipIdx hx; omega)
    obtain ⟨a, b, c, d⟩ := t x hx
    refine ⟨?_, ?_, fun N hN => ?_, d⟩
    · rw [← List.map_congr_left (f := fun a : DAct Nat => (a.spend, a.N.tri H')) fun a ha => by rw [(r.act _ m a ha).1], a]
      exact List.map_congr_left fun a ha => by rw [(l.act a ha).1]
    · rw [b]; exact List.map_congr_left fun N hN => (l.ins N hN).note
    · obtain ⟨β, hβ, k⟩ := c N hN
      exact ⟨β, hβ, by rwa [Full.Of, r.ak _ m β hβ] at k⟩
  · have := (o x hx).1 g hg
    rwa [r.fee x hx g hg, f.chg (by omega)] at this
  · obtain ⟨i, j, k⟩ := w a b
    refine ⟨i, by rw [← j]; exact (List.map_congr_left fun N hN => (f.ins N hN).note).symm, ?_⟩
    rw [← f.outs, k]
    refine List.map_congr_left fun a ha => ?_
    obtain ⟨c, hc, ha⟩ := List.mem_flatMap.1 (List.mem_filter.1 ha).1
    exact (r.act c hc a ha).1
theorem loc_approval_truth {an Y R} (h : Agree H H' (Y.callsV P H ++ R.calls P H)) (c : ApprovalTruth P H' an Y R) :
    ApprovalTruth P H an Y R := by
  have f := WForm.locV (ag_append.1 h).1; have r := Run.loc (ag_append.1 h).2
  exact fun a b => disp_loc r f b.1 (c ((f.ring _).2 a) ((on_loc r f).2 b))
theorem loc_approval_runs {an Y R R'} (h : Agree H H' (Y.callsV P H ++ R.calls P H ++ R'.calls P H))
    (c : ApprovalRuns P H' an Y R R') : ApprovalRuns P H an Y R R' := by
  simp only [ag_append] at h
  have f := WForm.locV h.1.1
  rwa [ApprovalRuns, f.ring, on_loc (Run.loc h.1.2) f, on_loc (Run.loc h.2) f] at c
theorem loc_approval_gaps {an Y} {Rs : List (Run Nat)} (h : Agree H H' (Y.callsV P H ++ Rs.flatMap (·.calls P H)))
    (c : ApprovalGaps P H' an Y Rs) : ApprovalGaps P H an Y Rs := by
  simp only [ag_append, ag_flat] at h
  have f := WForm.locV h.1
  exact fun a b d => c ((f.ring _).2 a) b fun R hR => (on_loc (Run.loc (h.2 R hR)) f).2 (d R hR)
theorem loc_approval_same_tx {an an' X Y} (h : Agree H H' (X.callsV P H ++ Y.callsV P H)) (c : ApprovalSameTx P H' an an' X Y) :
    ApprovalSameTx P H an an' X Y := by
  have f := WForm.locV (ag_append.1 h).1; have g := WForm.locV (ag_append.1 h).2
  rwa [ApprovalSameTx, f.ring, g.ring, f.tx, g.tx, f.outs, g.outs] at c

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
theorem loc_owner_decides {ch} {runs : List (Run Nat)} {os : List Own} {ℓ Y} (h : Agree H H' (calls P H ch ++
    runs.flatMap (·.calls P H) ++ os.flatMap (·.calls H (epochs P ch)) ++ Y.callsV P H))
    (c : OwnerDecides P H' S ch runs os ℓ Y) : OwnerDecides P H S ch runs os ℓ Y := by
  have l := hon_loc (S := S) (ag_append.1 h).1; have g := WForm.locV (ag_append.1 h).2
  intro a
  obtain ⟨c, d⟩ := c (l.hon a)
  refine ⟨fun o ho k => (c o ho (by rwa [(l.o o ho).cm])).imp
    (cred_loc a.1.1.1 (l.o o ho) (by rw [epochs_pub])).1 fun ⟨x, hx, p⟩ => ⟨x, hx, l.app a o ho x hx p⟩,
    fun b i x hx m => (d ((at_loc l.c g).2 b) i x hx m).imp_left fun ⟨o, ho, p, p'⟩ => ⟨o, ho, p, l.app a o ho x hx p'⟩⟩
theorem loc_theft_bound (hP : P.Ok) {ch} {runs : List (Run Nat)} {os : List Own} (h : Agree H H' (calls P H ch ++
    runs.flatMap (·.calls P H) ++ os.flatMap (·.calls H [])))
    (c : TheftBound P H' S ch runs os) : TheftBound P H S ch runs os := by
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
theorem loc_spend_own_keys {ch R K k N} (h : Agree H H' (callsV P H ch ++ R.calls P H ++ K.calls H k N (epochs P ch)))
    (c : SpendOwnKeys P H' ch R K k N) : SpendOwnKeys P H ch R K k N := by
  simp only [ag_append] at h
  have f := chain_loc h.1.1; have g := Keys.loc h.2
  intro a x hx o d e
  have := c (f.wd.2 a) x hx ((on_loc (Run.loc h.1.2) (f.f x hx)).2 o) d (by rwa [g.1, g.2.2.pk])
  rwa [accept_loc a.1.1 h.2 (by rw [epochs_pub]), g.1] at this

theorem loc_public_covers {ch} {Ns : List (Full Nat)}
    (h : Agree H H' (callsV P H ch ++ Ns.flatMap (·.calls H (epochs P ch)))) (c : PublicCovers P H' ch Ns) :
    PublicCovers P H ch Ns := fun w =>
  have f := chain_loc (ag_append.1 h).1
  (c (f.wd.2 w)).imp (covers_loc w.1.1 (ag_append.1 h).2) (And.imp_right f.apart.1)
theorem loc_public_tags_apart {ch N N' f f'} (h : Agree H H' (callsV P H ch ++ N.calls H [f, f'] ++ N'.calls H [f']))
    (c : PublicTagsApart P H' ch N N' f f') : PublicTagsApart P H ch N N' f f' := by
  simp only [ag_append] at h
  have a := Full.loc h.1.2; have b := Full.loc h.2
  rwa [PublicTagsApart, (chain_loc h.1.1).wd, a.cm, b.cm, a.nf f (by simp), a.nf f' (by simp), b.nf _ (by simp)] at c
theorem loc_public_no_meet {ch ℓ Y} (h : Agree H H' (callsV P H ch ++ Y.callsV P H ++ Y.ins.flatMap (·.calls H (epochs P ch))))
    (c : PublicNoMeet P H' ch ℓ Y) : PublicNoMeet P H ch ℓ Y := by
  simp only [ag_append, ag_flat] at h
  have f := chain_loc h.1.1
  exact fun a b d => c (f.wd.2 a) ((at_loc f (WForm.locV h.1.2)).2 b) fun N hN =>
    (cred_loc a.1.1 (Full.loc (h.2 N hN)) (by rw [epochs_pub])).2 (d N hN)
theorem loc_public_owner_run {ch} {runs : List (Run Nat)} {o : Own} {f} (h : Agree H H' (calls P H ch ++
    runs.flatMap (·.calls P H) ++ o.calls H [f])) (c : PublicOwnerRun P H' S ch runs o f) : PublicOwnerRun P H S ch runs o f := by
  have l := hon_loc (P := P) (H := H) (H' := H') (S := S) (ch := ch) (runs := runs) (os := [o]) (fs := [f])
    (by simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using h)
  have g := l.o o (by simp)
  intro a; have := c (l.hon a)
  rwa [g.nf _ (by simp), g.note, g.cm] at this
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
    have v : y.2.cms = y.2.change.cm H' := ((a'.2 y hy (y.2.eff.c - 1) (by simp only at hc; omega)).2.2.2.2.1.2.2
      (y.2.fee, y.2.cms) (by simp [Form.inst]; simp only at hc; omega)).2.2.2
    have k2 := hH.eq.1 (k.symm.trans v)
    rw [r.fee _ m i hi] at k2
    exact v.trans ((g.chg hc).trans (congrArg (H .cm) k2.2.symm))
end PrunedLedger
