import FlatLookup.ApprovedPagesFound
/-! Completeness of FL, both kinds: Build's guard never bites, the device answers with pages, the plan lives; the seed alone, as in CellPayComplete and DefaultFormat.whole_seed. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.FL
open List Safe PS
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Au : Auth} {low live x z lane} {q : Req (Note W) W} {p : Plan W} {F : FL W} {kd : Nat} {au vr : W} {r : PS.Ask W} {ys ck j}
local notation "VV" => (Sum.inl (FL.X F) : Vs W)
theorem chk_len (on : ∀ c, P.off c = false) {q ls} (h : F.chk o P kd ys au vr q = some ls) : ls.length = (q.paid o P).length := by
  obtain ⟨_, _, _, _, a, _, rfl⟩ := (chk_iff on).1 h
  simp [SReq.paid, a, ← outsAt_fst (P := P) q]
theorem build_built (hP : P.Ok) (h : F.build o P Au kd low live au vr x r = some (p, ys))
    (hi : ∀ y ∈ r.ins, y.2.pk = (pakV o au vr y.1.2).pk o P) {rg : Prop} (hv : rg → ∀ y ∈ r.ins, y.2.v ≤ P.MAX) : ∃ ck j q all f, Vs.req o P VV au vr x r = some (ck, j, ys, q) ∧
      Built o P Au (fun a => pakV o au vr a.2) (fun j => (pakV o au vr j).nk) x { q with memo := p.q.hd.memo }
        (buildCk o P live (fun a => pakV o au vr a.2) x r.z r.lane q) p all f rg ∧
      p.q.hd.lane = r.lane ∧ p.q.hd.till.toNat < 2 ^ 32 ∧ (F.chk o P kd ys au vr p.q).isSome = true := by
  obtain ⟨⟨ck, j, ys, q⟩, a, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨p, b, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨m, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, g, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  have g := gd.1 g
  simp only [Bool.and_eq_true, decide_eq_true_eq] at g
  obtain ⟨e1, _⟩ := Vs.req_inv a
  obtain ⟨all, f, B⟩ := build_ck (nk := fun j => (pakV o au vr j).nk) hP b (fun y m => ⟨hi y (e1 ▸ m), rfl, rfl⟩) (e1 ▸ hv)
  refine ⟨ck, j, q, all, f, a, B.withMemo m _ (by omega), ?_, B.hd.2.2.2 ▸ build_till b, g.2⟩
  obtain ⟨_, _, b⟩ := Option.bind_eq_some_iff.1 b
  obtain ⟨d, a, c⟩ := Option.bind_eq_some_iff.1 b
  obtain ⟨p, c', rfl⟩ := Option.map_eq_some_iff.1 c
  rw [draft_eq] at a; split at a
  · obtain ⟨gr, _, rfl⟩ := Option.map_eq_some_iff.1 a
    obtain ⟨_, _, c'⟩ := Option.bind_eq_some_iff.1 c'
    obtain ⟨_, _, c'⟩ := Option.bind_eq_some_iff.1 c'
    cases c'; rfl
  · cases a
/-- NO NEW REFUSAL: PS's premises, a live version, live kinds, widths for the payees' boxes, the shape where a kind above 0 takes part -/
theorem build_answers (hP : P.Ok) (ow : P.own = false) (L : Lw o F.X) (ct : F.X.Sized) (kn : kd < F.kn P.branch)
    (a : Vs.req o P VV au vr x r = some (ck, j, ys, q)) (b : ChainCircuits.build o P Au low live (fun a => pakV o au vr a.2) x q r.z [] r.lane = some p)
    (hi : ∀ y ∈ r.ins, y.2.pk = (pakV o au vr y.1.2).pk o P)
    (ad : ∀ y ∈ r.to, (F.X.has y.1.j = true ∧ kind y.1.j < F.kn P.branch ∨ F.X.inner y.1.j = true ∧ y.1.pk = (pakV o au vr y.1.j).pk o P) ∧
      y.2.2.length = F.X.t ∧ Vs.okEk VV y.1.ek ∧ y.1.pk ≠ zero o)
    (sz : 3 + F.X.wide * Vs.cells P r.ins.length r.to.length ≤ 32768) (wi : ∀ u ∈ p.q.outsAt P, ys ≠ [] → u.1.v.toNat < 2 ^ 51 ∧ u.2 < 2 ^ 13)
    (cp : (kd = 0 ∧ ∀ y ∈ ys, y.own = false → kind y.a.j = 0) ∨ let c := Vs.cells P r.ins.length r.to.length; F.shp c (3 + F.X.wide * c) = true)
    (ap : ∀ n ∈ p.q.acts false, ∀ y ∈ ys, n.rcm = o.H DomainTagNumber.rcm [F.X.seedC o vr j r.chg, n.psi] → F.X.fits o n y = false) :
    (F.build o P Au kd low live au vr x r).isSome = true := by
  obtain ⟨e1, _, _, _, ec, ⟨c, ej⟩, l, vs, ey, eo, lv, ly, tt⟩ := Vs.req_inv a
  dsimp only [Vs.s] at ej eo tt
  have hk : Keyed o P (fun a => pakV o au vr a.2) (fun j => (pakV o au vr j).nk) q := fun y m => ⟨hi y (e1 ▸ m), rfl, rfl⟩
  obtain ⟨_, all, f, B⟩ := build_ok (rg := False) hP b hk nofun
  obtain ⟨n, ps, pm⟩ := build_outs hP ow b hk
  rw [eo, zipIdx_cons, map_cons, zipIdx_append, map_append, zipIdx_map, map_map, zipIdx_map, map_map] at pm
  have nc : p.q.hd.n.toNat = P.C * Vs.cells P r.ins.length r.to.length := by
    have := Vs.cells_le hP.C.1 r.ins.length r.to.length
    rw [n, eo, e1]; simp only [length_cons, length_append, length_map, lv, show l.length = r.to.length by rw [← ly, ey, length_map]]; omega
  have cl : p.q.cells.length = Vs.cells P r.ins.length r.to.length := by
    have := hP.C.1
    rw [B.ok.len, ← B.ok.n.1, nc, Par.cells, Nat.add_sub_assoc this, Nat.mul_add_div this, Nat.div_eq_of_lt (by omega)]; rfl
  have pay : ∀ y ∈ l.zipIdx (0 + 1), (ys.find? (F.X.fits o ⟨y.1.1.a.pk, ps y.2, o.H DomainTagNumber.rcm [PS.seed o y.1.1.r (F.X.fp o y.1.1.a) y.1.2 y.1.1.text (PS.hr o y.1.1.a.ek y.1.1.a.pk), ps y.2],
      .ofNat y.1.2.toNat⟩)).isSome = true := fun y m => find?_isSome.2 ⟨y.1.1, ey ▸ mem_map_of_mem (fst_mem_of_mem_zipIdx m), by simp [fits, note]⟩
  have ok : ∀ y ∈ ys, (F.X.has y.a.j = true ∧ kind y.a.j < F.kn P.branch ∨ F.X.inner y.a.j = true ∧ y.a.pk = (pakV o au vr y.a.j).pk o P) ∧ y.text.length = F.X.t ∧
    Vs.okEk VV y.a.ek ∧ y.a.pk ≠ zero o := fun y m => let ⟨⟨_, t⟩, _⟩ := tt y m; ad _ t
  generalize he : ((p.q.outsAt P).filterMap fun x => (ys.find? (F.X.fits o x.1)).map (F.entry o P vr p.q.hd · x.1 x.2)) = es
  have cnt : es.length = ys.length := by
    rw [← he, length_filterMap_eq_countP]; simp only [Option.isSome_map]
    refine (countP_map (p := fun n => (ys.find? (F.X.fits o n)).isSome) (f := fun x : Note W × Nat => x.1)).symm.trans ?_
    rw [outsAt_fst, pm.countP_eq, countP_cons_of_neg, countP_append, countP_map, countP_eq_zero (l := map _ (vs.zipIdx _)).2]
    · exact (countP_eq_length.2 pay).trans (by simp [ey])
    · intro u m h
      obtain ⟨_, _, rfl⟩ := mem_map.1 m; obtain ⟨y, my, h⟩ := find?_isSome.1 h
      exact (ok y my).2.2.2 (congrArg Note.pk (beq_iff_eq.1 h)).symm
    simpa using fun y m => ap _ (pm.symm.subset (.head _)) y m rfl
  generalize hs : (es ++ (range (p.q.cells.length - es.length)).map fun (i : Nat) a => setB o (F.X.filler fun k : Nat => o.H DomainTagNumber.sco [o.H DomainTagNumber.sco [ck, o.num i, o.num k], (p.change o f).psi])
    (F.X.un ((F.X.filler fun k : Nat => o.H DomainTagNumber.sco [o.H DomainTagNumber.sco [ck, o.num i, o.num k], (p.change o f).psi]).getD 5 (zero o))) (F.pt o P vr p.q.hd a)).foldr
    (insBy o fun e => o.H DomainTagNumber.sc (F.X.ct (e 0))) [] = st
  have sp := hs ▸ srt_perm o _ _
  have wd : ∀ e ∈ st, ∀ a, (e a).length = F.X.wide ∧ (F.top o (e a) = F.pt o P vr p.q.hd a ∨ e ∈ es) :=
    fun e m a => (mem_append.1 (sp.subset m)).elim (fun m => by
      obtain ⟨u, mu, g⟩ := mem_filterMap.1 (he ▸ m); obtain ⟨y, fy, rfl⟩ := Option.map_eq_some_iff.1 g
      have := (ok y (mem_of_find?_eq_some fy)).2
      exact ⟨length_set.trans (Vs.entry_len (V := VV) (h := p.q.hd) ct this.1 this.2.1), .inr m⟩) fun m => by
      obtain ⟨_, _, rfl⟩ := mem_map.1 m
      exact ⟨length_set.trans ((show ∀ co, (F.X.filler co).length = F.X.wide from fun _ => Vs.filler_len (V := VV) ct) _), .inl (top_setB L (by simp [filler]; omega) pt_lt)⟩
  have c0 := (B.ok.cells_pos hP).1; have la := B.ok.lenAs
  have sl : st.length = p.q.cells.length := by
    have : ys.length ≤ p.q.cells.length := by rw [cl, ly]; exact Nat.le_max_left ..
    rw [sp.length_eq]; simp [cnt]; omega
  have w2 : ∀ e ∈ st.mapIdx fun a e => e a, e.length = F.X.wide := fun e m => let ⟨_, _, g⟩ := mem_mapIdx.1 m; g ▸ (wd _ (getElem_mem _) _).1
  have fl : (st.mapIdx fun a e => e a).flatten.length = F.X.wide * st.length := by rw [length_flatten, map_congr_left w2, map_const', sum_replicate_nat, Nat.mul_comm, length_mapIdx]
  have pa := parse_put (o := o) (vr := vr) (A := (p.change o f).psi) (rcm := (p.change o f).rcm) (w := (p.change o f).v) (j := j) (v := r.chg) w2
  generalize hm : F.w0 o (F.mk0 o P kd vr p.q.hd) :: F.X.ownRec o vr (p.change o f).psi (p.change o f).rcm (p.change o f).v j r.chg ++ (st.mapIdx fun a e => e a).flatten = m
  have mk : F.mark o (p.withMemo m).q.hd = F.mk0 o P kd vr p.q.hd := by
    have := L.ver; have : F.mk0 o P kd vr p.q.hd < 2 ^ 64 := ite_lt; have := Nat.le_mul_of_pos_right F.X.wide (cl ▸ c0)
    show F.X.un (m.headD _) / _ % _ = _
    rw [← hm, cons_append, headD_cons, w0, L.un _ (by unfold wide at *; omega)]; omega
  replace pa : F.X.parse o (F.sH o (p.withMemo m).q.hd).memo =
      some (F.X.ownRec o vr (p.change o f).psi (p.change o f).rcm (p.change o f).v j r.chg, st.mapIdx fun a e => e a) := by rw [sH, mk]; subst hm; exact (congrArg _ (ite_eq_left rfl)).trans pa
  have mi : F.X.mine o P au vr (F.sH o (p.withMemo m).q.hd) = some (j, ⟨(pakV o au vr j).pk o P, (p.change o f).psi, (p.change o f).rcm, (p.change o f).v⟩,
      fun s => ⟨(pakV o au vr j).pk o P, s, o.H DomainTagNumber.rcm [F.X.seedC o vr j r.chg, s], r.chg⟩) := by
    have : (F.sH o (p.withMemo m).q.hd).As.getLast? = some (p.change o f).psi := show p.q.hd.As.getLast? = _ by
      rw [getLast?_eq_getElem?, Plan.change, getD_eq_getElem?_getD, ← la, getElem?_eq_getElem (by omega)]; rfl
    simp [mine, this, pa, ownRec, L.mm, L.up (show j < _ from ej ▸ L.law.inn.1) r.chg.toNat_lt]
  have ln : m.length = 3 + F.X.wide * p.q.cells.length := by rw [← hm, ← sl, ← fl]; simp [ownRec, mask_len]; omega
  have en {i u} (z : i = 0 ∨ let c := Vs.cells P r.ins.length r.to.length; F.shp c (3 + F.X.wide * c) = true) :
      u ∈ F.ents o P i (p.withMemo m).q.hd ↔ ∃ e, st[u.2]? = some e ∧ e u.2 = u.1 := by
    simp only [ents, pa, Option.toList_some, flatMap_singleton, mem_filter, mem_zipIdx_iff_getElem?, getElem?_mapIdx, Option.map_eq_some_iff]
    refine and_iff_left_of_imp fun ⟨_, e, _⟩ => ?_
    have := (List.getElem?_eq_some_iff.1 e).1
    obtain z | z := z <;> simp [Plan.withMemo, B.ok.branch, Nat.ne_zero_of_lt kn, la, ln, cl, z]; omega
  obtain ⟨ls, hl⟩ := Option.isSome_iff_exists.1 (mapM_isSome (l := p.q.outsAt P) (g := fun x => if F.X.isMine o P au vr (F.sH o (p.withMemo m).q.hd) x.1 then some (kept o) else
      if Vs.void o P x.1 then some (Vs.blank o) else F.line o P kd au vr ys (p.withMemo m).q.hd x) fun u mu => by
    split; · rfl
    next g =>
    split; · rfl
    next g' =>
    obtain e | m1 := mem_cons.1 (pm.subset (outsAt_fst p.q ▸ mem_map_of_mem mu))
    · exact absurd (by rw [isMine, mi, e]; simp [ec]) g
    obtain m1 | m1 := (mem_append.1 m1).symm
    · obtain ⟨y, my, e⟩ := mem_map.1 m1
      exact absurd (by rw [← e]; simp [Vs.void]) g'
    · obtain ⟨y, my, e⟩ := mem_map.1 m1
      obtain ⟨y', fy⟩ := Option.isSome_iff_exists.1 (show (ys.find? (F.X.fits o u.1)).isSome = true from e ▸ pay y my)
      have m' := mem_of_find?_eq_some fy
      obtain ⟨i, ei⟩ := getElem?_of_mem (sp.symm.subset (mem_append_left _ (he ▸ mem_filterMap.2 ⟨u, mu, by rw [fy]; rfl⟩)))
      exact Option.isSome_iff_exists.2 ⟨_, (line_iff hP.on).2 ⟨y', fy, ⟨⟨by rw [(tt _ m').2]; exact (ok _ m').1.elim (fun h => by rw [has_out h.1]; exact h.1) fun h => by simp [h.1],
        (ok _ m').2.1, (ok _ m').2.2.1, beq_iff_eq.1 (find?_some (p := F.X.fits o u.1) fy), .head _, fun t => (ok _ m').1.elim (fun h => by rw [(tt _ m').2, has_out h.1] at t; cases t) (·.2)⟩,
        ⟨i, (en (cp.imp_left fun z => by cases w : y'.own <;> simp [z.1, z.2 _ m', w])).2 ⟨_, ei, rfl⟩⟩, wi u mu (ne_nil_of_mem m'), (ok _ m').1.symm.imp (fun h => (tt _ m').2.trans h.1) fun h => B.ok.branch ▸ h.2⟩, rfl⟩⟩)
  have tg : F.tagsOk o P au vr ys (p.withMemo m).q = true := by
    have ie {e} (u : e ∈ es) : ∃ x ∈ p.q.outsAt P, ∃ y, ys.find? (F.X.fits o x.1) = some y ∧ F.entry o P vr p.q.hd y x.1 x.2 = e := by
      simpa only [← he, mem_filterMap, Option.map_eq_some_iff] using u
    have pe {x y a} (u : x ∈ p.q.outsAt P) (v : ys.find? (F.X.fits o x.1) = some y) : F.pl o vr (F.entry o P vr p.q.hd y x.1 x.2 a) = x.2 := by
      have w := mem_of_find?_eq_some v; have := wi x u (ne_nil_of_mem w); have := L.ver; have z := (ok y w).1
      exact pl_entry L (ok y w).2.1 (by simp only [has, inner, beq_iff_eq] at z; omega) (by omega)
    refine all_eq_true.2 fun u mu => Bool.and_eq_true_iff.2 ⟨?_, decide_eq_true ?_⟩
    · obtain ⟨e, a, b⟩ := (en (.inl rfl)).1 (mem_filter.1 mu).1
      obtain ⟨x, mx, y, fy, rfl⟩ := ie ((wd e (mem_of_getElem? a) u.2).2.resolve_left fun z => by
        have := (mem_filter.1 mu).2; rw [padded, ← b, z] at this; simp [pt, Plan.withMemo] at this)
      have f := find?_some (p := F.X.fits o x.1) fy; have my := mem_of_find?_eq_some fy
      refine any_eq_true.2 ⟨x, mx, ?_⟩
      simp only [isMine, mi, fy, Option.any_some, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
      exact ⟨⟨fun z => Bool.false_ne_true ((ap x.1 (outsAt_fst p.q ▸ mem_map_of_mem mx) y my (congrArg Note.rcm z).symm).symm.trans f), Bool.eq_false_iff.2 fun z => (ok y my).2.2.2
        ((congrArg Note.pk (beq_iff_eq.1 f)).symm.trans (by simp only [Vs.void, hP.on, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at z; exact z.2))⟩, beq_iff_eq.2 b.symm⟩
    · classical
      generalize F.pl o vr u.1 = i
      have e0 : F.ents o P 0 (p.withMemo m).q.hd = st.zipIdx.map fun e => (e.1 e.2, e.2) := by
        simp only [ents, pa, Option.toList_some, flatMap_singleton, beq_self_eq_true, Bool.true_or, filter_eq_self.2 fun _ _ => rfl]
        exact ext_getElem (by simp) (by simp)
      rw [countP_filter, e0, countP_map]
      refine Nat.le_trans (countP_mono_left (q := (fun e => decide (∃ a, F.top o (e a) ≠ F.pt o P vr p.q.hd a ∧ F.pl o vr (e a) = i)) ∘ Prod.fst) fun e _ z => decide_eq_true ⟨e.2, ?_⟩) ?_
      · simp only [padded, Function.comp, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at z; exact ⟨z.2.2, z.1⟩
      rw [← countP_map, zipIdx_map_fst, sp.countP_eq, countP_append, countP_eq_zero (l := map _ _).2, ← he, countP_filterMap]
      · refine countP_mono_left fun x mx z => ?_
        cases fy : ys.find? (F.X.fits o x.1) <;> simp only [fy, Option.map_none, Option.map_some, Option.getD_none, Option.getD_some, decide_eq_true_eq, Bool.false_eq_true] at z
        exact let ⟨_, _, z⟩ := z; beq_iff_eq.2 ((pe mx fy).symm.trans z)
      · exact forall_mem_map.2 fun _ _ z => let ⟨_, z, _⟩ := of_decide_eq_true z; z (top_setB L (by simp [filler]; omega) pt_lt)
  have ch : F.chk o P kd ys au vr (p.withMemo m).q = some _ := (chk_iff hP.on).2 ⟨ls, And.intro (by
      show p.q.plain = true
      rw [SReq.plain, ← all_flatMap, B.ok.flat hP, all_map]; exact all_eq_true.2 fun a m => by simp [(B.ok.item a m).nv]) (B.ok.branch ▸ kn),
    fun n e => ⟨_, mi, by cases (B.ok.chg hP).symm.trans e; rw [← ec, ← B.fee.1]; rfl⟩,
    ⟨ne_nil_of_mem ((en (u := ((st[0]'(by omega)) 0, 0)) (cp.imp_left (·.1))).2 ⟨_, getElem?_eq_getElem (by omega), rfl⟩), .inr (congrArg Option.isSome (B.ok.chg hP)),
      .inr ⟨mk, tg⟩⟩, (mapM_zip.1 hl).1,
    fun x m => by have := (mapM_zip.1 hl).2 x m
                  split at this
                  · next g => rw [ite_eq_left g]; exact (Option.some.inj this).symm
                  next g =>
                  rw [ite_eq_right g]; split at this
                  · next g => rw [ite_eq_left g]; exact (Option.some.inj this).symm
                  · next g => rw [ite_eq_right g]; exact this, rfl⟩
  have sh : Vs.shape P VV (p.withMemo m).q.hd = true := Bool.and_eq_true_iff.2 ⟨beq_iff_eq.2 (nc.trans (by rw [← cl, ← la]; rfl)), beq_iff_eq.2 (ln.trans (by rw [← la]; rfl))⟩
  simp only [build, a, b, memo, B.ok.chg hP, he, hs, hm, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  simp [guard, ln, ch, sh, cl, sz]
theorem sweep_answers (hP : P.Ok) (ow : P.own = false) (L : Lw o F.X) (ct : F.X.Sized) (kn : kd < F.kn P.branch) (hN : P.C * Vs.cells P 1 0 ≤ P.maxN)
    (sz : 3 + F.X.wide * Vs.cells P 1 0 ≤ 32768 ∧ let c := Vs.cells P 1 0; F.shp c (3 + F.X.wide * c) = true)
    {a : Acct} {m : Note W} {cap chg : U} (pk : m.pk = (pakV o au vr a.2).pk o P) (v : m.v ≤ P.MAX)
    (e : cap.toNat + chg.toNat = m.v.toNat) (lv : live ((pakV o au vr a.2).mkk o P m) = true) (w : x + P.win.toNat + 1 < 2 ^ 64) :
    (F.build o P Au kd low live au vr x ⟨[(a, m)], [], 0, cap, chg, {}, lane, z⟩).isSome = true := by
  have v := UInt64.le_iff_toNat_le.1 v
  have dr : ∀ (l : W → Bool) c s mm (n : Nat) (f : Nat → W), 2 + n ≤ P.maxN → l ((pakV o au vr a.2).mkk o P m) = true → List.length mm ≤ 2 → (draft o P l (fun a => pakV o au vr a.2) x
      ⟨[(a, m)], [(c, chg.toNat, s)] ++ (range n).map fun a => (zero o, 0, f a), 0, cap.toNat, c, mm, {}⟩ z [] none lane).isSome = true := fun l c s mm n f hn h k => by
    rw [draft_eq, ite_eq_left]; rfl
    simp [bGuard, bTot, bW, bN, bOuts, bFold, ow, sumO, sumV, h, UInt64.size, Function.comp_def, map_const', filter_eq_self.2]; omega
  have := Vs.cells_le hP.C.1 1 0
  obtain ⟨d, a0⟩ := Option.isSome_iff_exists.1 (dr (fun _ => true) (zero o) (zero o) [F.X.par o, o.num true.toNat] 0 (fun _ => z) (by omega) rfl (Nat.le_refl _))
  have rq : Vs.req o P VV au vr x ⟨[(a, m)], [], 0, cap, chg, {}, lane, z⟩ = some _ := Option.bind_eq_some_iff.2 ⟨_, Option.bind_eq_some_iff.2 ⟨d, a0, rfl⟩, rfl⟩
  obtain ⟨p, b⟩ := Option.isSome_iff_exists.1 (build_some (Au := Au) (low := low) hP (dr live _ _ [] (P.C * Vs.cells P 1 0 - (1 + 0 + 1)) _ (by omega) lv (Nat.zero_le _)))
  exact build_answers hP ow L ct kn rq b (fun y h => by cases mem_singleton.1 h; exact pk) nofun sz.1 (fun _ _ n => (n rfl).elim) (.inr sz.2) nofun
/-- THE device answers, with pages, on what Build returns -/
theorem build_press (hP : P.Ok) {A d sd} {c : Card W} (lm : DefaultFormat.lim o P A c = true) (h : F.build o P Au kd low live (c.avk o d sd) (c.view o sd) x r = some (p, ys))
    (hi : ∀ y ∈ r.ins, y.2.pk = (pakV o (c.avk o d sd) (c.view o sd) y.1.2).pk o P) {R : ChainCircuits.Reads W} {y s ln own}
    (e : R.surplus o P p.q.hd y = some s) (nz : ∀ u ∈ y, R.dig u ≠ zero o) : ∃ t,
    press o P A (F.chk o P kd ys) d sd R ys c (c.tag o d sd) ln own p.q y = some t ∧ t.1.1.1.2.2 = if r.ins = [] then [] else [(c.key, p.q.msg o P)] := by
  obtain ⟨_, _, q, _, _, a, B, _, _, k⟩ := build_built (rg := False) hP h hi nofun
  have e1 := (Vs.req_inv a).1
  obtain ⟨ls, k⟩ := Option.isSome_iff_exists.1 k
  have z : y.all (R.dig · != zero o) = true := (Option.all_eq_true ..).2 fun u m => bne_iff_ne.2 (nz u m)
  obtain ⟨t, h, b⟩ : ∃ t, pressL o P d sd R (F.chk o P kd ys) c (c.tag o d sd) ln own p.q y = some t ∧ t.1.1.2.2 = if r.ins = [] then [] else [(c.key, p.q.msg o P)] := by
    split
    · obtain ⟨t, a, b⟩ := press_deposit (ln := ln) hP B (e1.trans ‹_›) k (chk_len hP.on k) e
      exact ⟨_, by rw [pressL, a, z, Bool.or_true]; rfl, b⟩
    · obtain ⟨t, a, b⟩ := pressN_ok (ln := ln) hP B rfl (fun g => ‹¬ _› (e1.symm.trans g)) k (chk_len hP.on k) e
      exact ⟨_, by rw [pressL, a, z, Bool.or_true]; rfl, b⟩
  have p0 := (pressN_inv _ _ _ _ _ hP.on (pressL_inv _ _ _ _ _ (hP.on _) h).1).1
  simp only [ChainCircuits.press, k, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at p0
  obtain ⟨_, _, _, _, ⟨_, _⟩, _, e⟩ := p0
  obtain ⟨l, _, _, _, b', f, rfl⟩ := (chk_iff hP.on).1 k
  obtain ⟨pp, g⟩ := Option.isSome_iff_exists.1 (mapM_isSome (l := t.1.1.1.outs.zip t.1.1.2.1) (g := DefaultFormat.page o P ys) fun x mx => by
    have mx := (of_mem_zip mx).2
    rw [← e] at mx
    obtain ⟨s, ms, es⟩ := mem_map.1 mx
    have : s.first = false ∨ s.fp = zero o ∨ ∃ y ∈ ys, o.H DomainTagNumber.stx y.text = s.text := by
      rcases mem_append.1 ms with ms | ms
      · obtain ⟨i, li, rfl⟩ := getElem_of_mem ms
        have := f ((p.q.outsAt P)[i]'(b' ▸ li), l[i]) (mem_iff_getElem.2 ⟨i, by simp [← b', li], getElem_zip⟩)
        split at this; exact .inl (congrArg Shown.first this)
        split at this; exact .inr (.inl (congrArg Shown.fp this))
        obtain ⟨y, f, _, e⟩ := (line_iff hP.on).1 this; exact .inr (.inr ⟨y, mem_of_find?_eq_some f, (congrArg Shown.text e).symm⟩)
      · obtain ⟨_, _, rfl⟩ := mem_map.1 ms; exact .inl rfl
    unfold DefaultFormat.page; rw [← es]; split; rfl; split; rfl
    next a b => rcases this with g | g | ⟨y, my, g⟩
                · simp [g] at a
                · exact (b g).elim
                · rw [Option.isSome_map, find?_isSome]; exact ⟨y, my, by simp [g]⟩)
  exact ⟨(t, _), by simp only [press, lm, guard, Option.pure_def, ite_true, h, g, Option.bind_eq_bind, Option.bind_some]; rfl, b⟩
end
open Safe.Fam
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4} {P : Par} {ad : Nat} {v : Nat → Dial} (k : DialOk P v) {ch : List (Blk W4 × List (Mt W4))}
local notation "oK" => opsQuadK net chid pk Kp
local notation "H0" => Dial.h (v 0) P
local notation "FF" => famQ net chid pk Kp ad k
local notation "QQ" => Fam.at' FF (length ch)
/-- what Build returns lives -/
theorem bytes_pay {Ver X} (tr : Safe.AllTrue FF Ver X) {B} (hB : Tg B) {L} {Lb : LaneB W4} {Check xs} {s : St W4 (Win W4 × Ch W4) × Lb.S}
    (h : AcceptedN oK P H0 (FF).sch L Lb Check xs ch s) (wi : (QQ).Wide) (hm : (QQ).C ≤ (v ch.length).m)
    (wd : ∀ t < ch.length, (v t).p.room ≤ wideQuad P false (v ch.length).d) {F : FL W4} {kd Au' low live au vr x r p ys sig fee n c j q}
    (a : Vs.req oK QQ (.inl F.X) au vr x r = some (c, j, ys, q)) (b : F.build oK QQ Au' kd low live au vr x r = some (p, ys)) (le : n ≤ ch.length)
    (ins : ∀ y ∈ r.ins, accept oK P H0 (now FF ch) (pakV oK au vr y.1.2) y.2 = true ∧ (∃ l ∈ (now FF ch).leaves.take n, y.2.cm oK ∈ l) ∧
      min (QQ).C r.ins.length * (P.x n - (now FF ch).born P (y.2.cm oK)) ≤ (v ch.length).R)
    (coin : r.ext.coin = 0 ∨ ∀ y ∈ Safe.bodies (ch.map (·.1)), y.coin ≠ r.ext.coin) (till : r.ext.till = 0 ∨ ch.length ≤ r.ext.till)
    (age : ch.length < (P.x n + 2) * P.E) (win : (QQ).win = 0 ∨ P.x n ≤ x + (QQ).win.toNat) (hfee : fee ≤ r.cap.toNat) (room : ch.length + 1 < 2 ^ P.dH)
    (hs : sig.map Row.shape = ((FF).Au ch.length).shape ∧ (QQ).ok (((FF).Au ch.length).met (val oK) p.au (p.q.msg oK QQ) sig) = true) :
    LivesOr net chid pk Kp ad k ch X B L Lb Check xs s (fun a => pakV oK au vr a.2) (fun j => (pakV oK au vr j).nk) { q with memo := p.q.hd.memo }
      (buildCk oK QQ live (fun a => pakV oK au vr a.2) x r.z r.lane q) p sig fee n := by
  obtain ⟨_, _, _, _, _, a', Bt, _, t, _⟩ := build_built (rg := ∀ y ∈ r.ins, y.2.v ≤ P.MAX) ((FF).ok _) b (fun y m => by
    have := (ins y m).1
    simp only [accept, k.base.1.on, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at this
    exact this.1.1) id
  cases a.symm.trans a'
  obtain ⟨e1, _, e3, e4, _⟩ := Vs.req_inv a
  rw [← e1] at ins Bt; rw [← e4] at coin till; rw [← e3] at hfee
  exact whole_live k tr hB h wi hm wd (q := { q with memo := p.q.hd.memo }) Bt.range le ins coin ⟨till, t⟩ age win hfee room hs
/-- SEED ALONE, either kind: each note credited to an account below the cap is swept by Build, gets its pages, and lives -/
theorem whole_seed {Ver X} (tr : Safe.AllTrue FF Ver X) {B} (hB : Tg B) {L} {Lb : LaneB W4} {Check xs} {s : St W4 (Win W4 × Ch W4) × Lb.S}
    (h : AcceptedN oK P H0 (FF).sch L Lb Check xs ch s) (wi : (QQ).Wide) (hm : (QQ).C ≤ (v ch.length).m)
    (wd : ∀ t < ch.length, (v t).p.room ≤ wideQuad P false (v ch.length).d) (dl : (QQ).own = false ∧ (QQ).C * Vs.cells QQ 1 0 ≤ (QQ).maxN ∧ (QQ).win.toNat < 2 ^ 63 ∧
      0 < (v ch.length).r ∧ ad ≤ 64) (room : ch.length + 1 < 2 ^ P.dH) {F : FL W4} (law : Lw oK F.X) (ct : F.X.Sized) {kd} (kn : kd < F.kn (QQ).branch)
    (sz : 3 + F.X.wide * Vs.cells QQ 1 0 ≤ 32768 ∧ let c := Vs.cells QQ 1 0; F.shp c (3 + F.X.wide * c) = true)
    {A KL sd i LZ c en} (e : DefaultFormat.enrol oK P A KL ad sd LZ i = some (c, en)) {m mv bs ms}
    (w : m ∈ F.credit oK P H0 kd (c.avk oK ad sd) (c.view oK sd) mv (now FF ch) bs ms) {cap chg : U} (low z) (R : ChainCircuits.Reads W4)
    (val' : m.v ≤ P.MAX ∧ cap.toNat + chg.toNat = m.v.toNat) (age : P.x ch.length - (now FF ch).born P (m.cm oK) ≤ (v ch.length).R) :
    let au := c.avk oK ad sd; let vr := c.view oK sd; let x := (ch.length - 1) / P.E; let live := (now FF ch).live oK P H0
    ∃ g ∈ F.found oK P kd au vr mv (rows bs) ms, g.nt = m ∧ let r : PS.Ask W4 := ⟨[((0, g.j), m)], [], 0, cap, chg, {}, zero oK, z⟩
    let sig := (⟨1, [KL (c.seed oK sd)], (oK).H DomainTagNumber.hv [vr]⟩ : Quo W4).rows oK (v ch.length).r ad [0]
    ∃ p ys c0 j0 q t, F.build oK QQ ((FF).Au ch.length) kd low live au vr x r = some (p, ys) ∧ Vs.req oK QQ (.inl F.X) au vr x r = some (c0, j0, ys, q) ∧
      press oK QQ A (F.chk oK QQ kd ys) ad sd R ys c en none false p.q none = some t ∧
      ((FF).Au ch.length).ports (val oK) p.au (p.q.msg oK QQ) sig ⊆ t.1.1.1.2.2 ∧ ∀ fee ≤ cap.toNat,
      LivesOr net chid pk Kp ad k ch X B L Lb Check xs s (fun a => pakV oK au vr a.2) (fun j => (pakV oK au vr j).nk) { q with memo := p.q.hd.memo }
        (buildCk oK QQ live (fun a => pakV oK au vr a.2) x r.z r.lane q) p sig fee ch.length := by
  intro au vr x live
  simp only [credit, mem_eraseDups, mem_map, mem_filter] at w
  obtain ⟨g, ⟨gm, acc⟩, rfl⟩ := w
  refine ⟨g, gm, rfl, ?_⟩
  intro r sig
  have hQ : (QQ).Ok := (FF).ok ch.length
  have e1 : enrol1 oK QQ KL ad sd i LZ = some (c, en) := by simpa only [enrol1, hQ.on, k.base.1.on] using (DefaultFormat.enrol_one k.base.1.on e).2
  have lm : DefaultFormat.lim oK QQ A c = true := by
    obtain ⟨_, u⟩ := Option.ite_none_right_eq_some.1 e1; cases u
    exact Bool.or_eq_true_iff.2 (.inr (any_eq_true.2 ⟨i, mem_range.2 (DefaultFormat.enrol_one k.base.1.on e).1, beq_self_eq_true _⟩))
  have ac := acc
  simp only [accept, k.base.1.on, Bool.false_or, Bool.and_eq_true, beq_iff_eq, any_eq_true, contains_iff_mem] at ac
  have : x ≤ ch.length - 1 := Nat.div_le_self ..
  have := Nat.pow_le_pow_right (n := 2) (by omega) k.base.1.d.2
  obtain ⟨⟨p, ys⟩, b⟩ := Option.isSome_iff_exists.1 (sweep_answers (Au := (FF).Au ch.length) (kd := kd) (low := low) (live := live)
    (x := x) (z := z) (lane := zero oK) (a := (0, g.j)) hQ dl.1 law ct kn dl.2.1 sz ac.1.1 val'.1 val'.2 ac.2 (by have := dl.2.2.1; omega))
  have hi : ∀ y ∈ r.ins, y.2.pk = (pakV oK au vr y.1.2).pk oK QQ := fun y g => by cases mem_singleton.1 g; exact ac.1.1
  obtain ⟨c0, j0, q, _, _, a, Bt, bl, _⟩ := build_built (rg := False) hQ b hi nofun
  obtain ⟨e0, e2, _, e4, _⟩ := Vs.req_inv a
  obtain ⟨rfl, hs, po⟩ := single_rows e1 dl.2.2.2.1 (k.each ch.length).2 dl.2.2.2.2 (p.q.msg oK QQ)
  obtain ⟨t, pr, sg⟩ := build_press (ln := none) (own := false) hQ lm b hi (no_section R bl (Bt.hd.2.2.1.trans (congrArg Ext.coin e4)) (Bt.hd.1.trans e2)) nofun
  have pa : p.au = au := (Bt.au.resolve_right fun g => cons_ne_nil _ _ (e0.symm.trans g.1)).2.2
  have ln := congrArg length h.split.1.toNode.split.1.arch.2.2
  have u := P.x_hi ch.length; have := k.base.1.lag
  have wx : P.x ch.length ≤ x := Nat.div_le_div_right (Nat.sub_le ..)
  rw [← show p.au = c.avk oK ad sd from pa] at hs
  refine ⟨p, ys, c0, j0, q, t, b, a, pr, by rw [sg, ite_eq_right (cons_ne_nil _ _)]; exact po, fun fee hf => ?_⟩
  refine bytes_pay (r := r) (sig := sig) k tr hB h wi hm wd a b (Nat.le_refl _) (fun y g => ?_) (.inl rfl) (.inl rfl)
    (by rw [Nat.add_mul] at u ⊢; omega) (.inr (Nat.le_add_right_of_le wx)) hf room hs
  cases mem_singleton.1 g
  refine ⟨acc, by rw [take_of_length_le (by simpa [leavesM] using Nat.le_of_eq ln)]; exact ac.1.2, ?_⟩
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_right ..)) (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _)) age)
end LedgerRules.ChainCircuits.FL
#print axioms LedgerRules.ChainCircuits.FL.build_answers
#print axioms LedgerRules.ChainCircuits.FL.build_press
#print axioms LedgerRules.ChainCircuits.FL.bytes_pay
#print axioms LedgerRules.ChainCircuits.FL.whole_seed
