import InBand.CheckedInstructionSteps
/-! Give, Block, calls; one weight bounds the plays of both sides -/
namespace PrivacyGame.PrimeChecked
open PrunedLedger Hide
set_option linter.unusedSectionVars false
variable [Dial]
set_option synthInstance.maxSize 4000
variable {U N : Nat} {P : Par} {ω : K Tag Nat → Nat} {n : T → T}
  {C : Pub (sig U)} {A : Aux} {W : List (Loc U × Nat)} {σ : Hid (Hon U) (Id U)}
local notation "G" => sig U
variable {t : Bool → Bool} {κ : Bool → Ans (sig U) × Hon U × Aux → Play Tag}
theorem PubOk.old (k : PubOk C A W) {u p d x} (m : C.pays.lookup u = some p) (i : x ∈ (p d).ins) : x.Old C :=
  let ⟨_, g⟩ := Option.isSome_iff_exists.1 (k.bk d u _ (k.pays u p m d).2 x i); k.dom d _ (look_mem g)
theorem Inv.grow (k : PubOk C A W) (I : Inv P C A W σ) {C' : Pub G} {gv new nb}
    (hp : C'.pays = C.pays) (ht : C.t ≤ C'.t) (ha : (C'.K σ.s).adr = (C.K σ.s).adr) (hb : (C'.K σ.s).pays = (C.K σ.s).pays)
    (hn : (C'.K σ.s).notes = (C.K σ.s).notes ++ nb)
    (hd : new.map (fun y : Hd × NT U => y.1) = nb.map (·.1))
    (hg : A.gv ⊆ gv) (hs : ∀ y ∈ new, Kind C.pays σ.s σ.h gv σ.D y)
    (hc : ∀ v ∈ vals C'.L.flatten, v ∈ σ.ans ∨ ∃ i p y κ, (y.u ∈ C'.landed ∨ κ = .chg) ∧ (loc i p y κ, v) ∈ W) :
    Inv P C' { A with gv := gv } W { σ with h := { σ.h with notes := σ.h.notes ++ new } } := by
  have gr : Grow C.pays C'.pays σ.h { σ.h with notes := σ.h.notes ++ new } := ⟨hp ▸ id, id, look_app⟩
  have ad : adrs (C'.K σ.s) = adrs (C.K σ.s) := by funext w; simp only [adrs, ha]
  have en : ∀ {u p e}, (C.K σ.s).pays.lookup u = some p → Fit σ.h (C.K σ.s) p e →
      Fit { σ.h with notes := σ.h.notes ++ new } (C'.K σ.s) p e := fun a g =>
    ⟨g.1.imp fun _ _ => look_app, g.2, g.3.trans (by rw [rest_app hn (k.bk _ _ _ a)])⟩
  have l := I.link
  exact ⟨hp ▸ ⟨l.1, l.2, fun u p e a b => (l.3 u p e a b).imp_left (en (k.pays u p a _).2), l.4, hb ▸ fun u p a c => l.5 u p a (c.of (own_app hn (k.bk _ _ _ a)).symm),
      hb ▸ fun u p e a b => en a (l.6 u p e a b), hb ▸ fun x m => (l.z x m).imp_right (·.trans_le ht), l.8⟩,
    List.forall_mem_append.2 ⟨fun y m => (I.nts y m).mono gr hg fun _ => id,
      fun y m => (hs y m).mono gr (fun _ => id) fun _ => id⟩,
    by simp only [hn, List.map_append, I.dom, hd], ad ▸ I.adr, fun z m => (I.src z m).imp (by simp only [ad]; exact id)
      fun ⟨l, a, b⟩ => ⟨l, a, b.mono gr⟩, fun l m => (I.val l m).imp fun _ g => ⟨g.1.mono gr, g.2⟩, I.box, hc,
    fun x m => (I.ex.1 x m).mono gr fun _ => id, I.ex.2⟩
theorem PubOk.grow (k : PubOk C A W) {C' : Pub G} {gv : List ((Nat × Nat) × Note Nat × Nat)} {nb : Bool → _}
    (hp : C'.toHist = C.toHist) (hn : ∀ d, (C'.K d).notes = (C.K d).notes ++ nb d ∧ (C'.K d).pays = (C.K d).pays ∧
      (C'.K d).vers = (C.K d).vers) (ho : ∀ x, Hd.Old C x → Hd.Old C' x) (hb : ∀ d, ∀ y ∈ nb d, Hd.Old C' y.1)
    (hs : ∀ u ∈ C'.landed, ∃ p, C.pays.lookup u = some p ∧ ∀ d, (p d).ins ⊆ (C'.K d).spent)
    (gn : (gv.map fun x => (x.2.1.pk, x.1.2, x.2.1.rcm, x.2.2)).Nodup) (ha : ∀ d, (C'.K d).adr = (C.K d).adr)
    (hl : ∀ u ∈ C'.landed, u ∈ C.landed ∨ ∀ p, C.pays.lookup u = some p → ∀ d, ∀ o ∈ (p d).outs, o.2.1 →
      .slot u o.1 ∈ (nb d).map (·.1)) : PubOk C' { A with gv := gv } W := by
  refine ⟨hp ▸ k.adm, hp ▸ fun u p m d => (hn d).2.1 ▸ k.pays u p m d,
    fun d => (hn d).2.1 ▸ fun u p a x i => ?_, fun d y m => let ⟨p, g⟩ := k.vr d y ((hn d).2.2 ▸ m)
      ⟨p, (hn d).2.1 ▸ g.1, rest_app (hn d).1 (k.bk d _ _ g.1) ▸ g.2⟩,
    fun d => (hn d).1 ▸ List.forall_mem_append.2 ⟨fun y m => ho _ (k.dom d y m), hb d⟩, hp ▸ hs, gn,
    hp ▸ k.ups, hp ▸ k.ok, fun d => ha d ▸ (hn d).2.1 ▸ k.ex.1 d, hp ▸ k.ex.2, fun u m p a d o c e => by
      rw [hp] at a; rw [(hn d).1, List.map_append, List.mem_append]
      exact (hl u m).imp (k.ex.3 u · p a d o c e) (· p a d o c e), k.ex.4, k.ex.5⟩
  obtain ⟨y, g⟩ := Option.isSome_iff_exists.1 (k.bk d u p a x i); rw [(hn d).1, look_app g]; rfl
theorem Inv.ent (I : Inv P C A W σ) (k : PubOk C A W) {x} (m : x ∈ ents σ.h A) : x.1 ∈ A.me.map (·.1) ∧ ∃ p,
    C.pays.lookup x.1 = some p ∧ σ.h.plans.lookup x.1 = some x.2.1 ∧ ((∃ i : Nat, (shut (p σ.s))[i]? = some x.2.2) ∨
      ∃ j o, OutAt C.pays σ.s σ.h x.1 x.2.1 x.2.2 (j, false, o)) := by
  simp only [ents, List.mem_flatMap, List.mem_map, Option.mem_toList] at m
  obtain ⟨r, m, e, b, i, l, rfl⟩ := m
  obtain ⟨_, p, _, _, a, -⟩ := k.ups r m
  refine ⟨List.mem_map.2 ⟨_, look_mem (k.ex.um r m), rfl⟩, p, a.1, b, or_iff_not_imp_left.2 fun c => ?_⟩
  rw [← List.mem_iff_getElem?, shut, List.mem_filter, ← (I.link.ent _ _ _ a.1 b).1.outs.2.2, and_iff_right l] at c
  rcases g : (p σ.s).outs[i]? with _ | ⟨j, _ | _, o⟩ <;> rw [g] at c
  exacts [absurd rfl c, ⟨j, o, b, p, a.1, g⟩, absurd rfl c]
theorem Inv.honest (I : Inv P C A W σ) (k : PubOk C A W) (F : σ.Fix ω tm n) {c x ψ} (m : x ∈ ents σ.h A) :
    Det n (honestT ψ C.L σ.h c (A.ot.lookup c) x) true := by
  classical
  have X := ctx F
  refine (Det.eqT _ _).bind ((Det.each _ _ fun _ _ => .eqT _ _).bind ((X.memW _ _).bind (Det.bind (Det.each (fun y : Hd × NT U =>
    decide (n y.2.N.pk = n (x.2.1.note (ψ x.2.1) x.2.2).pk) && decide (n y.2.N.rcm = n (x.2.1.note (ψ x.2.1) x.2.2).rcm) &&
    decide (n (hn .h .cm y.2.N) = n (hn .h .cm (x.2.1.note (ψ x.2.1) x.2.2)))) _ fun _ _ =>
    Det.bind (Det.eqT _ _) (Det.bind (Det.eqT _ _) (Det.bind (Det.eqT _ _) (.pure rfl)))) (.pure ?_))))
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, X.w]
  refine or_iff_not_imp_left.2 fun e => ?_
  replace e := not_not.1 e
  obtain ⟨me, p, a, b, d⟩ := I.ent k m
  obtain ⟨u, y, i⟩ := x
  have f := (I.link.ent _ _ _ a b).1.outs.1
  cases g : A.ot.lookup c with
  | some l =>
    obtain ⟨_, p', u', q, o, ψ', r, w0, w1, w2, rfl⟩ := k.ex.ot _ (look_mem g)
    obtain ⟨e', j, oa, d1, d2, ek, ho⟩ := I.both w1 w2
    obtain ⟨z, i0, d0⟩ := I.val _ w0
    simp only [Loc.sym, Pos.label, ho, if_true] at i0
    rcases d with ⟨_, d⟩ | ⟨_, _, d⟩
    · cases I.eqv k F (I.link.fil a b d) i0 (e.trans (X.hit d0).symm)
    cases I.eqv k F (I.link.cell d ▸ Int.cel d) i0 (e.trans (X.hit d0).symm)
    obtain ⟨rfl, c, -⟩ := d.fn oa; cases c rfl
    obtain ⟨_, a', c⟩ := d.2; cases a.symm.trans a'
    have h1 : n (coin .h _ 1 _) = _ := X.hit d1
    have h2 : n (coin .h _ 2 _) = _ := X.hit d2.2
    simp [plain, TE.mint, mint, I.link.out oa, ek, cast_w, X.w, h1, h2, ← f.length_eq, (List.getElem?_eq_some_iff.1 c).1]
  | none =>
    simp only [Option.elim, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, or_assoc]
    refine or_iff_not_imp_left.2 fun l => or_iff_not_imp_left.2 fun on => ?_
    obtain ⟨⟨j, s, o⟩, c⟩ : ∃ o, (p σ.s).outs[i]? = some o := ⟨_, List.getElem?_eq_getElem (f.length_eq ▸ Nat.lt_of_not_le l)⟩
    have oa : OutAt C.pays σ.s σ.h u y i (j, s, o) := ⟨b, p, a, c⟩
    cases s
    · obtain ⟨z, mz, rfl⟩ := List.mem_map.1 me
      obtain ⟨_, _, b', a', f⟩ := I.ex.1 z mz; cases b.symm.trans b'; cases a.symm.trans a'
      obtain ⟨v, mv, dv⟩ := f _ _ _ c
      rw [I.link.cell oa, X.hit dv] at e; cases e; exact absurd mv (look_none.1 g)
    obtain ⟨v, mv, ev⟩ := List.mem_map.1 (not_not.1 on)
    obtain ⟨na, z, dz, q⟩ := X.entry (x := .nt false y.t (i + 1) (y.out i) (ψ y) (y.ek i).2) (I.sec1 oa) ev.symm
    obtain ⟨_, p', y', κ, ld, w⟩ := (I.chain v mv).resolve_left na
    obtain ⟨z', iz, dz'⟩ := I.val _ w; cases X.uniq dz' dz
    have sg : y.sg.isSome := by
      generalize Loc.sym _ _ _ = g at iz; cases iz <;> try first | exact q.elim | (cases q.1; done) | (cases q.2.2.1; done)
      rename_i a' g; cases I.link.idx b a'.1 q.2.1; cases b.symm.trans a'.1; exact g
    have s := I.inj k F (.cm oa sg) iz (by cases z <;> exact q)
    have hc : n (hn .h .cm (y.note y.tx i)) = n (hn .h .cm (y.note (ψ y) i)) := by
      cases (Int.cm oa sg).fn (s ▸ iz); exact (X.hit dz).trans ev
    cases κ <;> simp only [loc, Loc.sym, reduceCtorEq, Pos.label, lab, Sym.lab.injEq, Prod.mk.injEq] at s
    have := name_out.1 (congrArg Thing.isOut s.1.symm); rw [← s.1] at this
    obtain ⟨⟨_, z⟩, mz, rfl⟩ := List.mem_map.1 (I.dom ▸ k.ex.lan u ((Thing.out.inj this).1 ▸ ld.resolve_right nofun) p a _ _
      (List.mem_of_getElem? c) rfl)
    obtain ⟨_, _, _, oa', e⟩ := I.nts _ mz
    obtain ⟨rfl, c, -⟩ := oa.fn oa'; cases c rfl
    exact List.any_eq_true.2 ⟨_, List.mem_map_of_mem mz, by simp only [show z.N = _ from e.1, hc]; simp [TE.note, fin, TE.mint, mint]⟩
theorem Inv.lock (I : Inv P C A W σ) (k : PubOk C A W) (F : σ.Fix ω tm n) {c v x} (m : x ∈ ents σ.h A) (hv : v ∈ σ.ans) :
    Det n (lockT σ.s C c v (A.ot.lookup c).isSome x) true := by
  classical
  have X := ctx F
  obtain ⟨me, p, a, b, -⟩ := I.ent k m
  obtain ⟨u, y, i⟩ := x
  have f := (I.link.ent _ _ _ a b).1.outs.1
  refine (Det.eqT _ _).bind ?_
  simp only [show C.pays.lookup u = some p from a, Option.bind_some]
  rcases g : (p σ.s).outs[i]? with _ | ⟨j, s, o⟩
  · exact Det.bind (.pure rfl) (.pure (by simp [← f.length_eq, List.getElem?_eq_none_iff.1 g]))
  simp only [Option.bind_some]
  cases l : (C.K σ.s).adr.lookup o.1
  swap; exact Det.bind (Det.eqT _ _) (.pure (by
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    exact .inr fun e => (X.entry (x := .ek ..) trivial (e.trans (X.w _))).1 hv))
  refine Det.bind (.pure rfl) (.pure ?_)
  cases s; swap
  · have := (k.ex.hon _ _ _ (k.pays _ _ a σ.s).2).1 _ (List.mem_of_getElem? g) rfl
    rw [l] at this; cases this
  obtain ⟨z, mz, rfl⟩ := List.mem_map.1 me
  obtain ⟨_, _, b', a', f⟩ := I.ex.1 z mz; cases b.symm.trans b'; cases a.symm.trans a'
  obtain ⟨v, mv, dv⟩ := f _ _ _ g
  simp only [I.link.cell ⟨b, p, a, g⟩, X.hit dv, X.w, Tm.w.injEq, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  exact .inl (.inl (or_iff_not_imp_left.2 fun e => Option.isSome_iff_exists.2 (look_some (not_not.1 e ▸ mv))))
theorem read_det (k : PubOk C A W) {v} (wh : ∀ d, ((C.K d).adr.lookup (.inl v)).isSome) (x ψ) : ∃ g, ∀ σ n,
    Inv P C A W σ → σ.Fix ω tm n → Det n (readT σ.s (t σ.s) ψ C σ.h A v x) g := by
  unfold readT; split; exact ⟨_, fun _ _ _ _ => .pure rfl⟩
  split; rotate_left; iterate 2 exact ⟨_, fun _ _ _ _ => .pure rfl⟩
  refine ⟨_, fun σ n I F => (DetOf.needAll fun x m => I.honest k F (List.mem_filter.1 m).1).bind ((DetOf.needAll fun y _ => ?_).bind (.pure rfl))⟩
  refine (Det.eqT _ _).bind (.pure ?_)
  obtain ⟨w, e⟩ := Option.isSome_iff_exists.1 (wh σ.s)
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, (ctx F).w]
  refine or_iff_not_imp_right.2 fun c => ?_
  obtain ⟨rfl, g⟩ := (ctx F).eqv (x := .pk ..) (y := .pk ..) trivial trivial
    ((not_not.1 c).trans ((ctx F).hit (I.adr _ _ _ (adr_idx e)).1).symm)
  exact ⟨e, g⟩
theorem step_give (k : PubOk C A W) (v x0) (al : allows P C (.give v x0)) : StepOk N P ω C A W t κ (.give v x0) := fun ih => by
  obtain ⟨ψ, g1⟩ := ask_det (P := P) (ω := ω) k .tx (x0.getRight?.elim [] (·.1.ser))
  obtain ⟨g, hg⟩ := read_det (P := P) (ω := ω) (t := t) k (of_decide_eq_true (Bool.and_eq_true_iff.1 al).2) x0 ψ
  simp only [stepT]
  refine Sim.bind (Sim.ask (fun σ n I F => ⟨g1 σ n I F, I.hear _⟩) (Sim.detB hg ?_))
  obtain ⟨ρ, g0⟩ := ask_det (P := P) (ω := ω) k .wf ([0, 3, 5].map ((g.getD []).getD · 0))
  refine Sim.bind (Sim.ask (fun σ n I F => ⟨g0 σ n I F, I.hear _⟩) ?_)
  cases g.bind _; exact step_same k rfl (ih _)
  rename_i x
  obtain ⟨c, g2⟩ := ask_det (P := P) (ω := ω) k .cm [x.rcm, x.pk, x.v, x.ψ]
  simp only [Option.elim, giveT]
  refine Sim.bind (Sim.ask (fun σ n I F => ⟨g2 σ n I F, I.hear _⟩) ?_)
  split
  swap; exact step_same k rfl (ih _)
  rename_i hc
  obtain ⟨e0, -, -, nw⟩ := hc
  generalize born C.L c = b
  have k' : PubOk (after P C (.give v x0) (.took x.v b)) { A with gv := A.gv ++ [((C.t, v.2), x, c)] } W :=
    k.grow rfl (fun _ => ⟨rfl, rfl, rfl⟩) (fun y => old_tick)
      (fun d y m => by obtain ⟨w, -, rfl⟩ := List.mem_map.1 m; exact Nat.lt_succ_self _) k.spent
      (by rw [List.map_append, List.nodup_append]
          exact ⟨k.gn, by simp, List.forall_mem_map.2 fun y m => List.forall_mem_singleton.2 (nw y m)⟩) (fun _ => rfl) fun _ => .inl
  refine (ih (.took x.v b) _ W k').move fun σ n I F => ?_
  have I' := I.grow k (C' := after P C (.give v x0) (.took x.v b)) (gv := A.gv ++ [((C.t, v.2), x, c)])
    (new := ((C.K σ.s).adr.lookup (.inl v)).toList.map fun w =>
      (.given C.t, ⟨w, (adrs (C.K σ.s) w).idxOf (.inl v) + 1, x.map .w, .w c, 0, b⟩))
    rfl (Nat.le_succ _) rfl rfl rfl (by simp [Function.comp_def]) (List.subset_append_left ..) (fun y m => by
      obtain ⟨w, e, rfl⟩ := List.mem_map.1 m
      have := I.adr _ _ _ (adr_idx (Option.mem_toList.1 e))
      exact ⟨(x, c), ⟨v.2, by simp, this.2⟩, ⟨rfl, rfl⟩, e0 ▸ this.1, Nat.succ_ne_zero _⟩) I.chain
  exact ⟨_, σ.D, I', rfl, fun b u g => I'.enter k' F rfl _ _ _ _ _ _ _ g⟩
theorem Inv.sole (I : Inv P C A W σ) (k : PubOk C A W) (F : σ.Fix ω tm n) {u p b} (a : C.pays.lookup u = some p) :
    Det n (soleT b σ.h A u (p σ.s)) () := by
  obtain ⟨e, c⟩ := I.link.ex a
  have X := ctx F
  have sh := fun j (m : j ∈ shut (p σ.s)) => (List.mem_iff_getElem?.1 m).imp fun _ g => And.intro g (I.link.fil a c g)
  rw [soleT, c]
  refine Det.bind (.pure rfl) ((DetOf.needAll fun j m => ?_).bind (DetOf.needAll fun x m => ?_))
  · refine (X.memW _ _).bind (.pure ?_)
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, List.mem_map, List.mem_filter]
    rintro ⟨_, ⟨z, mz, rfl⟩, g⟩
    obtain ⟨_, -, i⟩ := sh j m
    obtain ⟨_, _, _, _, _, _, _, _, _, -, -, -, ⟨_, d, -⟩ | ⟨d, -⟩⟩ := I.opened i fun o => (X.entry o g.symm).1 (I.ex.2.1 z mz.1 mz.2) <;>
      cases d
  refine (Det.eqT _ _).bind (.pure ?_)
  obtain ⟨m, m'⟩ := List.mem_product.1 (show (x.1, x.2) ∈ _ from m)
  obtain ⟨_, g, i⟩ := sh _ m
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  refine or_iff_not_imp_right.2 fun q => ?_
  obtain ⟨-, p', a', b', ⟨_, d⟩ | ⟨_, _, d⟩⟩ := I.ent k m'
  · obtain ⟨rfl, rfl⟩ := Sym.fil.inj (I.eqv k F i (I.link.fil a' b' d) (not_not.1 q))
    cases a.symm.trans a'; exact ⟨rfl, Option.some.inj (g.symm.trans d)⟩
  · cases I.eqv k F i (I.link.cell d ▸ Int.cel d) (not_not.1 q)
theorem lands_of {b r p} (m : r ∈ A.ups) (h : holds P b r.2) (a : C.pays.lookup r.1.u = some p) :
    r.1.u ∈ C.landed ++ (lands P C A b).map (·.1) := by
  by_cases c : r.1.u ∈ C.landed; exact List.mem_append_left _ c
  obtain ⟨i, e⟩ := Option.isSome_iff_exists.1 (show (A.ups.find? fun x => x.1.u = r.1.u && holds P b x.2).isSome from
    List.find?_isSome.2 ⟨r, m, by simp [h]⟩)
  exact List.mem_append_right _ (List.mem_map.2 ⟨(_, i.1.f), List.mem_filterMap.2 ⟨r.1.u, (List.mem_insertionSort _).2
    (List.mem_filter.2 ⟨List.mem_map.2 ⟨_, look_mem a, rfl⟩, by simpa using c⟩), by rw [e]; rfl⟩, rfl⟩)
theorem mem_vals {m v i me ℓ f wd w} (a : w ∈ vals [body m v i me ℓ f wd]) : ∃ κ : Key, κ.Ok m ∧ w = wd κ := by
  simp only [vals, body, List.flatMap_singleton, List.mem_cons, List.mem_flatMap, List.mem_map, mem_ord,
    List.not_mem_nil, or_false] at a
  rcases a with e | ⟨_, ⟨q, lt, rfl⟩, e | e⟩
  exacts [⟨.chg, trivial, e⟩, ⟨_, ok_kT lt _, e⟩, ⟨_, ok_kT lt _, e⟩]
theorem step_block (k : PubOk C A W) (b) : StepOk N P ω C A W t κ (.block b) := fun ih => by
  simp only [stepT]
  split
  swap; exact step_same k rfl (ih _)
  rename_i hc
  refine Sim.detB (fun σ n I F => Det.each (fun _ => ()) _ fun x m => by
    obtain ⟨-, r, a, e, -⟩ := mem_lands m
    obtain ⟨_, p, _, _, c, -⟩ := k.ups r a
    rw [← e, c.1]; exact Det.bind (.pure rfl) (I.sole k F c.1)) ?_
  have k' : PubOk (after P C (.block b) (.joined (lands P C A b))) A W :=
    k.grow rfl (fun _ => ⟨rfl, rfl, rfl⟩)
      (fun y => by cases y; exacts [Nat.lt_succ_of_lt, List.mem_append_left _, List.mem_append_left _])
      (fun d y m => by
        simp only [List.mem_flatMap, Side.made, List.mem_cons, List.mem_filterMap, Option.map_eq_some_iff] at m
        obtain ⟨x, a, _, -, rfl | ⟨_, -, _, -, rfl⟩⟩ := m <;> exact List.mem_append_right _ (List.mem_map_of_mem a))
      (List.forall_mem_append.2 ⟨fun u m => (k.spent u m).imp fun _ g =>
        ⟨g.1, fun d => List.subset_append_of_subset_left _ (g.2 d)⟩, List.forall_mem_map.2 fun x m => by
        obtain ⟨-, r, a, e, -⟩ := mem_lands m
        obtain ⟨_, p, _, _, c, -⟩ := k.ups r a
        exact ⟨p, e ▸ c.1, fun d z i => List.mem_append_right _ (List.mem_flatMap.2 ⟨x, m, by simp [← e, c.1, i]⟩)⟩⟩) k.gn
      (fun _ => rfl) fun u m => (List.mem_append.1 m).imp_right fun m p a d o c e => by
        obtain ⟨x, mx, rfl⟩ := List.mem_map.1 m
        obtain ⟨w, g⟩ := Option.isSome_iff_exists.1 ((k.ex.hon d _ _ (k.pays _ p a d).2).1 o c e)
        exact List.mem_map.2 ⟨(_, _), List.mem_flatMap.2 ⟨x, mx, List.mem_flatMap.2 ⟨p, Option.mem_toList.2 a, .tail _
          (List.mem_filterMap.2 ⟨o, List.mem_filter.2 ⟨c, e⟩, by rw [g]; rfl⟩)⟩⟩, rfl⟩
  refine (ih (.joined (lands P C A b)) A W k').move fun σ n I F => ?_
  obtain ⟨ε, dt⟩ : ∃ ε, ∀ y : Hd × NT U, Det n (dateT (C.L ++ [b]) y) (date ε y) :=
    ⟨fun N => ((C.L ++ [b]).map fun x => by
      classical exact decide (n (hn .h .cm N) ∈ (vals x).map Tm.w)).findIdx id + 1, fun y => (Det.each _ _ fun _ _ => (ctx F).memW (hn .h .cm y.2.N) _).bind (.pure rfl)⟩
  have I' := I.grow k (C' := after P C (.block b) (.joined (lands P C A b))) (gv := A.gv)
    (new := (lands P C A b).flatMap fun x => (C.pays.lookup x.1).toList.flatMap fun p => madeT ε (epo P A b) (C.K σ.s) σ.h x.1 x.2 (p σ.s))
    rfl (Nat.le_succ _) rfl rfl rfl ?_ (fun _ => id) (fun y m => ?_) fun v m => ?_
  · exact ⟨_, σ.D, I', rfl, fun b u g => Det.each _ _ (fun y _ => dt y) _ _ _ _ _ _ _
      (by rw [made_date]; exact I'.enter k' F rfl _ _ _ _ _ _ _ g)⟩
  · simp only [List.map_flatMap]
    refine List.flatMap_congr fun x _ => List.flatMap_congr fun p m => ?_
    obtain ⟨e, c⟩ := I.link.ex (Option.mem_toList.1 m)
    simp only [madeT, date, c, Option.toList_some, List.flatMap_singleton, Side.made, List.map_cons, List.map_filterMap,
      Option.map_map, Function.comp_def, List.cons.injEq, true_and]
    exact zi_aux (fun o : Nat × Bool × (Ad ⊕ Nat) × Nat => o.2.1)
      (fun o => ((C.K σ.s).adr.lookup o.2.2.1).map fun _ => Hd.slot x.1 o.1) _
  · simp only [madeT, List.mem_flatMap, List.mem_cons, List.mem_filterMap, List.mem_filter, Option.map_eq_some_iff,
      Option.mem_toList] at m
    obtain ⟨x, mx, p, a, e, c, rfl | ⟨⟨⟨j, _, o⟩, i⟩, ⟨m, rfl⟩, w, -, rfl⟩⟩ := m
    exacts [⟨e, c, _, rfl⟩, ⟨e, i, o, ⟨c, p, a, List.mem_zipIdx_iff_getElem?.1 m⟩, rfl, by
      obtain ⟨-, r, mr, f, -⟩ := mem_lands mx; obtain ⟨_, _, _, _, -, -, g⟩ := k.ups r mr
      obtain ⟨_, i, -⟩ := I.val _ (g .chg trivial); cases i; rename_i b a; cases (f ▸ c).symm.trans a; exact b⟩]
  · simp only [after, book, Pub.book, List.flatten_append, List.flatten_singleton, vals, List.flatMap_append,
      List.mem_append] at m
    rcases m with m | m
    · exact (I.chain v m).imp_right fun ⟨i, p, y, κ, c, d⟩ => ⟨i, p, y, κ, c.imp_left (List.mem_append_left _), d⟩
    refine or_iff_not_imp_left.2 fun o => ?_
    obtain ⟨Z, z, m⟩ := List.mem_flatMap.1 m
    replace m : v ∈ vals [Z] := List.mem_append_left _ m
    obtain ⟨r, mr, e⟩ := I.held k F ((of_decide_eq_true hc).1 Z z).1 ((of_decide_eq_true hc).1 Z z).2.2.1
      (List.mem_append_right _ m) o
    obtain ⟨i, p, ℓ, wd, a, f, g⟩ := k.ups r mr
    rcases e with e | e
    · exact ⟨i, p, r.1, .chg, .inr rfl, by rw [e, f]; exact g .chg trivial⟩
    obtain ⟨κ, ok, rfl⟩ := mem_vals (f ▸ vals_srt e.2.1.symm e.2.2.2.1.symm m)
    exact ⟨i, p, r.1, κ, .inl (lands_of mr (decide_eq_true ⟨Z, z, e⟩) a.1), g κ ok⟩
theorem steps (hE : 0 < P.E) (k : PubOk C A W) {κ} : ∀ q, allows P C q → StepOk N P ω C A W t κ q
  | .seen i β, a => step_seen k i β a | .unseen d i, a => step_unseen k d i a | .build c x β, a => step_build hE k c x β a
  | .hear .., _ => fun ih => step_same k rfl (ih _) | .give a x, c => step_give k a x c | .block b, _ => step_block k b
theorem tabled_sub {D vs} : ∀ x ∈ (tabled D vs).map (·.map id some), x.1 ∈ vs := List.forall_mem_map.2 fun x m => by
  obtain ⟨y, a, b⟩ := List.mem_filterMap.1 m
  split at b <;> cases b; exact (List.of_mem_zip a).2
theorem sim_call (k : PubOk C A W) {K : Bool → Hon U → (Nat × Multiset Obj) × Tab → Play Tag} (c)
    (ih : ∀ r, SimAt N ω C (fun s h => K s h r) (Inv P C { A with B := r.1.2, pt := A.pt ++ r.2.map (·.map id some) } W)) :
    SimAt N ω C (fun s h => callT P C.L A.B c (K s h)) (Inv P C A W) := by
  cases c with
  | ask c =>
    obtain ⟨v, g⟩ := ask_det k c.1 c.2
    exact .ask (fun σ n i F => ⟨g σ n i F, let I := i.hear v; ⟨I.1, I.2, I.3, I.4, I.5, I.6, I.7, I.8, I.ex.1, List.forall_mem_append.2
      ⟨I.ex.2.1, fun x m _ => List.mem_singleton.1 (tabled_sub x m) ▸ .head _⟩, I.ex.2.2⟩⟩) (ih ((v, A.B), tabled [c] [v]))
  | dec => exact (ih _).weak fun σ n I _ => ⟨I.1, I.2, I.3, I.4, I.5, I.6, I.7, I.8, I.ex.1, List.forall_mem_append.2 ⟨I.ex.2.1, nofun⟩, I.ex.2.2⟩
  | step w D =>
    refine (asks k D [] fun vs => (ih _).weak fun σ n ⟨I, i⟩ _ => ⟨I.1, I.2, I.3, I.4, I.5, I.6, ?_, I.8, I.ex.1,
      List.forall_mem_append.2 ⟨I.ex.2.1, fun x m _ => i (List.mem_append_left _ (tabled_sub x m))⟩, I.ex.2.2⟩).weak
      fun σ n i _ => ⟨i, List.nil_subset _⟩
    dsimp only
    cases e : step P D vs C.L A.B w; exact I.7
    refine Multiset.forall_mem_cons.2 ⟨fun x m => (step_src e m).elim (fun g => .inr fun y m => i (List.mem_append_left _ (g m)))
      fun ⟨o, a, b, c⟩ => (I.7 o a x b).imp_left fun ⟨d, r, f, g⟩ => ⟨(c d).1, r, f, (c d).2 ▸ g⟩, I.7⟩
theorem J_mono {H H' : Hist G} {β} (l : H.Le H') : J H' β → J H β := fun ⟨j0, j1, j2, j3⟩ =>
  have z := l.pays.subset
  have s : ∀ a ∈ H.showings β, a ∈ H'.showings β := fun a m => mem_showings.2
    ((mem_showings.1 m).imp (l.asks ·) fun ⟨y, a, p, b, c⟩ => ⟨y, l.forms a, p, l.look b, c⟩)
  ⟨fun p m => j0 p (z m), fun p m => j1 p (z m), fun a m b m' => j2 a (s a m) b (s b m'),
    fun y m z m' a b p c => j3 y (l.forms m) z (l.forms m') a b p (l.look c)⟩
variable (P) in
/-- each form by index that was shown has its versions -/
def Gh (F fs : List Frm) (K : Bool → Book G) : Prop :=
  ∀ y ∈ F, ∃ z ∈ (K false).vers, (z.form P.E ∈ fs ∧ form P z ∈ (K true).vers.map (form P)) ∧ form P z = y
theorem Gh.mono {F fs fs'} {K K' : Bool → Book G} (g : Gh P F fs K) (a : fs ⊆ fs') (b : ∀ d, (K d).vers ⊆ (K' d).vers) : Gh P F fs' K' :=
  fun y m => let ⟨z, c, d, e⟩ := g y m; ⟨z, b _ c, ⟨a d.1, List.map_subset _ (b _) d.2⟩, e⟩
theorem Gh.add {F q} (g : Gh P F C.forms C.K) (al : C.allows P.E P.M (X P) q) : Gh P (F ++ shown P C q) (C.add P.E q).forms (C.pre · q) := by
  refine List.forall_mem_append.2 ⟨g.mono (K' := (C.pre · q)) (List.subset_append_left ..) fun d => by
    cases q <;> first | exact fun _ => id | exact List.subset_append_left .., fun y m => ?_⟩
  cases q <;> try cases m
  · rename_i i β
    replace m := List.mem_map.1 m; obtain ⟨z, m, rfl⟩ := m
    refine ⟨z, List.mem_append_right _ m, ⟨List.mem_append_right _ (List.mem_map_of_mem m), List.mem_map_of_mem (List.mem_append_right _ ?_)⟩, rfl⟩
    simp only [Pub.allows, Pub.P, Bool.and_eq_true, decide_eq_true_eq] at al
    rcases seen_cases al.1.2.2 with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> exact m
  rename_i c x β
  have vs : ∀ d, C.vers d (.build c x β) ⊆ (C.K d).vers := fun d z m => by
    obtain ⟨_, -, e⟩ := List.mem_filterMap.1 m
    obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e; exact List.mem_of_find?_eq_some e
  cases c; cases m
  all_goals
    obtain ⟨z, m', rfl⟩ := List.mem_map.1 m
    exact ⟨z, vs _ m', ⟨List.mem_append_right _ (List.mem_map_of_mem m'), List.map_subset _ (vs _) ((perm_of al nofun).subset m)⟩, rfl⟩
theorem Gh.next {F q} (g : Gh P F C.forms C.K) (al : C.allows P.E P.M (X P) q) (a) :
    Gh P (nextF P F C q a) (C.after P.E q a).forms (C.after P.E q a).K := by
  have := g.add al
  cases q <;> cases a <;> first | exact g | exact this | refine g.mono (fun _ => id) fun d => ?_
  · exact List.subset_append_left ..
  · simp only [Pub.after, Pub.book, Function.update_apply]; split
    exacts [by subst d; exact List.subset_append_left .., fun _ => id]
theorem Gh.allows {F q} (g : Gh P F C.forms C.K) (al : C.allows P.E P.M (X P) q) : allows P { C with forms := F } q := by
  have g := g.add al
  have j : ∀ {β}, J (C.add P.E q) β → P.d = 0 ∨ J (lagged P C q) β → J (PrimeChecked.add P { C with forms := F } q) β := fun a b =>
    b.elim (fun e => J_mono (H' := C.add P.E q) ⟨List.prefix_rfl, fun y m => by
      obtain ⟨z, -, c, rfl⟩ := g y m; rw [form_eq e]; exact c.1, fun _ => id⟩ a)
      (J_mono ⟨List.prefix_rfl, fun y m => let ⟨z, c, d, e⟩ := g y m
        List.mem_map.2 ⟨z, List.mem_filter.2 ⟨c, decide_eq_true d⟩, e⟩, fun _ => id⟩)
  have al' := al
  simp only [Pub.allows, X, Pub.P, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at al
  obtain ⟨⟨⟨a, b⟩, c, d⟩, e⟩ := al
  simp only [PrimeChecked.allows, PLag, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨a.1, a.2.2⟩, c, ?_⟩, ?_⟩ <;> cases q <;> simp only [Lag, decide_eq_true_eq] at b d e ⊢
  · exact d
  · exact perm_of (C := C) al'
  · exact ⟨e.1, or_iff_not_imp_left.2 fun n => j (e.2.resolve_left n) (b.imp_right (·.resolve_left n))⟩
  · exact e
  · exact j e.2 (b.imp_right And.left)
  · exact e
theorem sim_game (hE : 0 < P.E) : ∀ (a : Adv G) {F} {C : Pub G} {A W}, PubOk { C with forms := F } A W → Gh P F C.forms C.K →
    SimAt N ω { C with forms := F } (fun s h => gameT P s (t s) a F C h A) (Inv P { C with forms := F } A W)
  | .out b, _, _, _, _, k, _ => .ret b (k.adm.imp fun _ a => ⟨a, a.keeps⟩)
  | .call c a, F, C, A, W, k, gh => by
    have := sim_call (N := N) (ω := ω) (P := P) k c fun r => sim_game hE (a r.1)
      ⟨k.1, k.2, k.3, k.4, k.5, k.6, k.7, k.8, k.9, k.ex.1, k.ex.2, k.ex.3, k.ex.4, k.ex.5⟩ gh
    cases c <;> try exact this
    rename_i d c
    obtain ⟨v, g⟩ := ask_det (P := P) (ω := ω) k .ek [d]
    refine .ask (I' := fun σ => Inv P { C with forms := F } A W σ ∧ v ∈ σ.ans) (fun σ n i F => ⟨g σ n i F, i.hear v, .head _⟩) ?_
    unfold decT; split
    exacts [.det (fun σ n i F => (DetOf.needAll fun _ => i.1.honest k F).bind ((DetOf.needAll fun _ m => i.1.lock k F m i.2).bind (.pure rfl)))
      ((sim_game hE (a _) k gh).weak fun _ _ i _ => i.1), (sim_game hE (a _) k gh).weak fun _ _ i _ => i.1]
  | .query q a, F, C, A, W, k, g => by
    have e : ∀ x, after P { C with forms := F } q x = { C.after P.E q x with forms := nextF P F C q x } := fun x => by
      cases q <;> cases x <;> rfl
    simp only [gameT]
    split
    · have := steps (N := N) (ω := ω) (t := t) hE k (κ := fun s r => gameT P s (t s) (a r.1) (nextF P F C q r.1) (C.after P.E q r.1) r.2.1 r.2.2)
        q (g.allows ‹_›) fun x A' W' k' => by rw [e] at k' ⊢; exact sim_game hE (a x) k' (g.next ‹_› x)
      exact this
    · exact step_same (q := q) (κ := fun s r => gameT P s (t s) (a r.1) F (C.after P.E q r.1) r.2.1 r.2.2) k
        (by cases q <;> rfl) fun A' W' k' => by
          have := sim_game hE (a .refused) (F := F) (C := C.after P.E q .refused) (A := A') (W := W')
          cases q <;> exact this k' g
theorem one_weight (hE : 0 < P.E) (a : Adv G) : ∃ 𝓑 u, Bal N [] 𝓑 u ∧
    ∀ s b n, Fix ω [] [] n → UB N ω b (playT P s (t s) a) [] [] n (u s b []) := by
  obtain ⟨u, w, h⟩ := sim_game (N := N) (ω := ω) (t := t) hE a (F := []) (C := .init) (W := []) (A := ⟨[], [], [], 0, [], [], [], [], []⟩)
    ⟨adm_ex (β := fun _ => id) ⟨nofun, nofun, nofun, nofun⟩, nofun, nofun, nofun, nofun, nofun, .nil, nofun, nofun,
      nofun, nofun, nofun, nofun, nofun⟩ nofun
  exact ⟨_, u, w, fun s b n F => h b ⟨s, [], ⟨[], [], []⟩, [], []⟩ n
    ⟨⟨rfl, rfl, nofun, nofun, nofun, nofun, nofun, nofun⟩, nofun, rfl, nofun, nofun, nofun, nofun, nofun, nofun, nofun, fun _ => rfl⟩ F⟩
end PrivacyGame.PrimeChecked
