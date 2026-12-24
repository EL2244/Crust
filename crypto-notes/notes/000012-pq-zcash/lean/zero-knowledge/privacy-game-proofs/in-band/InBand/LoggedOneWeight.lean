import InBand.LoggedStepBundles
/-! Give, Block, and one weight for both sides -/
namespace PrivacyGame.Logged
open PrunedLedger Hide
open Recursive (stop need needAll got)
set_option synthInstance.maxSize 4000
variable {U E N : Nat} {P : Par} {ω : K Tag Nat → Nat} {n : T → T} {C : Pub (sig U)} {a : Aux}
  {W : List (Loc U × Nat)} {σ : Hid (Hon U) (Id U)} {t : Bool → Bool}
variable {κ : Bool → Ans (sig U) × Hon U × Aux → Play Tag}
local notation "G" => sig U
theorem planned_app {K K' : Book G} {p l} (e : K'.notes = K.notes ++ l) (g : ∀ x ∈ p.ins, (K.notes.lookup x).isSome) :
    Planned P K' p ↔ Planned P K p := by
  have : K'.owners p.ins = K.owners p.ins := List.filterMap_congr fun x m => by
    obtain ⟨y, c⟩ := Option.isSome_iff_exists.1 (g x m); rw [e, look_app c, c]
  simp only [Planned, Owns, Caps, capOf, this, rest_app e g]
theorem Inv.grow (k : PubOk P E C a W) (I : Inv P E C a W σ) {C' : Pub G} {gv new nb}
    (hp : C'.toHist = C.toHist) (ht : C.t ≤ C'.t) (ha : (C'.K σ.s).adr = (C.K σ.s).adr) (hq : (C'.K σ.s).pays = (C.K σ.s).pays)
    (hn : (C'.K σ.s).notes = (C.K σ.s).notes ++ nb)
    (hd : new.map (fun y : Hd × NT U => (y.1, y.2.a)) = nb.map fun y => (y.1, y.2.owner))
    (hg : a.gv ⊆ gv) (hs : ∀ y ∈ new, Shape C.pays σ.s σ.h gv σ.D σ.ans y)
    (hc : ∀ Y ∈ C'.L.flatten, ∀ v ∈ Y.words, v ∈ σ.ans ∨ ∃ y, (y, Y) ∈ a.ups ∧ y.u ∈ C'.landed)
    (hl : ∀ u ∈ C'.landed, u ∈ C.landed ∨ ∃ p f, C.pays.lookup u = some p ∧ madeT (C.K σ.s) σ.h u f (p σ.s) ⊆ new) :
    Inv P E C' { a with gv := gv } W { σ with h := { σ.h with notes := σ.h.notes ++ new } } := by
  have gr : Grow σ.h { σ.h with notes := σ.h.notes ++ new } := ⟨id, look_app⟩
  have ad : adrs (C'.K σ.s) = adrs (C.K σ.s) := by funext w; simp only [adrs, ha]
  have l := I.link
  refine ⟨hp ▸ ⟨l.keys, l.len, l.ent, fun u p b => ?_, hq ▸ l.pk, fun x m => (l.z x m).imp_left (·.trans_le ht)⟩,
    hp ▸ List.forall_mem_append.2 ⟨fun y m => (I.nts y m).mono gr id hg (fun _ => id) fun _ => id,
      fun y m => (hs y m).mono gr id (fun _ => id) (fun _ => id) fun _ => id⟩,
    by simp only [hn, List.map_append, I.dom, hd], ad ▸ I.adr, fun z m => (I.src z m).imp (by simp only [Coin, ad]; exact id)
      fun ⟨l, b, c⟩ => ⟨l, b, c.mono gr⟩, hp ▸ fun l m => (I.val l m).imp (.mono gr id fun _ => id)
      (.imp fun _ g => ⟨g.1.mono gr, g.2⟩), I.box, hc, I.more.tab, by rw [seenW, ha]; exact I.more.eks, hp ▸ fun u m =>
      (hl u m).elim ((I.more.mono gr (List.subset_append_left ..) id (fun _ => id) (fun _ _ _ => id) fun _ => id).lnd u) ?_⟩
  · rw [hq] at b
    exact (l.pend u p b).imp (fun g c => g ((planned_app hn (k.bk _ _ (look_mem b)).2.1).1 c)) fun g e c =>
      (g e c).mono look_app (rest_app hn (k.bk _ _ (look_mem b)).2.1) (ha ▸ id)
  rintro ⟨p, f, b, sb⟩
  obtain ⟨e, c, en, -⟩ := I.plan k ⟨b, rfl⟩
  refine ⟨e, p, c, b, fun q lq j o g => ?_⟩
  obtain ⟨w, d⟩ := Option.isSome_iff_exists.1 ((k.bk _ _ (look_mem (k.pays _ (look_mem b) σ.s).1)).2.2 _ (List.mem_of_getElem? g) rfl)
  have ix : (perm e.e.co).idxOf ((perm e.e.co).getD q 0) = q := by
    rw [getD_lt (by rwa [perm_len])]; exact ((perm_perm _).nodup_iff.2 List.nodup_range).idxOf_getElem ..
  refine ⟨_, List.mem_append_right _ (sb (List.mem_flatMap.2 ⟨e, Option.mem_toList.2 c, .tail _ (List.mem_filterMap.2 ⟨(_, _),
    List.mem_filter.2 ⟨mem_zi g, rfl⟩, congrArg (Option.map _) d⟩)⟩)), by rw [ix]; rfl, by rw [ix]; rfl, ?_⟩
  obtain ⟨y, y1, y2, y3⟩ := (f2_get en.outs).1 g
  have : (e.ent.out .h q).pk = y.pk := congrArg (fun z => Out.pk (Option.getD z _)) y1
  simp only [mkNT, ix, this]
  obtain ⟨z | z, v⟩ := o
  · exact ⟨_, .inr ⟨_, by rw [y2 z rfl], I.adr _ _ _ (adr_idx d)⟩⟩
  · obtain ⟨w', j, d', g⟩ := y3 z rfl; cases d.symm.trans d'; exact ⟨j, .inl g⟩
theorem PubOk.grow (k : PubOk P E C a W) {C' : Pub G} {gv} {nb : Bool → _} (hp : C'.toHist = C.toHist)
    (hn : ∀ d, (C'.K d).notes = (C.K d).notes ++ nb d ∧ (C'.K d).pays = (C.K d).pays ∧ (C'.K d).vers = (C.K d).vers ∧
      (C'.K d).adr = (C.K d).adr)
    (hs : ∀ u ∈ C'.landed, ∃ p, C.pays.lookup u = some p ∧ ∀ d, (p d).ins ⊆ (C'.K d).spent)
    (gn : (gv.map (·.2)).Nodup) (gb : ∀ d, ∀ y ∈ gv, ((C.K d).adr.lookup (.inl y.2.1)).isSome) :
    PubOk P E C' { a with gv := gv } W := by
  refine ⟨by rw [hist, hp]; exact k.adm, hp ▸ fun x m d => (hn d).2.1 ▸ k.pays x m d, fun d => (hn d).2.1 ▸ fun x m =>
    ⟨(k.bk d x m).1, fun y i => ?_, (hn d).2.2.2 ▸ (k.bk d x m).2.2⟩, fun d y m => (k.vers d y ((hn d).2.2.1 ▸ m)).imp fun p g =>
      ⟨(hn d).2.1 ▸ g.1, by rw [rest_app (hn d).1 (k.bk d _ (look_mem g.1)).2.1]; exact g.2⟩, hp ▸ hs,
    ⟨gn, fun d => by rw [seenW, (hn d).2.2.2]; exact ⟨gb d, (k.gn.2 d).2⟩⟩, hp ▸ k.ups,
    by rw [hist, hp]; exact k.ok, hp ▸ fun y m => (k.tr y m).imp_right fun g d => (hn d).2.2.1 ▸ g d⟩
  obtain ⟨z, g⟩ := Option.isSome_iff_exists.1 ((k.bk d x m).2.1 y i); rw [(hn d).1, look_app g]; rfl
theorem Inv.enter (k : PubOk P E C a W) {new h b} (I : Inv P E C a W σ) (F : σ.Fix ω tm n)
    (e : σ.h = { h with notes := h.notes ++ new }) : Det n (enter b h new) σ.h := by
  refine Det.bind (DetOf.needAll fun x m => ?_) (.pure e.symm)
  refine (Det.eqT _ _).bind (.pure ?_)
  have m := List.mem_product.1 (show (x.1, x.2) ∈ _ from m)
  have := I.key_inj k F (y := x.1) (e ▸ List.mem_append_right _ m.1) (y' := x.2) (e ▸ m.2)
  simp; tauto
theorem Int.cm_plan {h : Hon U} {s π i p y κ x t q k ψ v} (g : Int h ((Loc.key i p y κ).sym E s π) x)
    (q : Eqv n (.cm t q k ψ v) x) : ∃ e, h.plans.lookup y.u = some e ∧ e.t = t := by
  generalize hb : (Loc.key i p y κ).sym E s π = z at g
  cases g <;> try exact q.elim
  all_goals cases κ <;> cases hb; exact ⟨_, ‹_›, q.1.symm⟩
theorem perm_idx {c : List Nat} {k} (l : k < c.length) : (perm c).getD ((perm c).idxOf k) 0 = k := by
  simp [List.getD, List.getElem?_idxOf ((perm_perm c).symm.subset (List.mem_range.2 l))]
theorem sim_try (k : PubOk P E C a W) {v x} (hv : ∀ d, ((C.K d).adr.lookup (.inl v)).isSome) (Y l)
    (ih : ∀ r a' W', PubOk P E (C.after E (.give v x) r) a' W' → SimAt P N ω (C.after E (.give v x) r) a'
      (fun s h => κ s (r, h, a')) (Inv P E (C.after E (.give v x) r) a' W')) :
    SimAt P N ω C a (fun s h => tryT P s (t s) C h a v x Y l (κ s)) (Inv P E C a W) := by
  obtain ⟨ψ, g0⟩ := ask_det (P := P) (E := E) (ω := ω) (C := C) (a := a) (W := W) .pad ((x.q + 1) :: x.id)
  obtain ⟨v1, g1⟩ := ask_det (P := P) (E := E) (ω := ω) (C := C) (a := a) (W := W) .own [l.getD 0 0, v.1]
  obtain ⟨c, g2⟩ := ask_det (P := P) (E := E) (ω := ω) (C := C) (a := a) (W := W) .cm [v1, ψ, l.getD 2 0]
  simp only [tryT]
  refine Sim.bind (Sim.ask (fun σ n I F => ⟨g0 σ n I F, I.hear _⟩) (Sim.bind (Sim.ask (fun σ n I F => ⟨g1 σ n I F, I.hear _⟩)
    (Sim.bind (Sim.ask (I' := fun σ => Inv P E C a W σ ∧ c ∈ σ.ans) (fun σ n I F => ⟨g2 σ n I F, I.hear _, .head _⟩) ?_)))))
  split
  swap; exact (step_same k rfl (ih _)).weak fun _ _ I _ => I.1
  rename_i hc
  generalize C.L.findIdx _ + 1 = b
  have k' : PubOk P E (C.after E (.give v x) (.took (l.getD 2 0) b)) { a with gv := a.gv ++ [(C.t, v, c)] } W :=
    k.grow rfl (fun _ => ⟨rfl, rfl, rfl, rfl⟩) k.spent (by
      rw [List.map_append, List.nodup_append]
      exact ⟨k.gn.1, by simp, fun y m z m' e => hc.2.2 (by cases List.mem_singleton.1 m'; cases e; exact m)⟩)
      fun d => List.forall_mem_append.2 ⟨(k.gn.2 d).1, List.forall_mem_singleton.2 (hv d)⟩
  refine (ih (.took _ b) _ W k').move fun σ n ⟨I, m⟩ F => ?_
  have I' := I.grow k (C' := C.after E (.give v x) (.took (l.getD 2 0) b)) (gv := a.gv ++ [(C.t, v, c)])
    (new := ((C.K σ.s).adr.lookup (.inl v)).toList.map fun w => (.given C.t, ⟨w, ⟨(adrs (C.K σ.s) w).idxOf (.inl v) + 1,
      .w (l.getD 0 0), .w c⟩, ⟨.w v.1, l.getD 2 0, .w ψ, .w (l.getD 0 0)⟩, x.map .w, .w 0⟩))
    rfl (Nat.le_succ _) rfl rfl rfl (by simp [Function.comp_def]) (List.subset_append_left ..) (fun y i => by
      obtain ⟨w, e, rfl⟩ := List.mem_map.1 i
      exact ⟨v, c, by simp, rfl, m, I.adr _ _ _ (adr_idx (by simpa using e))⟩) I.chain fun _ => .inl
  exact ⟨_, σ.D, I', rfl, fun b u g => I'.enter k' F rfl _ _ _ _ _ _ _ g⟩
theorem PubOk.pt (k : PubOk P E C a W) {r x} (m : r ∈ a.ups) (g : x ∈ r.2.pts.zipIdx) :
    ∃ i p, C.toHist.At i r.1.u p ∧ x.2 < sz P p - 1 ∧ (.key i p r.1 (.pt x.2), x.1) ∈ W := by
  obtain ⟨i, p, wd, b, c, d⟩ := k.ups r m
  have := List.mem_zipIdx_iff_getElem?.1 g
  simp only [c, bunOf, bun, List.getElem?_map, Option.map_eq_some_iff, List.getElem?_eq_some_iff, List.getElem_range,
    List.length_range] at this
  obtain ⟨_, ⟨l, rfl⟩, e⟩ := this
  exact ⟨i, p, b, l, e ▸ d _ (by simpa [keysOf] using l)⟩
theorem Inv.uniq (I : Inv P E C a W σ) (k : PubOk P E C a W) (F : σ.Fix ω tm n) : Uniq a := fun r m r' m' x g x' g' e =>
  let ⟨_, _, _, _, c⟩ := k.pt m g; let ⟨_, _, _, _, c'⟩ := k.pt m' g'
  by rw [e] at c; exact Sym.pt.inj (I.one k F c c')
theorem Inv.kin (I : Inv P E C a W σ) (k : PubOk P E C a W) (F : σ.Fix ω tm n) {b} (hb : ∀ Y ∈ b, Proved a.B Y) :
    Kin a (C.L ++ [b]) := fun r m Y mY e => by
  obtain ⟨i, p, wd, f, c, d⟩ := k.ups r m
  have l : 0 < (sz P p + 1) / 2 := by have := (k.fit f.1 false).2.2; omega
  have w := d (.B 0) (by simpa [keysOf] using l)
  have mv : wd (.B 0) ∈ Y.words := List.mem_append_left _ (List.mem_append_left _ (e ▸ c ▸ List.mem_map_of_mem (List.mem_range.2 l)))
  obtain ⟨-, x, j, g⟩ := I.val _ w
  have na := ((I.ctx F).entry (by cases j; trivial) ((I.ctx F).hit g)).1
  obtain ⟨y, u⟩ : ∃ y, (y, Y) ∈ a.ups := by
    rw [List.flatten_append, List.flatten_singleton] at mY
    exact (List.mem_append.1 mY).elim (fun o => ((I.chain Y o _ mv).resolve_left na).imp fun _ => And.left)
      fun o => I.shown (hb Y o) mv na
  obtain ⟨-, _, _, κ, -, w'⟩ := k.key u mv
  have eu : y.u = r.1.u := by have := I.one k F w w'; cases κ <;> simp_all [Loc.sym]
  obtain ⟨i', p', wd', f', c', d'⟩ := k.ups _ u
  cases (eu ▸ f'.1).symm.trans f.1
  have ew : ∀ {l l' v v'}, (l, v) ∈ W → (l', v') ∈ W → l.sym E σ.s σ.π = l'.sym E σ.s σ.π → v = v' := fun b b' e =>
    let ⟨_, _, j, g⟩ := I.val _ b; let ⟨_, _, j', g'⟩ := I.val _ b'; (I.ctx F).val g (j'.fn (e ▸ j) ▸ g')
  rw [c, show Y = _ from c']
  exact ⟨List.map_congr_left fun q m => ew (d' _ (by simpa [keysOf] using m)) (d _ (by simpa [keysOf] using m)) (congrArg (Sym.out · q) eu),
    List.map_congr_left fun q m => ew (d' _ (by simpa [keysOf] using m)) (d _ (by simpa [keysOf] using m)) (congrArg (Sym.pt · q) eu)⟩
theorem Inv.shut (I : Inv P E C a W σ) (k : PubOk P E C a W) (F : σ.Fix ω tm n) {u p e q v w ψ m}
    (b : C.pays.lookup u = some p) (c : σ.h.plans.lookup u = some e) (l : q < sz P p - 1)
    (o : opnItem (p σ.s) ((perm e.e.co).getD q 0) = none) (d : (C.K σ.s).adr.lookup (.inl v) = some w)
    (mL : ∃ Y ∈ C.L.flatten, m ∈ Y.words) (g : n (tm (U := U) (.cm e.t (q + 1) (.w v.1) ψ (e.e.outAt q).v)) = .w m) :
    ∃ z ∈ σ.h.notes, z.2.a = w ∧ n z.2.N.pk = .w v.1 ∧ n z.2.x.c = .w m := by
  have X := I.ctx F
  have cl : Hide.Sec n (coin .h (zT e.t) 3 (q + 1)) := X.co fun _ m => by
    obtain ⟨_, _, _, _, _, g, w⟩ := I.rcD c m; cases g
    obtain ⟨e', p', b', c', g, -⟩ := (I.val _ w).1
    cases c.symm.trans b'; cases b.symm.trans c'; rw [o] at g; cases g
  obtain ⟨i, p', y, κ, z, ld, mW, j, qe⟩ := I.onchain k F (x := .cm ..) cl g mL
  obtain ⟨e', c', et⟩ := j.cm_plan qe
  obtain ⟨rfl, rfl⟩ := I.link.idx c' c et
  obtain ⟨-, z', j', mD⟩ := I.val _ mW
  have hz : n (tm (Logged.rid e' 0 0 (.out q))) = .w m := by
    rw [← X.hit mD, j'.fn j, j.fn (I.inj k F (.out c) j (by cases z <;> exact qe) ▸ Int.out c)]
  have pk := (X.cm_pk cl cl (g.trans hz.symm)).symm.trans (X.w _)
  have ad := I.adr _ _ _ (adr_idx d)
  obtain ⟨_, c2, en, -, -, ln, -⟩ := I.plan k ⟨b, rfl⟩; cases c.symm.trans c2
  obtain ⟨_, _, c2, b2, f⟩ := I.more.lnd _ ld; cases c.symm.trans c2; cases b.symm.trans b2
  cases s : (p σ.s).outs[(perm e'.e.co).getD q 0]? with
  | none =>
    rw [Ent.outAt, List.getElem?_eq_none (by rw [← en.outs.length_eq]; simpa using s)] at pk
    exact absurd (List.mem_map.2 ⟨_, List.mem_map_of_mem ad, (Tm.w.inj ((X.w 0).symm.trans pk)).symm⟩) (List.nodup_cons.1 X.F.nodup).1
  | some x =>
    obtain ⟨j, _ | _, x⟩ := x
    · obtain ⟨_, -, r⟩ := (out_name (u := 0) (List.mem_of_getElem? s)).2.2 rfl
      rw [opnItem, s, Option.bind_some, opnT, r] at o; cases o
    obtain ⟨z, mz, z1, z2, _, z3⟩ := f q (ln ▸ l) j x s
    refine ⟨z, mz, ?_, z2 ▸ pk, z1 ▸ hz⟩
    rw [← z2] at pk
    rcases z3 with z3 | ⟨_, z3, z4⟩ <;> rw [z3] at pk
    · exact (X.eqv (x := .pk ..) (y := .pk ..) trivial trivial (pk.trans (X.hit ad).symm)).1
    · cases (X.w _).symm.trans pk; exact (Id.pk.inj (X.uniq z4 ad)).1
theorem step_give (k : PubOk P E C a W) (v x) (hv : ∀ d, ((C.K d).adr.lookup (.inl v)).isSome) :
    StepOk E N P ω C a W t κ (.give v x) := fun ih => by
  simp only [stepT]
  cases hy : cellAt C.L x; exact step_same k rfl (ih _)
  rename_i y; simp only [Option.elim]
  cases (a.tab.lookup y.2).join; swap; exact sim_try k hv _ _ ih
  cases hr : a.ups.find? (y.2 ∈ ·.2.pts); exact step_same k rfl (ih _)
  rename_i r
  obtain ⟨i, p, b, l, -⟩ := k.pt (x := (y.2, r.2.pts.idxOf y.2)) (List.mem_of_find?_eq_some hr)
    (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_idxOf (of_decide_eq_true (List.find?_some hr :))))
  refine Sim.detB (a := ()) (fun σ n I F => by rw [need, if_pos (decide_eq_true (I.uniq k F))]; exact .pure rfl) (Sim.bind
    ((sim_open k b.1 fun os W' _ k' => ?_).weak fun _ _ I _ => ⟨I, trivial⟩))
  cases ho : os.find? (·.2.2.q = r.2.pts.idxOf y.2); swap; exact (sim_try k' hv _ _ ih).weak fun _ _ I _ => I.1
  obtain ⟨ψ, g0⟩ := ask_det (P := P) (E := E) (ω := ω) (C := C) (a := a) (W := W') .pad ((x.q + 1) :: x.id)
  obtain ⟨u, bl, hu⟩ := step_same k' (q := .give v x) (r := .fail) rfl (ih _)
  refine ⟨u, bl, fun z σ n ⟨I, e, c, d⟩ F => ?_⟩
  obtain ⟨w, f⟩ := Option.isSome_iff_exists.1 (hv σ.s)
  simp only [shutT, c, f]
  refine ⟨bl.nn _ _ _, fun ψ F _ => DetOf.needAll (fun m mm => ?_) _ _ _ _ _ _ _ (hu z (σ.hear ψ) n (I.hear ψ) F)⟩
  classical
  refine (Det.eqT _ _).bind (Det.bind (Det.each (fun z : Hd × NT U => z.2.a = w && n z.2.N.pk = n (.w v.1) && n z.2.x.c = n (.w m)) _
    fun _ _ => Det.bind (Det.eqT _ _) (Det.bind (Det.eqT _ _) (.pure rfl))) (.pure ?_))
  obtain ⟨Y, y1, y2⟩ := Option.bind_eq_some_iff.1 hy
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 y2
  have := (I.hear ψ).shut k' F (ψ := .w ψ) b.1 c l (by_contra fun o => ?_) f ⟨Y, List.mem_of_find?_eq_some y1,
    List.mem_append_left _ (List.mem_append_right _ (.tail _ (List.mem_of_getElem? (Option.mem_toList.1 mm))))⟩
  · simpa [F.w, Hid.hear, or_iff_not_imp_left, and_assoc, -Prod.exists] using this
  · obtain ⟨o, g⟩ := Option.ne_none_iff_exists'.1 o
    obtain ⟨z, mz, g⟩ := List.mem_map.1 (d ▸ List.mem_map_of_mem (show (_, o) ∈ opens (sz P p) (p σ.s) e.e.co from
      List.mem_filterMap.2 ⟨_, List.mem_range.2 l, congrArg (Option.map _) g⟩))
    exact List.find?_eq_none.1 ho z mz (decide_eq_true g)
theorem sim_dec (k : PubOk P E C a W) (d c) {K : Bool → Hon U → Nat → Play Tag}
    (ih : ∀ g W', PubOk P E C a W' → SimAt P N ω C a (fun s h => K s h g) (Inv P E C a W')) :
    SimAt P N ω C a (fun s h => decT P s (t s) C h a d c (K s h)) (Inv P E C a W) := by
  unfold decT
  cases (a.tab.lookup c).join; swap
  · obtain ⟨v, g⟩ := ask_det (P := P) (E := E) (ω := ω) (C := C) (a := a) (W := W) .rk [d]
    exact .ask (fun σ n i F => ⟨g σ n i F, i.hear v⟩) (ih _ W k)
  cases hr : a.ups.find? (c ∈ ·.2.pts); exact ih _ W k
  rename_i r; simp only [Option.elim]
  obtain ⟨i, p, b, l, -⟩ := k.pt (x := (c, r.2.pts.idxOf c)) (List.mem_of_find?_eq_some hr)
    (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_idxOf (of_decide_eq_true (List.find?_some hr :))))
  refine Sim.detB (a := ()) (fun σ n I F => by rw [need, if_pos (decide_eq_true (I.uniq k F))]; exact .pure rfl) (Sim.bind
    ((sim_open k b.1 fun os W' _ k' => ?_).weak fun _ _ I _ => ⟨I, trivial⟩))
  obtain ⟨v, g⟩ := ask_det (P := P) (E := E) (ω := ω) (C := C) (a := a) (W := W') .rk [d]
  refine Sim.bind (.ask (I' := fun σ => InvJ P E C a W' (Lists P r.1.u p os) σ ∧ v ∈ σ.ans)
    (fun σ n i F => ⟨g σ n i.1 F, ⟨i.1.hear v, i.2⟩, .head _⟩) ?_)
  cases ho : os.find? (·.2.2.q = r.2.pts.idxOf c); swap; exact (ih _ W' k').weak fun _ _ I _ => I.1.1
  refine Sim.detB (a := ()) (fun σ n ⟨⟨I, e, c', d⟩, hv⟩ F => ?_) ((ih _ W' k').weak fun _ _ I _ => I.1.1)
  simp only [lockT, c', b.1]
  refine Det.bind (.pure rfl) (Det.bind (.pure rfl) ?_)
  rcases s : (p σ.s).outs[(perm e.e.co).getD (r.2.pts.idxOf c) 0]? with _ | ⟨j, _ | _, x⟩; exact .pure rfl
  · obtain ⟨_, -, f⟩ := (out_name (u := 0) (List.mem_of_getElem? s)).2.2 rfl
    obtain ⟨z, mz, g⟩ := List.mem_map.1 (d ▸ List.mem_map_of_mem (show (_, _) ∈ opens (sz P p) (p σ.s) e.e.co from
      List.mem_filterMap.2 ⟨_, List.mem_range.2 l, by rw [opnItem, s, Option.bind_some, opnT, f]; rfl⟩))
    exact absurd (decide_eq_true g) (List.find?_eq_none.1 ho z mz)
  obtain ⟨w, f⟩ := Option.isSome_iff_exists.1 ((k.bk _ _ (look_mem (k.pays _ (look_mem b.1) σ.s).1)).2.2 _ (List.mem_of_getElem? s) rfl)
  simp only [Option.elim, f]
  classical
  exact Det.bind (.pure rfl) (DetOf.needAll fun i _ => Det.bind (Det.eqT _ _) (.pure (by
    rw [decide_eq_false fun e => ((I.ctx F).entry (x := .ek ..) trivial (e.trans ((I.ctx F).w _))).1 hv]; rfl)))
theorem mem_lands {b x} (m : x ∈ lands C a b) : x.1 ∉ C.landed ∧ x.1 ∈ C.pays.map (·.1) ∧
    ∃ r ∈ a.ups, r.1.u = x.1 ∧ r.1.f = x.2 ∧ r.2 ∈ b := by
  simp only [lands, List.mem_filterMap, Option.map_eq_some_iff, List.mem_insertionSort, List.mem_filter,
    decide_eq_true_eq] at m
  obtain ⟨u, ⟨d, c⟩, r, e, rfl⟩ := m
  have := List.find?_some e; simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨c, d, r, List.mem_of_find?_eq_some e, this.1, rfl, this.2⟩
theorem Inv.new (I : Inv P E C a W σ) (k : PubOk P E C a W) {l x} (m : x ∈ newT σ.s C σ.h l) :
    Shape C.pays σ.s σ.h a.gv σ.D σ.ans x ∧ (∃ u ∈ l.map (·.1), x.1 = .rest u ∨ ∃ j, x.1 = .slot u j) ∧
    ∃ t q y ψ v l, x.2.x.c = tm (U := U) (.cm t q y ψ v) ∧ x.2.cell = tm (U := U) (.pt t q l) := by
  simp only [newT, madeT, List.mem_flatMap, Option.mem_toList, List.mem_cons, List.mem_filterMap, List.mem_filter,
    Option.map_eq_some_iff] at m
  obtain ⟨z, m, p, b, e, c, rfl | ⟨⟨⟨j, _, o⟩, i⟩, ⟨d, rfl⟩, w, -, rfl⟩⟩ := m
  · exact ⟨⟨e, z.2, c, rfl⟩, ⟨_, List.mem_map_of_mem m, .inl rfl⟩, _, _, _, _, _, _, rfl, rfl⟩
  · have d := List.mem_zipIdx_iff_getElem?.1 d
    obtain ⟨e', c', -, -, -, f, -⟩ := I.plan k ⟨b, rfl⟩
    cases c.symm.trans c'
    refine ⟨⟨e, p, _, o, c, b, ?_, rfl⟩, ⟨_, List.mem_map_of_mem m, .inr ⟨_, rfl⟩⟩, _, _, _, _, _, _, rfl, rfl⟩
    rw [perm_idx (by have := lt_of d; have := (k.fit b σ.s).2.2; simp only at *; omega)]; exact d
theorem step_block (k : PubOk P E C a W) (b) : StepOk E N P ω C a W t κ (.block b) := fun ih => by
  simp only [stepT]
  split
  swap; exact step_same k rfl (ih _)
  rename_i hc
  have k' : PubOk P E (C.after E (.block b) (.joined (lands C a b))) a W :=
    k.grow (gv := a.gv) rfl (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (List.forall_mem_append.2 ⟨fun u m => (k.spent u m).imp fun _ g =>
      ⟨g.1, fun d => List.subset_append_of_subset_left _ (g.2 d)⟩, List.forall_mem_map.2 fun x m =>
      (look_some (mem_lands m).2.1).imp fun p g => ⟨g, fun d z i =>
        List.mem_append_right _ (List.mem_flatMap.2 ⟨x, m, by simpa [g] using i⟩)⟩⟩) k.gn.1 fun d => (k.gn.2 d).1
  refine Sim.detB (a := ()) (fun σ n I F => DetOf.needAll fun x m => ((I.ctx F).memW _ _).bind (.pure ?_)) ?_
  · simp only [hidden, List.mem_filterMap, List.mem_filter, Option.map_eq_some_iff, decide_eq_true_eq] at m
    obtain ⟨y, ⟨my, nw⟩, e, c, rfl⟩ := m
    obtain ⟨p, d⟩ := look_some (I.link.keys ▸ List.mem_map_of_mem (look_mem c) : y.u ∈ C.pays.map (·.1))
    obtain ⟨p', d', f⟩ := k.vers _ y my
    cases d'.symm.trans (k.pays _ (look_mem d) σ.s).1
    have i := I.rid k ⟨d, rfl⟩ c f .chg
    rw [Bool.not_eq_true', decide_eq_false_iff_not, List.mem_map]
    rintro ⟨v, h2, h4⟩
    obtain ⟨Y, h5, rfl⟩ := List.mem_map.1 h2
    obtain ⟨h2, h3⟩ := List.mem_filter.1 h5
    have mv : Y.chg ∈ Y.words := by simp [Bun.words]
    obtain ⟨na, z, mz, q⟩ := (I.ctx F).entry (x := rid e 0 y.f .chg) ((I.ctx F).co fun v m => by simpa using I.rcD c m) h4.symm
    obtain ⟨y', u'⟩ := I.shown ((of_decide_eq_true hc).1 Y h2) mv na
    obtain ⟨r', i', p', κ', -, w'⟩ := k.key u' mv
    obtain ⟨-, x', t', d'⟩ := I.val _ w'
    have := I.inj k F i t' ((I.ctx F).uniq mz d' ▸ q)
    exact nw (List.mem_map.2 ⟨_, u', by cases κ' <;> simp_all [Loc.sym]⟩)
  refine Sim.detB (a := ()) (fun σ n I F => DetOf.needAll fun x m => ((I.ctx F).memW _ _).bind (.pure ?_))
    (Sim.detB (a := ()) (fun σ n I F => by
      rw [need, if_pos (decide_eq_true ⟨I.uniq k F, I.kin k F (of_decide_eq_true hc).1⟩)]; exact .pure rfl)
    (Sim.detB (a := ()) (fun σ n I F => DetOf.needAll fun x m => ((I.ctx F).memW _ _).bind (.pure ?_))
    ((ih (.joined (lands C a b)) a W k').move fun σ n I F => ?_)))
  · obtain ⟨s, ⟨u, mu, hu⟩, -⟩ := I.new k m
    obtain ⟨u', e, q, _, _, _, c, d, f, g⟩ := (I.made F s).resolve_left (by rintro ⟨g, e⟩; simp [e] at hu)
    obtain rfl : u' = u := by rcases g with ⟨g, -⟩ | ⟨_, _, _, -, -, -, g⟩ <;> simpa [g] using hu
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, d, List.mem_map, List.mem_flatMap, leaves]
    rintro ⟨v, ⟨b', h1, Y, h2, h3⟩, h4⟩
    obtain ⟨i, p, y, κ, z', l, -, i', q⟩ := I.onchain k F f h4.symm ⟨Y, List.mem_flatten.2 ⟨b', h1, h2⟩,
      List.mem_append_left _ (List.mem_append_right _ h3)⟩
    obtain ⟨e', c', j⟩ := i'.cm_plan q
    obtain ⟨z, mz, rfl⟩ := List.mem_map.1 mu
    exact (mem_lands mz).1 ((I.link.idx c' c j).1 ▸ l)
  · obtain ⟨s, ⟨u, -, hu⟩, _, _, _, _, _, l, e1, e2⟩ := I.new k m
    obtain ⟨u', e, q, _, _, _, c, d, f, g⟩ := (I.made F s).resolve_left (by rintro ⟨g, e⟩; simp [e] at hu)
    rw [e1] at d; simp only [tm, Tm.h.injEq, List.cons.injEq] at d
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, e2, List.mem_map, List.mem_filter]
    rintro ⟨_, ⟨z, ⟨h1, h2⟩, rfl⟩, h3⟩
    exact ((I.ctx F).entry (x := .pt _ _ l) (by rw [Cl, d.2.1.2.1]; exact f) h3.symm).1 (I.more.tab z h1 h2)
  have I' := I.grow k (C' := C.after E (.block b) (.joined (lands C a b))) (gv := a.gv) (new := newT σ.s C σ.h (lands C a b))
    rfl (Nat.le_succ _) rfl rfl rfl ?_ (fun _ => id) (fun y m => (I.new k m).1) (fun Y m v mv => ?_) fun u m =>
      (List.mem_append.1 m).imp_right fun m => let ⟨z, m, e⟩ := List.mem_map.1 m; let ⟨p, b⟩ := look_some (mem_lands m).2.1
        ⟨p, z.2, e ▸ b, fun _ i => List.mem_flatMap.2 ⟨z, m, List.mem_flatMap.2 ⟨p, Option.mem_toList.2 b, e ▸ i⟩⟩⟩
  · exact ⟨_, σ.D, I', rfl, fun b u g => I'.enter k' F rfl _ _ _ _ _ _ _ g⟩
  · simp only [newT, List.map_flatMap]
    refine List.flatMap_congr fun x _ => List.flatMap_congr fun p m => ?_
    obtain ⟨e, c, -⟩ := I.plan k ⟨Option.mem_toList.1 m, rfl⟩
    simp only [madeT, c, Option.toList_some, List.flatMap_singleton, Side.made, List.map_cons, List.map_filterMap,
      Option.map_map, Function.comp_def, List.cons.injEq, mkNT, true_and]
    exact zi_aux (fun o : Nat × Bool × (Ad ⊕ Nat) × Nat => o.2.1)
      (fun o => ((C.K σ.s).adr.lookup o.2.2.1).map fun w => (Hd.slot x.1 o.1, w)) _
  · simp only [Pub.after, Pub.book, List.flatten_append, List.flatten_singleton, List.mem_append] at m
    rcases m with m | m
    · exact (I.chain Y m v mv).imp_right fun ⟨y, c, d⟩ => ⟨y, c, List.mem_append_left _ d⟩
    refine or_iff_not_imp_left.2 fun o => (I.shown ((of_decide_eq_true hc).1 Y m) mv o).imp fun y u => ⟨u, ?_⟩
    by_cases c : y.u ∈ C.landed; exact List.mem_append_left _ c
    obtain ⟨-, i, p, -, f, -⟩ := k.key u mv
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (show (a.ups.find? fun x => x.1.u = y.u && x.2 ∈ b).isSome from
      List.find?_isSome.2 ⟨_, u, by simp [m]⟩)
    exact List.mem_append_right _ (List.mem_map.2 ⟨(y.u, r.1.f), List.mem_filterMap.2 ⟨y.u, by
      simpa [c] using ⟨p, look_mem f.1⟩, by rw [hr]; rfl⟩, rfl⟩)
theorem step_hear (k : PubOk P E C a W) (s y) : StepOk E N P ω C a W t κ (.hear s y) := fun ih => step_same k rfl (ih _)
theorem asks : ∀ (D : List Call) (l : List Nat) {K : Bool → Hon U → List Nat → Play Tag},
    (∀ vs, SimAt P N ω C a (fun s h => K s h vs) fun σ => Inv P E C a W σ ∧ vs ++ l ⊆ σ.ans) →
    SimAt P N ω C a (fun s h => each (fun c : Call => (Play.ask c.1 c.2 : M Nat)) D (K s h))
      fun σ => Inv P E C a W σ ∧ l ⊆ σ.ans
  | [], _, _, h => h []
  | c :: D, l, K, h => by
    obtain ⟨v, g⟩ := ask_det (P := P) (E := E) (ω := ω) (C := C) (a := a) (W := W) c.1 c.2
    exact Sim.ask (fun σ n i F => ⟨g σ n i.1 F, i.1.hear v, List.cons_subset_cons v i.2⟩)
      (asks D (v :: l) (K := fun s h vs => K s h (v :: vs)) fun vs => (h (v :: vs)).weak
        fun σ n i _ => ⟨i.1, fun _ m => i.2 (List.perm_middle.symm.subset m)⟩)
variable (P E) in
/-- X' refuses all that the clauses of X refuse -/
def Covers (X' : Pub G → Query G → Bool) : Prop := ∀ (C : Pub G) q, C.allows E P.M X' q → C.allows E P.M (X P E) q
variable {X' : Pub (sig U) → Query (sig U) → Bool}
theorem More.ask {ps ld sw s} {h : Hon U} {D l tab ks c vs} (m : More ps ld sw s h D l tab ks) (g : vs ⊆ l) :
    More ps ld sw s h D l (tab ++ tabT c vs) ks := ⟨List.forall_mem_append.2 ⟨m.1, List.forall_mem_map.2 fun _ b _ =>
      g (List.of_mem_zip (List.mem_filter.1 b).1).2⟩, m.2, m.3⟩
theorem sim_game (hP : P.Ok) (hX : Covers E P X') : ∀ (A : Adv G) {C a W}, PubOk P E C a W →
    SimAt P N ω C a (fun s h => gameT P E s (t s) X' A C h a) (Inv P E C a W)
  | .out b, _, _, _, k => .ret b (k.adm.imp fun _ a => ⟨a, a.keeps⟩)
  | .call (.ask c) A, _, a, _, k =>
    let ⟨v, g⟩ := ask_det c.1 c.2
    .ask (fun σ n i F => ⟨g σ n i F, let j := i.hear v; ⟨j.1, j.2, j.3, j.4, j.5, j.6, j.7, j.8, j.9.ask (by simp [Hid.hear])⟩⟩)
      (sim_game hP hX (A (v, a.B)) (a := { a with tab := a.tab ++ tabT [c] [v] }) ⟨k.1, k.2, k.3, k.4, k.5, k.6, k.7, k.8, k.9⟩)
  | .call (.dec d c) A, _, _, _, k => sim_dec k d c fun _ _ k' => sim_game hP hX (A _) k'
  | .call (.free Y g D) A, _, a, _, k => by
    refine (asks (a := a) D [] fun vs => (sim_game hP hX (A _) (a := { a with
      B := if Y.group g ⊆ vs then (Y, g) ::ₘ a.B else a.B, tab := a.tab ++ tabT D vs })
      ⟨k.1, k.2, k.3, k.4, k.5, k.6, k.7, k.8, k.9⟩).weak fun σ n i _ => ?_).weak fun σ n i _ => ⟨i, List.nil_subset _⟩
    refine ⟨i.1.1, i.1.2, i.1.3, i.1.4, i.1.5, i.1.6, fun x m => ?_, i.1.8, i.1.9.ask (by simpa using i.2)⟩
    dsimp only at m; split at m
    · rcases Multiset.mem_cons.1 m with rfl | m
      · exact .inr (List.Subset.trans ‹_› (by simpa using i.2))
      · exact i.1.box x m
    · exact i.1.box x m
  | .query q A, C, a, W, k => by
    simp only [gameT]
    split
    · refine (show StepOk E N P ω C a W t _ q from ?_) fun r a' W' k' => sim_game hP hX (A r) k'
      cases q with
      | seen i β => exact step_seen hP k i β (hX _ _ ‹_›)
      | unseen d i => exact step_unseen hP k d i (hX _ _ ‹_›)
      | hear => exact step_hear k _ _
      | build c x β => exact step_build k c x β (hX _ _ ‹_›)
      | give v x => exact step_give k v x (of_decide_eq_true (Bool.and_eq_true_iff.1 ‹_›).2)
      | block b => exact step_block k b
    · exact step_same (κ := fun s r => gameT P E s (t s) X' (A r.1) (C.after E q r.1) r.2.1 r.2.2) (r := .refused) k
        (by cases q <;> rfl) fun a' W' k' => sim_game hP hX (A .refused) k'
theorem one_weight (hP : P.Ok) (hX : Covers E P X') (A : Adv G) : ∃ 𝓑 u, Bal N [] 𝓑 u ∧
    ∀ s b n, Fix ω [] [] n → UB N ω b (playT P E s (t s) X' A) [] [] n (u s b []) := by
  obtain ⟨u, w, h⟩ := sim_game (N := N) (P := P) (ω := ω) (t := t) hP hX A (C := .init) (a := ⟨[], [], 0, [], [], []⟩) (W := [])
    ⟨⟨fun _ => .refl _, nofun, nofun⟩, nofun, nofun, nofun, nofun, ⟨.nil, fun _ => ⟨nofun, rfl⟩⟩, nofun, nofun, nofun⟩
  exact ⟨_, u, w, fun s b n F => h b ⟨s, [], ⟨[], [], [], _⟩, [], []⟩ n
    ⟨⟨rfl, rfl, fun _ _ _ e => (nomatch e.1), nofun, fun _ _ => rfl, nofun⟩, nofun, rfl, nofun, nofun, nofun, nofun, nofun,
      nofun, fun _ _ _ => iff_of_false nofun nofun, nofun⟩ F⟩
end PrivacyGame.Logged
