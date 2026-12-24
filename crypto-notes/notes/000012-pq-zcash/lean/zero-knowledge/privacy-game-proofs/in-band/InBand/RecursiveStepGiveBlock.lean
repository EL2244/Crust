import InBand.RecursiveStepInstructions
/-! Give and Block -/
namespace PrivacyGame.Recursive
open PrunedLedger Hide
set_option synthInstance.maxSize 4000
variable {U N : Nat} {P : Params} {S : PrunedLedger.Scheme Nat} {R : Pubr} {rs : List Nat} {ω : K Tag Nat → Nat} {n : T → T}
  {C : Pub (sig U)} {A : Aux} {W : List (Loc U × Nat)} {σ : Hid (Hon U) (Id U)}
local notation "G" => sig U
local notation "ET" => envT S rs
local notation "tt" => tm P (envT S rs)
variable {t : Bool → Bool} {κ : Bool → Ans (sig U) × Hon U × Aux → Play Tag} {rq : Nat → Option (List (Nat × Nat))}
theorem PubOk.old (k : PubOk P C A W) {u p d x} (m : C.pays.lookup u = some p) (i : x ∈ (p d).ins) : x.Old C :=
  let ⟨_, g⟩ := Option.isSome_iff_exists.1 (k.bk d u _ ((k.pays u p m).2 d).2 x i); k.dom d _ (look_mem g)
theorem Inv.grow (k : PubOk P C A W) (I : Inv P R ET C A W σ) {C' : Pub G} {gv new nb}
    (hp : C'.pays = C.pays) (ht : C.t ≤ C'.t) (ha : (C'.K σ.s).adr = (C.K σ.s).adr) (hb : (C'.K σ.s).pays = (C.K σ.s).pays)
    (hn : (C'.K σ.s).notes = (C.K σ.s).notes ++ nb)
    (hd : new.map (fun y : Hd × NT U => (y.1, y.2.a)) = nb.map fun y => (y.1, y.2.owner))
    (hg : A.gv ⊆ gv) (hs : ∀ y ∈ new, Kind P ET C.pays σ.s σ.h gv σ.D y)
    (hc : ∀ Y ∈ C'.L.flatten, ∀ v ∈ Y.shows ++ [Y.cms], v ∈ 0 :: σ.ans ∨ ∃ i p y κ, y.u ∈ C'.landed ∧ (loc i p y κ, v) ∈ W)
    (hl : ∀ u ∈ C'.landed, u ∈ C.landed ∨ ∃ p e, C.pays.lookup u = some p ∧ σ.h.plans.lookup u = some e ∧ ∀ (i : Nat) o,
      (p σ.s).outs[i]? = some o → o.2.1 → ∃ y ∈ new, (C.K σ.s).adr.lookup o.2.2.1 = some y.2.a ∧ e.out ET i = some y.2.N)
    (hv : (C'.K σ.s).vers = (C.K σ.s).vers := by rfl) : Inv P R ET C' { A with gv := gv } W { σ with h := { σ.h with notes := σ.h.notes ++ new } } := by
  have gr : Grow C.pays C'.pays σ.h { σ.h with notes := σ.h.notes ++ new } := ⟨hp ▸ id, id, look_app⟩
  have ad : adrs (C'.K σ.s) = adrs (C.K σ.s) := by funext w; simp only [adrs, ha]
  have en : ∀ {u p e}, (C.K σ.s).pays.lookup u = some p → Ent σ.h (C.K σ.s) p e →
      Ent { σ.h with notes := σ.h.notes ++ new } (C'.K σ.s) p e := fun a g =>
    ⟨g.1.imp fun _ _ => look_app, g.2, g.3.trans (by rw [rest_app hn (k.bk _ _ _ a)])⟩
  have l := I.link
  have xm := I.x.mono (K' := C'.K σ.s) (a' := { A with gv := gv }) gr (ha ▸ id) (hb ▸ id) (List.subset_append_left ..) fun _ => id
  exact ⟨hp ▸ ⟨l.1, l.2, fun u p e a b => (l.3 u p e a b).imp_left (en ((k.pays u p a).2 _).2), l.4, hb ▸ l.5,
      hb ▸ fun u p e a b => en a (l.6 u p e a b), hb ▸ fun x m => (l.z x m).imp_right (.imp fun _ g => ⟨g.1.trans_le ht, g.2⟩), l.8,
      hb ▸ hv ▸ l.9⟩,
    List.forall_mem_append.2 ⟨fun y m => (I.nts y m).mono gr hg fun _ => id,
      fun y m => (hs y m).mono gr (fun _ => id) fun _ => id⟩,
    by simp only [hn, List.map_append, I.dom, hd], ad ▸ I.adr, fun z m => (I.src z m).imp (by simp only [Coin, ad]; exact id)
      fun ⟨l, a, b⟩ => ⟨l, a, b.mono gr⟩, fun l m => (I.val l m).imp fun _ g => ⟨g.1.mono gr, g.2⟩, I.msk, I.box, hc,
    xm.sb, xm.en, xm.pk, fun u m => (hl u m).elim (xm.lnd u) fun ⟨p, e, a, b, c⟩ => ⟨p, e, hp ▸ a, b, fun i o d f =>
      let ⟨y, m, g⟩ := c i o d f; ⟨y, List.mem_append_right _ m, ha ▸ g⟩⟩⟩
theorem PubOk.grow (k : PubOk P C A W) {C' : Pub G} {gv : List (Nat × Note Nat)} {nb : Bool → _}
    (hp : C'.toHist = C.toHist) (hn : ∀ d, (C'.K d).notes = (C.K d).notes ++ nb d ∧ (C'.K d).pays = (C.K d).pays ∧
      (C'.K d).vers = (C.K d).vers) (ho : ∀ x, Hd.Old C x → Hd.Old C' x) (hb : ∀ d, ∀ y ∈ nb d, Hd.Old C' y.1)
    (hs : ∀ u ∈ C'.landed, ∃ p, C.pays.lookup u = some p ∧ ∀ d, (p d).ins ⊆ (C'.K d).spent)
    (gn : (gv.map fun x => (x.2.pk, x.2.rcm, x.2.ψ)).Nodup) (ha : ∀ d, (C'.K d).adr = (C.K d).adr := by exact fun _ => rfl) :
    PubOk P C' { A with gv := gv } W := by
  refine ⟨hp ▸ k.adm, hp ▸ fun u p m => (k.pays u p m).imp_right fun g d => (hn d).2.1 ▸ g d,
    fun d => (hn d).2.1 ▸ fun u p a x i => ?_, fun d y m => let ⟨p, g⟩ := k.vr d y ((hn d).2.2 ▸ m)
      ⟨p, (hn d).2.1 ▸ g.1, rest_app (hn d).1 (k.bk d _ _ g.1) ▸ g.2⟩,
    fun d => (hn d).1 ▸ List.forall_mem_append.2 ⟨fun y m => ho _ (k.dom d y m), hb d⟩, hp ▸ hs, gn,
    hp ▸ k.ups, hp ▸ k.ok, k.rc, fun w j v m => (k.ek w j v m).imp fun _ g d => ha d ▸ g d⟩
  obtain ⟨y, g⟩ := Option.isSome_iff_exists.1 (k.bk d u p a x i); rw [(hn d).1, look_app g]; rfl
theorem sim_give (k : PubOk P C A W) (a x0 x) (ih : ∀ r A' W', PubOk P (C.after P.E (.give a x0) r) A' W' → SimAt N ω P S rs
    (C.after P.E (.give a x0) r) (fun s h => κ s (r, h, A')) (Inv P R ET (C.after P.E (.give a x0) r) A' W')) :
    SimAt N ω P S rs C (fun s h => giveT P s (t s) ET C h A a x (κ s)) (Inv P R ET C A W) := by
  obtain ⟨v1, g1⟩ := ask_det (S := S) (rs := rs) (ω := ω) (R := R) k .own [x.rcm, x.pk]
  obtain ⟨c, g2⟩ := ask_det (S := S) (rs := rs) (ω := ω) (R := R) k .cm [v1, x.ψ, x.v]
  simp only [giveT]
  refine Sim.bind (Sim.ask (fun σ n I F => ⟨g1 σ n I F, I.hear _⟩) (Sim.bind (Sim.ask (fun σ n I F =>
    ⟨g2 σ n I F, I.hear _⟩) ?_)))
  split
  swap; exact step_same k rfl (ih _)
  rename_i hc
  obtain ⟨pk, -, -, nw⟩ := hc
  generalize born _ _ - _ = b
  have k' : PubOk P (C.after P.E (.give a x0) (.took x.v b)) { A with gv := A.gv ++ [(C.t, x)] } W :=
    k.grow rfl (fun _ => ⟨rfl, rfl, rfl⟩) (fun y => old_tick)
      (fun d y m => by obtain ⟨w, -, rfl⟩ := List.mem_map.1 m; exact Nat.lt_succ_self _) k.spent
      (by rw [List.map_append, List.nodup_append]
          exact ⟨k.gn, by simp, List.forall_mem_map.2 fun y m => List.forall_mem_singleton.2 (nw y m)⟩)
  refine (ih (.took x.v b) _ W k').move fun σ n I F => ?_
  have I' := I.grow k (C' := C.after P.E (.give a x0) (.took x.v b)) (gv := A.gv ++ [(C.t, x)])
    (new := ((C.K σ.s).adr.lookup (.inl a)).toList.map fun w =>
      (.given C.t, ⟨w, (adrs (C.K σ.s) w).idxOf (.inl a) + 1, x.map .w⟩))
    rfl (Nat.le_succ _) rfl rfl rfl (by simp [Function.comp_def]) (List.subset_append_left ..) (fun y m => by
      obtain ⟨w, e, rfl⟩ := List.mem_map.1 m
      exact ⟨x, by simp, rfl, pk ▸ I.adr _ _ _ (adr_idx (by simpa using e)), Nat.succ_ne_zero _⟩) I.chain fun _ => .inl
  refine ⟨_, σ.D, I', rfl, fun b u g => I'.enter k' F rfl (fun y m u p i j => ?_) _ _ _ _ _ _ _ g⟩
  obtain ⟨w, e, rfl⟩ := List.mem_map.1 m
  exact Nat.lt_irrefl _ (k.old i j)

theorem lands_of {b r p} (m : r ∈ A.ups) (h : holds b r.2) (a : C.pays.lookup r.1.u = some p) :
    r.1.u ∈ C.landed ++ (lands C A b).map (·.1) := by
  by_cases c : r.1.u ∈ C.landed; exact List.mem_append_left _ c
  obtain ⟨i, e⟩ := Option.isSome_iff_exists.1 (show (A.ups.find? fun x => x.1.u = r.1.u && holds b x.2).isSome from
    List.find?_isSome.2 ⟨r, m, by simp [h]⟩)
  exact List.mem_append_right _ (List.mem_map.2 ⟨(_, i.1.f), List.mem_filterMap.2 ⟨r.1.u, (List.mem_insertionSort _).2
    (List.mem_filter.2 ⟨List.mem_map.2 ⟨_, look_mem a, rfl⟩, by simpa using c⟩), by rw [e]; rfl⟩, rfl⟩)
theorem DetOf.validT {D ans Q B} (X : Ctx P S rs ω Q D ans n (U := U)) (ch) : Det n (validT P R B ch)
    (decide ((Rules P ch ∧ ∀ x ∈ forms ch, HeldProofs P (Hω ω) (· ∈ B.v) (· ∈ B.s) (anchor P (Hω ω) (ch.take x.2.ℓ)) x.2) ∧ N6 ch ∧ R.node ch ((forms ch).map (·.2.eff.tx (Hω ω))))) := by
  refine (Det.each _ _ fun x _ => DetOf.heldT X ch x.2).bind (.pure ?_)
  simp only [List.all_map, List.all_eq_true, Function.comp_def, decide_eq_true_eq, decide_eq_decide, and_assoc, List.map_map]
theorem Int.cm_plan {ps s π} {h : Hon U} {j p y κ e i a v} (g : Int ps s h ((loc j p y κ).sym s π) (.cm e i a v)) :
    h.plans.lookup y.u = some e := by
  generalize hx : Id.cm e i a v = x at g
  generalize ha : (loc j p y κ).sym s π = z at g
  cases g <;> cases hx <;> cases κ <;> simp only [loc, Loc.sym, reduceCtorEq, Pos.label, lab, Sym.lab.injEq,
    Prod.mk.injEq, Sym.chg.injEq] at ha
  · rename_i o _ _ _; have := name_out.1 (congrArg Thing.isOut ha.1); rw [ha.1] at this; cases this; exact o.1
  · rwa [ha.1]
theorem Inv.leaf (I : Inv P R ET C A W σ) (F : σ.Fix ω tt n) {u e i pk v} (c : σ.h.plans.lookup u = some e) (d : Src e i pk v)
    (g : Hide.Sec n (tt (rcId e i))) (m : n (tt (.cm e i pk v)) ∈ (C.L.flatMap leaves).map Tm.w) : u ∈ C.landed := by
  simp only [List.mem_map, List.mem_flatMap, leaves] at m
  obtain ⟨v, ⟨b', h1, Y, h2, h3⟩, h4⟩ := m
  obtain ⟨_, p, y, κ, z', l, -, i', q⟩ := I.onchain F (x := .cm e i pk _) ⟨has_of c, d⟩
    ((I.ctx F).cm_closed g) h4.symm (.inr ⟨Y, List.mem_flatten.2 ⟨b', h1, h2⟩, by
      simp only [List.mem_append, List.mem_map, Form.shows, List.mem_flatMap] at h3 ⊢
      exact h3.imp_left fun ⟨p, a, b⟩ => ⟨p, a, by simp [b]⟩⟩)
  cases q.eq (.inl Tag.noConfusion)
  exact I.link.idx i'.cm_plan c ▸ l
theorem Inv.dead (I : Inv P R ET C A W σ) (k : PubOk P C A W) (F : σ.Fix ω tt n) {v w c os x}
    (wh : (C.K σ.s).adr.lookup (.inl v) = some w) (q : List.Forall₂ (Opd C.toHist W) (C.pays.map (·.1)) os)
    (no : (known A.enc os.flatten).find? (·.c = c) = none) : Det n (deadT P σ.s ET C σ.h v c x) true := by
  have X := I.ctx F
  refine (Det.eqT _ _).bind ?_
  split; swap; exact .pure rfl
  rename_i g
  simp only [decide_eq_true_eq] at g
  obtain ⟨x1, x2⟩ := x
  obtain ⟨z, d, r⟩ := X.entry (x := .r (seed U 2 x1 x2)) trivial (X.closed Tag.noConfusion) (g.trans (X.w _))
  cases r.eq (.inl Tag.noConfusion)
  obtain ⟨l, m, i'⟩ := (I.src _ d).resolve_left (Int.coin (ps := []) (s := false) (h := σ.h) .nm)
  have sy := I.inj k F i' .nm (.inl rfl)
  cases l <;> simp only [Loc.sym, reduceCtorEq, Sym.nm.injEq, true_and, OfNat.one_ne_ofNat, OfNat.zero_ne_ofNat, false_and] at sy
  rename_i i p u j; obtain ⟨rfl, sy⟩ := sy
  obtain ⟨a, lj⟩ := k.ok _ m
  obtain ⟨e, pl⟩ := I.link.ex a.1
  simp only [pl, Option.elim, Entry.out]
  cases o : e.q.outs[x2]?; exact .pure rfl
  obtain ⟨⟨j', c', r, v'⟩, o1, rfl, o2⟩ := (f2_get (I.link.ent _ _ _ a.1 pl).1.outs).2 o
  refine (Det.eqT _ _).bind ((Det.memW X _ _).bind (Det.bind (Det.each _ _ fun y _ =>
    Det.bind (Det.eqT _ _) (Det.bind (Det.eqT _ _) (Det.bind (Det.eqT _ _) (.pure rfl)))) (.pure ?_)))
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.any_map, List.any_eq_true, Function.comp, id,
    Bool.and_eq_true, decide_eq_true_eq, X.w]
  refine or_iff_not_imp_left.2 fun h => ?_
  obtain ⟨h1, h2⟩ := (not_or.1 h).imp not_not.1 not_not.1
  have dv := I.adr _ _ _ (adr_idx wh)
  cases c'
  · obtain ⟨b, e1, e2⟩ := (out_name (u := 0) (List.mem_of_getElem? o1)).2.2 rfl
    rw [o2 b e1, X.w] at h1
    have nz : pkOf b ≠ 0 := fun e => X.not_ans dv (X.closed Tag.noConfusion) (Tm.w.inj h1 ▸ e ▸ .head _)
    obtain ⟨l1, l2⟩ := I.mo k a
    obtain ⟨j0, l0, e0⟩ := List.mem_iff_getElem.1 (List.mem_map_of_mem (f := oi (p σ.s)) (mem_full.2 ⟨(perm_perm (σ.π.getD i [])).symm.subset
      (List.mem_range.2 (l1 ▸ ((k.pays _ _ a.1).2 σ.s).1 ▸ (List.getElem?_eq_some_iff.1
        (mem_outs.1 (List.mem_of_getElem? o1)).choose_spec.1).1)), _, e2, nz⟩))
    have nd := ord_nd (p := p σ.s) (c := (p false).memo.length) ((perm_perm (σ.π.getD i [])).nodup_iff.2 List.nodup_range)
    obtain rfl : j = j0 := (List.getElem?_inj (by omega) nd.1).1 (by
      rw [List.getElem?_eq_getElem (by omega), ← getD_lt (d := 0), sy, ord, List.getElem?_append_left l0,
        List.getElem?_eq_getElem l0, e0, oi_out o1])
    obtain ⟨b', mb, g⟩ := f2_mem q.flip (List.mem_map.2 ⟨_, look_mem a.1, rfl⟩)
    obtain ⟨o', mo, g1, g2, g3⟩ := g _ _ a j (by rwa [List.length_map, l2] at l0) lj
    obtain ⟨N, g2⟩ := Option.isSome_iff_exists.1 g2
    exact absurd (decide_eq_true (I.same F g3 m rfl)) (List.find?_eq_none.1 no ⟨_, _, N.1, N.2⟩ (List.mem_append_right _
      (List.mem_filterMap.2 ⟨o', List.mem_flatten.2 ⟨_, mb, mo⟩, by rw [if_neg g1, g2]; rfl⟩)))
  obtain ⟨p', e', a', pl', g⟩ := I.x.lnd _ (I.leaf F (i := some x2) pl o (I.sec1 F ⟨pl, p, a.1, o1⟩) h2)
  cases a.1.symm.trans a'; cases pl.symm.trans pl'
  obtain ⟨y, my, g1, g2⟩ := g _ _ o1 rfl
  obtain ⟨p', b1, b2⟩ := I.x.pk _ (List.mem_append_right _ (look_mem pl))
  cases b1.symm.trans ((k.pays _ _ a.1).2 σ.s).2
  obtain ⟨_, o', b3⟩ := (f2_get b2).1 o1; cases o.symm.trans o'
  obtain ⟨w', b3, b4⟩ := b3 rfl; cases g1.symm.trans b3
  simp only [Entry.out, o, Option.map_some, Option.some.injEq] at g2
  refine ⟨y, my, by rw [← g2, wh]; refine ⟨⟨⟨congrArg _ ?_, rfl⟩, rfl⟩, rfl⟩; (
    rcases b4 with b4 | ⟨k', b4⟩
    · obtain ⟨b, rfl⟩ := Sum.isLeft_iff.1 b4
      rw [o2 b rfl, X.w] at h1
      exact (Id.pk.inj (X.uniq dv (Tm.w.inj h1 ▸ I.adr _ _ _ (adr_idx g1)))).1
    · obtain ⟨z, d, r⟩ := X.entry (x := .pk ..) trivial (X.closed Tag.noConfusion) (b4 ▸ h1)
      cases r.eq (.inl Tag.noConfusion); exact (Id.pk.inj (X.uniq dv d)).1)⟩
theorem Inv.lock (I : Inv P R ET C A W σ) (k : PubOk P C A W) (F : σ.Fix ω tt n) {v c os x} (hv : v ∈ σ.ans)
    (q : List.Forall₂ (Opd C.toHist W) (C.pays.map (·.1)) os)
    (no : (known A.enc os.flatten).find? (·.c = c) = none) : Det n (lockT P σ.s ET C v c x) true := by
  have X := I.ctx F
  refine (Det.eqT _ _).bind ?_
  split; swap; exact .pure rfl
  rename_i g
  simp only [decide_eq_true_eq] at g
  obtain ⟨x1, x2⟩ := x
  obtain ⟨z, d, r⟩ := X.entry (x := .r (seed U 2 x1 x2)) trivial (X.closed Tag.noConfusion) (g.trans (X.w _))
  cases r.eq (.inl Tag.noConfusion)
  obtain ⟨l, m, i'⟩ := (I.src _ d).resolve_left (Int.coin (ps := []) (s := false) (h := σ.h) .nm)
  have sy := I.inj k F i' .nm (.inl rfl)
  cases l <;> simp only [Loc.sym, reduceCtorEq, Sym.nm.injEq, true_and, OfNat.one_ne_ofNat, OfNat.zero_ne_ofNat, false_and] at sy
  rename_i i p u j; obtain ⟨rfl, sy⟩ := sy
  obtain ⟨a, lj⟩ := k.ok _ m
  obtain ⟨e, pl⟩ := I.link.ex a.1
  simp only [show C.pays.lookup u = some p from a.1, Option.elim_some]
  rcases o1 : (p σ.s).outs[x2]? with _ | ⟨j', c', r, v'⟩; exact .pure rfl
  simp only [Option.elim_some]; split; exact .pure rfl
  rename_i nz
  cases c'
  · obtain ⟨b, e1, e2⟩ := (out_name (u := 0) (List.mem_of_getElem? o1)).2.2 rfl
    replace nz : pkOf b ≠ 0 := fun e => nz (by rw [show r = _ from e1]; exact decide_eq_true e)
    obtain ⟨l1, l2⟩ := I.mo k a
    obtain ⟨j0, l0, e0⟩ := List.mem_iff_getElem.1 (List.mem_map_of_mem (f := oi (p σ.s)) (mem_full.2 ⟨(perm_perm (σ.π.getD i [])).symm.subset
      (List.mem_range.2 (l1 ▸ ((k.pays _ _ a.1).2 σ.s).1 ▸ (List.getElem?_eq_some_iff.1
        (mem_outs.1 (List.mem_of_getElem? o1)).choose_spec.1).1)), _, e2, nz⟩))
    have nd := ord_nd (p := p σ.s) (c := (p false).memo.length) ((perm_perm (σ.π.getD i [])).nodup_iff.2 List.nodup_range)
    obtain rfl : j = j0 := (List.getElem?_inj (by omega) nd.1).1 (by
      rw [List.getElem?_eq_getElem (by omega), ← getD_lt (d := 0), sy, ord, List.getElem?_append_left l0,
        List.getElem?_eq_getElem l0, e0, oi_out o1])
    obtain ⟨b', mb, g⟩ := f2_mem q.flip (List.mem_map.2 ⟨_, look_mem a.1, rfl⟩)
    obtain ⟨o', mo, g1, g2, g3⟩ := g _ _ a j (by rwa [List.length_map, l2] at l0) lj
    obtain ⟨N, g2⟩ := Option.isSome_iff_exists.1 g2
    exact absurd (decide_eq_true (I.same F g3 m rfl)) (List.find?_eq_none.1 no ⟨_, _, N.1, N.2⟩ (List.mem_append_right _
      (List.mem_filterMap.2 ⟨o', List.mem_flatten.2 ⟨_, mb, mo⟩, by rw [if_neg g1, g2]; rfl⟩)))
  obtain ⟨p', b1, b2⟩ := I.x.pk _ (List.mem_append_right _ (look_mem pl))
  cases b1.symm.trans ((k.pays _ _ a.1).2 σ.s).2
  obtain ⟨_, -, b3⟩ := (f2_get b2).1 o1
  obtain ⟨w, b3, -⟩ := b3 rfl
  simp only [show (C.K σ.s).adr.lookup r = some w from b3, Option.elim_some]
  refine Det.bind (Det.each (fun _ => false) _ fun i _ => (Det.eqT _ _).eq (by
    simp only [decide_eq_false_iff_not]; intro g
    obtain ⟨z, d, r⟩ := X.entry (x := .r (seed U 1 w i)) trivial (X.closed Tag.noConfusion) (g.trans (X.w _))
    cases r.eq (.inl Tag.noConfusion); exact X.not_ans d (X.closed Tag.noConfusion) (.tail _ hv))) (.pure rfl)
theorem sim_dec (k : PubOk P C A W) (d c) {K : Bool → Hon U → Nat → Play Tag}
    (ih : ∀ g W', PubOk P C A W' → SimAt N ω P S rs C (fun s h => K s h g) (Inv P R ET C A W')) :
    SimAt N ω P S rs C (fun s h => opnT P s (t s) ET C h A d c (K s h)) (Inv P R ET C A W) := by
  unfold opnT
  refine Sim.weak (Sim.bind (simEach (J := fun _ _ _ => True) (R := R) (Q := Opd C.toHist) (Le := (· ⊆ ·)) (fun _ _ => id)
    (fun _ _ _ => List.Subset.trans) (fun _ _ _ _ s g i p a j l l' => (g i p a j l l').imp fun _ b => ⟨b.1, b.2.1, b.2.2.1, s b.2.2.2⟩) _
    (fun u m W K k' ih => let ⟨_, a⟩ := look_some m; sim_open k' ⟨a, rfl⟩ ih) k fun os W1 _ q k1 => ?_)) fun σ _ I _ => ⟨I, trivial⟩
  obtain ⟨v, g⟩ := ask_det (S := S) (rs := rs) (ω := ω) (R := R) k1 .key [d, 5]
  refine Sim.bind (.ask (I' := fun σ => Inv P R ET C A W1 σ ∧ v ∈ σ.ans) (fun σ n i F => ⟨g σ n i.1 F, i.1.hear v, .head _⟩) ?_)
  cases e : (known A.enc os.flatten).find? _
  exacts [Sim.detB (fun σ n I F => DetOf.needAll fun y _ => I.1.lock k1 F I.2 q e) ((ih _ W1 k1).weak fun _ _ I _ => I.1),
    (ih _ W1 k1).weak fun _ _ I _ => I.1]
theorem step_give (k : PubOk P C A W) (a x) (al : C.allows P.E P.M (X P R) (.give a x)) :
    StepOk N P S R rs ω C A W t κ rq (.give a x) := fun ih => by
  simp only [Pub.allows, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at al
  simp only [stepT]
  refine Sim.weak (Sim.bind (simEach (J := fun _ _ _ => True) (R := R) (Q := Opd C.toHist) (Le := (· ⊆ ·)) (fun _ _ => id)
    (fun _ _ _ => List.Subset.trans) (fun _ _ _ _ s g i p a j l l' => (g i p a j l l').imp fun _ b => ⟨b.1, b.2.1, b.2.2.1, s b.2.2.2⟩) _
    (fun u m W K k' ih => let ⟨_, a⟩ := look_some m; sim_open k' ⟨a, rfl⟩ ih) k fun os W1 _ q k1 =>
      Sim.weak ?_ fun σ _ I _ => I.1)) fun σ _ I _ => ⟨I, trivial⟩
  split; exact step_same k1 rfl (ih _)
  cases e : (known A.enc os.flatten).find? _
  · exact Sim.detB (fun σ n I F => DetOf.needAll fun y _ => I.dead k1 F (al.2 _).choose_spec q e) (step_same k1 rfl (ih _))
  · simp only [Option.elim]; split; exacts [sim_give k1 _ _ _ ih, step_same k1 rfl (ih _)]
theorem Inv.made (hP : P.Ok) (I : Inv P R ET C A W σ) (k : PubOk P C A W) {u f p x} (a : C.pays.lookup u = some p)
    (m : x ∈ madeT P ET (C.K σ.s) σ.h u f (p σ.s)) : Kind P ET C.pays σ.s σ.h A.gv σ.D x ∧ (Hd.Old C x.1 ↔ u ∈ C.landed) ∧
    ∃ e i pk v, σ.h.plans.lookup u = some e ∧ Src e i pk v ∧ cmT x.2.N = tt (.cm e i pk v) ∧
      ∀ n, σ.Fix ω tt n → Hide.Sec n (tt (rcId e i)) := by
  obtain ⟨e, b⟩ := I.link.ex a
  simp only [madeT, b, Option.toList_some, List.flatMap_singleton, List.mem_cons, List.mem_filterMap, List.mem_filter,
    Option.map_eq_some_iff] at m
  rcases m with rfl | ⟨⟨⟨j, c, o⟩, i⟩, ⟨m, rfl⟩, w, -, rfl⟩
  · have : 0 < e.q.c P := by
      have := k.pays _ p a
      rw [Req.c, (I.link.ent _ p e a b).1.len, (this.2 _).1]; exact Nat.div_pos (by omega) hP.C
    exact ⟨⟨e, b, rfl⟩, .rfl, e, none, _, _, b, rfl, by
      simp only [Entry.change, eff_a e (show e.q.c P - 1 < e.q.c P by omega)]; rfl,
      fun n F => I.sec0 F (has_of b)⟩
  · have o' : OutAt C.pays σ.s σ.h u e i (j, true, o) := ⟨b, p, a, List.mem_zipIdx_iff_getElem?.1 m⟩
    obtain ⟨_, this, -⟩ := I.link.out o'
    simp only [Entry.out, this, Option.map_some, Option.getD_some]
    exact ⟨⟨e, i, _, o', rfl⟩, .rfl, e, some i, _, _, b, this, rfl, fun n F => I.sec1 F o'⟩
theorem step_block (hP : P.Ok) (k : PubOk P C A W) (b) : StepOk N P S R rs ω C A W t κ rq (.block b) := fun ih => by
  simp only [stepT]
  refine Sim.detB (fun σ n I F => DetOf.validT (I.ctx F) _) ?_
  split
  swap; exact step_same k rfl (ih _)
  rename_i hc
  obtain ⟨⟨ru, n5⟩, -⟩ := of_decide_eq_true hc
  have k' : PubOk P (C.after P.E (.block b) (.joined (lands C A b))) A W :=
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
  have md := fun σ (I : Inv P R ET C A W σ) x (m : x ∈ (lands C A b).flatMap fun x => (C.pays.lookup x.1).toList.flatMap
      fun p => madeT P ET (C.K σ.s) σ.h x.1 x.2 (p σ.s)) =>
    (List.mem_flatMap.1 m).imp fun z g => And.intro (mem_lands g.1).1 ((List.mem_flatMap.1 g.2).elim fun p c =>
      I.made (ω := ω) hP k (Option.mem_toList.1 c.1) c.2)
  refine Sim.detB (a := ()) (fun σ n I F => DetOf.needAll fun x m => (Det.memW (I.ctx F) _ _).bind (.pure ?_))
    ((ih (.joined (lands C A b)) A W k').move fun σ n I F => ?_)
  · obtain ⟨z, a, -, -, e, i, pk, v, c, d, f, g⟩ := md σ I x m
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, f, List.mem_map, List.mem_flatMap, leaves]
    rintro ⟨v, ⟨b', h1, Y, h2, h3⟩, h4⟩
    obtain ⟨_, p, y, κ, z', l, -, i', q⟩ := I.onchain F (x := .cm e i pk _) ⟨has_of c, d⟩
      ((I.ctx F).cm_closed (g n F)) h4.symm (.inr ⟨Y, List.mem_flatten.2 ⟨b', h1, h2⟩, by
        simp only [List.mem_append, List.mem_map, Form.shows, List.mem_flatMap] at h3 ⊢
        exact h3.imp_left fun ⟨p, a, b⟩ => ⟨p, a, by simp [b]⟩⟩)
    cases q.eq (.inl Tag.noConfusion)
    exact a (I.link.idx i'.cm_plan c ▸ l)
  have I' := I.grow k (C' := C.after P.E (.block b) (.joined (lands C A b))) (gv := A.gv)
    rfl (Nat.le_succ _) rfl rfl rfl ?_ (fun _ => id) (fun y m => (md σ I y m).choose_spec.2.1) (fun Y m v mv => ?_) fun u m => (List.mem_append.1 m).imp_right fun m => ?ld
  case ld =>
    obtain ⟨x, m', rfl⟩ := List.mem_map.1 m
    obtain ⟨p, a, -⟩ := k'.spent x.1 (List.mem_append_right _ m)
    obtain ⟨e, c⟩ := I.link.ex a
    refine ⟨p, e, a, c, fun i o d f => ?_⟩
    obtain ⟨p', b1, b2⟩ := I.x.pk _ (List.mem_append_right _ (look_mem c))
    cases b1.symm.trans ((k.pays _ _ a).2 σ.s).2
    obtain ⟨y, o', b3⟩ := (f2_get b2).1 d
    obtain ⟨w, b3, -⟩ := b3 f
    refine ⟨(.slot x.1 o.1, ⟨w, _, (e.out ET i).getD .zero⟩), List.mem_flatMap.2 ⟨x, m', List.mem_flatMap.2 ⟨p, Option.mem_toList.2 a,
      List.mem_flatMap.2 ⟨e, Option.mem_toList.2 c, .tail _ (List.mem_filterMap.2 ⟨(o, i), List.mem_filter.2 ⟨mem_zi d, f⟩,
        by rw [b3]; rfl⟩)⟩⟩⟩, b3, ?_⟩
    simp only [Entry.out, show e.q.outs[i]? = _ from o']; rfl
  · refine ⟨_, σ.D, I', rfl, fun b u g => I'.enter k' F rfl (fun y m u p i j => ?_) _ _ _ _ _ _ _ g⟩
    obtain ⟨z, a, -, c, -⟩ := md σ I y m
    exact a (c.1 (k.old i j))
  · simp only [List.map_flatMap]
    refine List.flatMap_congr fun x _ => List.flatMap_congr fun p m => ?_
    obtain ⟨e, c⟩ := I.link.ex (Option.mem_toList.1 m)
    simp only [madeT, c, Option.toList_some, List.flatMap_singleton, Side.made, List.map_cons, List.map_filterMap,
      Option.map_map, Function.comp_def, List.cons.injEq, true_and]
    exact zi_aux (fun o : Nat × Bool × (Nat ⊕ Nat) × Nat => o.2.1)
      (fun o => ((C.K σ.s).adr.lookup o.2.2.1).map fun w => (Hd.slot x.1 o.1, w)) _
  · simp only [Pub.after, Pub.book, List.flatten_append, List.flatten_singleton, List.mem_append] at m
    rcases m with m | m
    · exact (I.chain Y m v mv).imp_right fun ⟨i, p, y, κ, c, d⟩ => ⟨i, p, y, κ, List.mem_append_left _ c, d⟩
    refine or_iff_not_imp_left.2 fun o => ?_
    have f : ((fullChain P C.L).length, Y) ∈ forms (fullChain P (C.L ++ [b])) := by
      rw [fullChain, fullChain, ← List.append_assoc, forms_concat]; exact List.mem_append_right _ (List.mem_map_of_mem m)
    obtain ⟨r, mr, h, i, p, κ, a, w⟩ := I.held hP k F m (ru.2.2.1 _ f).1 (fun j hj => ((n5 _ f).1 j hj).1) (n5 _ f).2 mv o
    exact ⟨i, p, r.1, κ, lands_of mr h.1 a, w⟩
end PrivacyGame.Recursive
