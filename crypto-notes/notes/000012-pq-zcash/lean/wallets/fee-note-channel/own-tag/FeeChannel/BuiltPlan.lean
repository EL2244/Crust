import FeeChannel.Evidence
import LedgerRules.StaticMemoComplete
/-! This plan is a built plan in the base wallet's sense, so the liveness theorems press_ok and whole_live apply. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.FeePay
open List Safe PS
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Au : Auth} {X : FeePay W} {au vr : W} {ks nk x} {q : Req (Note W) W} {rg : Prop} {l l' : List (Item W)}
/-- forget pk, rcm and blind of an output -/
def er (a : Item W) : Item W := if a.1.sp then a else ({ a.1 with nt.pk := a.1.th, nt.rcm := a.1.th }, a.1.th, a.2.2)
theorem er_sp (a : Item W) : (er a).1.sp = a.1.sp ∧ (er a).1.nt.v = a.1.nt.v ∧ (er a).2.2 = a.2.2 := by unfold er; split <;> exact ⟨rfl, rfl, rfl⟩
theorem via {β} (e : l'.map er = l.map er) (p : Bool → Bool) (f : Item W → β) (h : ∀ a, p a.1.sp = true → f (er a) = f a) :
    (l'.filter (p ·.1.sp)).map f = (l.filter (p ·.1.sp)).map f := by
  have k (l : List (Item W)) : (l.filter (p ·.1.sp)).map f = ((l.map er).filter (p ·.1.sp)).map f := by
    rw [filter_map, map_map]; simp only [Function.comp_def, (er_sp _).1]; exact map_congr_left fun a m => (h a (mem_filter.1 m).2).symm
  rw [k, k l, e]
theorem via1 {β} (e : l'.map er = l.map er) (f : Item W → β) (h : ∀ a, f (er a) = f a) : l'.map f = l.map f := by
  simpa using via e (fun _ => true) f fun a _ => h a
theorem er_any (e : l'.map er = l.map er) : l'.any (·.2.2.2) = l.any (·.2.2.2) := by
  have := congrArg (any · id) (via1 e (·.2.2.2) fun a => congrArg Prod.snd (er_sp a).2.2); simpa only [any_map, Function.comp_def, id] using this
theorem er_item {a b g} (e : l'.map er = l.map er) (h : ∀ y ∈ l, ItemOk o P a b g y rg) : ∀ y ∈ l', ItemOk o P a b g y rg := fun y m => by
  have k (y : Item W) : ItemOk o P a b g (er y) rg ↔ ItemOk o P a b g y rg := by
    unfold er; split; rfl
    next s => exact ⟨fun k => ⟨k.1, (absurd · s), k.3, fun t => absurd (k.4 t).1 s, k.5⟩, fun k => ⟨k.1, (absurd · s), k.3, fun t => absurd (k.4 t).1 s, k.5⟩⟩
  obtain ⟨z, mz, t⟩ := mem_map.1 (e ▸ mem_map_of_mem (f := er) m)
  exact (k y).1 (t ▸ (k z).2 (h z mz))
theorem asked {ck a a' gr hd As f f'} (ow : P.own = false) (h : Asked o P ks x q ck a gr hd l f) (e : l'.map er = l.map er) (ef : f'.2.2 = f.2.2)
    (ea : a' = a ∨ ∀ y ∈ l, y.1.sp = false) :
    Asked o P ks x { q with outs := (l'.filter (!·.1.sp)).map fun y => (y.1.nt.pk, y.1.nt.v.toNat, ck), chg := f'.1 } ck a' gr { hd with As } l' f' := by
  have bo (q : Req (Note W) W) : bOuts P q = q.outs := filter_eq_self.2 fun _ _ => by simp [bFold, ow]
  have vs := (via e (!·) (fun y => y.1.nt.v.toNat) fun a _ => congrArg _ (er_sp a).2.1)
  have ou := h.outs.map (·.2)
  rw [bo, map_map, map_map] at ou
  have ou := vs ▸ ou
  have so : sumO ((l'.filter (!·.1.sp)).map fun y => (y.1.nt.pk, y.1.nt.v.toNat, ck)) = sumO q.outs := by
    have := perm_sum (ou.map (fun n : Nat => (n : Int))); simpa only [sumO, map_map, Function.comp_def] using this
  have ln : ((l'.filter (!·.1.sp)).map fun y => (y.1.nt.pk, y.1.nt.v.toNat, ck)).length = q.outs.length := by simpa only [length_map] using ou.length_eq
  have fe := h.fee; rw [bo] at fe
  refine ⟨.trans (.of_eq ?_) h.ins, .of_eq (by rw [bo, map_map]; rfl), by rw [ln, via e (!·) (·.2.2.1) fun a _ => congrArg Prod.fst (er_sp a).2.2]; exact h.salt,
    h.root, h.hd, ⟨rfl, ef ▸ fe.2.1, by rw [bo, so, ef]; exact fe.2.2⟩, so ▸ h.bal, h.nodup, h.win, by
      rw [ln, show l'.length = l.length by simpa using congrArg length e]; exact h.size⟩
  refine (via e (fun b => b) _ fun a s => by rw [er, ite_eq_left s]).trans ?_
  exact ea.elim (· ▸ rfl) fun s => by rw [filter_eq_nil_iff.2 fun a m => by simp [s a m]]; rfl
theorem fill_er {r d} : ((X.fill o P au vr r d).items nk).map er = (d.items nk).map er := by
  have k (l : List (Option (Raw W))) : ((l.filterMap id).map (Raw.res nk)).map er = (l.map (Option.map fun a => er (a.res nk))).filterMap id := by
    rw [map_map, map_filterMap, filterMap_map]; rfl
  rw [Draft.items, Draft.items, k, k]; congr 1
  refine ext_getElem? fun i => ?_
  simp only [fill, getElem?_map, getElem?_mapIdx, Option.map_map]; congr 1; funext a; cases a with
  | none => rfl
  | some a => simp only [Function.comp, Option.map_some]; split; rfl; next s => simp [er, Raw.res, s]
theorem fill_ok {r d} (h : DraftOk o P d nk rg) : DraftOk o P (X.fill o P au vr r d) nk rg :=
  have e := fill_er (o := o) (P := P) (X := X) (au := au) (vr := vr) (nk := nk) (r := r) (d := d)
  have n : ((X.fill o P au vr r d).items nk).length = (d.items nk).length := by simpa using congrArg length e
  ⟨⟨n ▸ h.n, fun c => er_any e ▸ h.clr c, h.cu, via1 e Item.net (fun a => by simp only [Item.net, er_sp]) ▸ h.bal, h.vbal, h.br, h.rho, h.w, h.memo, h.life⟩, er_item e h.item⟩
theorem recoin_ok (hP : P.Ok) {p f x1 own} (h : PlanOk o P p nk l f x1 rg) (ha : own = true → p.au = au ∨ ∀ y ∈ l, y.1.sp = false) (sh : p.dr.acts = []) :
    ∃ l', l'.map er = l.map er ∧ l'.map (·.1) = l.map (·.1) ∧ PlanOk o P (X.recoin o P au vr own p) nk l' f x1 rg := by
  obtain ⟨raw, rfl, hx⟩ := h.hx
  let co := X.coin o vr (rest o P au p.q)
  let raw' := raw.mapIdx fun n a => if n / P.C + 1 < p.q.cells.length ∨ a.1.sp = true then a else (a.1, co (n % P.C + 1), a.2.2)
  have via0 {β} (g : Raw W → β) (k : ∀ a b, a.1.sp = false → g (a.1, b, a.2.2) = g a) : raw'.map g = raw.map g := ext_getElem? fun i => by
    simp only [raw', getElem?_map, getElem?_mapIdx, Option.map_map]; congr 1; funext a; simp only [Function.comp]; split; rfl; next s => exact k _ _ (by simp at s; exact s.2)
  have e : (raw'.map (Raw.res nk)).map er = (raw.map (Raw.res nk)).map er := by rw [map_map, map_map]; exact via0 _ fun a b s => by simp [er, Raw.res, s]
  have e1 : (raw'.map (Raw.res nk)).map (·.1) = (raw.map (Raw.res nk)).map (·.1) := by rw [map_map, map_map]; exact via0 _ fun _ _ _ => rfl
  have n : (raw'.map (Raw.res nk)).length = (raw.map (Raw.res nk)).length := by simp [raw']
  generalize hp : X.recoin o P au vr own p = p'
  have cl : p'.q.cells.length = p.q.cells.length := hp ▸ length_mapIdx
  have lo : p'.q.lo = 0 := hp ▸ h.lo
  have lk : p'.lks o P = p'.q.cells.map (·.link o P p'.au 0 (.ofNat p'.q.cells.length)) := by rw [Plan.lks, SReq.hi, lo, Nat.zero_add]; rfl
  have ce (k : Nat) : p'.q.cells[k]? = p.q.cells[k]?.map fun c => if k + 1 < p.q.cells.length then c else
      { c with z := co 0, blinds := c.blinds.mapIdx fun i b => if c.acts[i]?.any (·.sp) then b else co (i + 1) } := hp ▸ getElem?_mapIdx
  let t (y : Link W U Bool) := (y.rho, y.s, y.owed)
  have tl : (p'.lks o P).map t = (p.lks o P).map t := ext_getElem? fun k => by
    simp only [Plan.lks, getElem?_map, ce, Option.map_map]; congr 1; funext c; simp only [Function.comp]; split <;> rfl
  have pv : (p'.lks o P).getLast? = some p'.prev := by
    have : p'.prev = (p'.lks o P).getLast?.getD p.prev := by rw [lk, ← hp]; rfl
    cases u : (p'.lks o P).getLast? with
    | none => have := congrArg getLast? tl; simp [getLast?_map, u, h.prev] at this
    | some y => rw [this, u]; rfl
  have tp : t p'.prev = t p.prev := by have := congrArg getLast? tl; simpa only [getLast?_map, pv, h.prev, Option.map_some, Option.some.injEq] using this
  refine ⟨_, e, e1, ⟨lo, hp ▸ h.conds, n ▸ hp ▸ h.n, n ▸ cl ▸ h.len, ⟨raw', rfl, ?_⟩, by rw [lk, ← hp]; rfl, pv, fun k c' v' a b => ?_, (congrArg (·.2.2) tp).trans h.paid,
    hp ▸ h.cu, hp ▸ h.vbal, hp ▸ h.branch, h.w, fun c' m => ?_, h.on, hp ▸ h.nw, hp ▸ h.memo, hp ▸ h.life⟩, er_item e fun y m => ?_, .inl (hp ▸ sh), ?_⟩
  · rw [cl, show p'.hx = p.hx from hp ▸ rfl, hx]; exact map_congr_left fun k _ => by rw [← chunk_map, ← chunk_map, via0 _ fun _ _ _ => rfl]
  · obtain ⟨c, ec, rfl⟩ := Option.map_eq_some_iff.1 (ce k ▸ a)
    obtain ⟨v, ev, tv⟩ := Option.map_eq_some_iff.1 (show ((p.prev :: p.lks o P)[k]?).map t = some (t v') by rw [← getElem?_map, map_cons, ← tp, ← tl, ← map_cons, getElem?_map, b]; rfl)
    obtain ⟨k1, ⟨ex, k2, k2'⟩, k3, k4, k5, k6⟩ := h.cell k c v ec ev
    simp only [t, Prod.mk.injEq] at tv
    have ck := (chunk_map P er _ k).symm.trans ((congrArg (chunk P · k) e).trans (chunk_map P er _ k))
    have c1 := (chunk_map P _ _ k).symm.trans ((congrArg (chunk P · k) e1).trans (chunk_map P _ _ k))
    have cle := chunk_le P (raw.map (Raw.res nk)) k
    have xo {b l : List W} {n} (u : b.take n = l) (v : b.length = P.C) : ∃ ex, b = l ++ ex ∧ ex.length = P.C - n := ⟨b.drop n, u ▸ (take_append_drop ..).symm, v ▸ length_drop⟩
    have cn : (chunk P (raw'.map (Raw.res nk)) k).length = (chunk P (raw.map (Raw.res nk)) k).length := by simpa using congrArg length c1
    have hd : p'.q.hd.vbal = p.q.hd.vbal ∧ p'.q.hd.coin = p.q.hd.coin ∧ p'.rho o = p.rho o := hp ▸ ⟨rfl, rfl, rfl⟩
    have fr (s : U) (l : List (Item W)) : l.foldl Item.run s = (l.map (·.1)).foldl (fun s a => if a.sp then s + a.nt.v else s - a.nt.v) s := by rw [foldl_map]; rfl
    refine ⟨by rw [c1, ← k1]; split <;> rfl, xo (ext_getElem? fun i => ?_) (by split <;> simp only [k2, k2', length_mapIdx, length_append, length_map] <;> omega),
      by rw [hd.2.2, ← tv.1]; split <;> exact k3, by rw [cl, ← k4]; split <;> rfl, by rw [cl, hd.1, ← tv.2.1, fr, c1, ← fr, ← k5]; split <;> rfl,
      by rw [hd.2.1, ← tv.2.2, er_any ck, ← k6]; split <;> rfl⟩
    rw [cn]
    rcases Nat.lt_or_ge i (chunk P (raw.map (Raw.res nk)) k).length with li | li
    · have d1 : (k * P.C + i) / P.C = k := by rw [Nat.mul_comm, Nat.mul_add_div hP.C.1, Nat.div_eq_of_lt (by omega)]; rfl
      have d2 : (k * P.C + i) % P.C = i := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have b1 : c.blinds[i]? = raw[k * P.C + i]?.map (·.2.1) := by rw [k2, getElem?_append_left (by simpa using li)]; simp [chunk, getElem?_take, show i < P.C by omega, Raw.res, Function.comp_def]
      have b2 : c.acts[i]? = raw[k * P.C + i]?.map (·.1) := by rw [k1]; simp [chunk, getElem?_take, show i < P.C by omega, Raw.res, Function.comp_def]
      rw [getElem?_take, ite_eq_left li]
      simp only [chunk, getElem?_map, getElem?_take, show i < P.C by omega, ite_true, getElem?_drop, raw', getElem?_mapIdx, d1, d2]
      split <;> rename_i u <;> simp only [getElem?_mapIdx, b1, b2, u] <;> cases raw[k * P.C + i]? <;> simp [Raw.res]
      split <;> rfl
    · rw [getElem?_eq_none (by simp; omega), getElem?_eq_none (by rw [length_map]; omega)]
  · obtain ⟨k, a⟩ := getElem?_of_mem m
    obtain ⟨c, ec, rfl⟩ := Option.map_eq_some_iff.1 (ce k ▸ a)
    rw [← h.win c (mem_of_getElem? ec)]; split <;> rfl
  · have k := h.item y m
    subst hp; refine ⟨k.1, fun s => ?_, k.3, k.4, k.5⟩
    cases own; exact k.2 s
    exact (ha rfl).elim (· ▸ k.2 s) fun u => absurd (u y m) (by simp [s])
  · subst hp; cases own
    · exact h.tau.imp_right (·.imp_right fun u y m => by obtain ⟨z, mz, t⟩ := mem_map.1 (e1 ▸ mem_map_of_mem (f := fun y : Item W => y.1) m); exact (congrArg Act.sp t).symm.trans (u z mz))
    · exact .inl rfl
theorem front_perm {b} (l) : front b l ~ l := by unfold front; split; exact (perm_cons_erase (by simp_all)).symm; rfl
/-- Plan answers whenever draft does (draft_some: balanced, in range, live inputs) -/
theorem plan_some (hP : P.Ok) {low live r} (h : (draft o P live (fun a => r.ks o au vr a.2) x (X.req o au r) r.z [] none r.lane).isSome = true) :
    (X.plan o P Au low live au vr x r).isSome = true := by
  obtain ⟨d0, e0⟩ := Option.isSome_iff_exists.1 h
  have s := (front_perm (b := r.at0 o vr) _).trans (shuffle_perm (o := o) (d := d0))
  rw [(draft_close (Au := Au) (low := low) hP e0).1, Nat.add_assoc] at s
  obtain ⟨d, e⟩ := Option.isSome_iff_exists.1 (draft_perm (wired_ins s) h)
  obtain ⟨l, c⟩ := draft_close (Au := Au) (low := low) hP e
  have g : (wired (X.req o au r) (front (r.at0 o vr) (d0.shuffle o))).2 ~ range d.acts.length := by rw [l, (wired_ins s).length_eq, Nat.add_assoc]; exact wired_ord s
  obtain ⟨p, c'⟩ := Option.isSome_iff_exists.1 (close_some (o := o) (Au := Au) (low := low) (ord := (wired (X.req o au r) (front (r.at0 o vr) (d0.shuffle o))).2) (d := X.fill o P au vr r d) hP (Nat.pos_of_ne_zero fun z => by
    have z : d.hd.n.toNat = 0 := z
    simpa [Draft.close, z, Par.cells, Nat.div_eq_of_lt (Nat.sub_lt hP.C.1 Nat.one_pos), chunks, mkCells] using c _ g) (by simpa [fill] using g))
  have e : draft o P live (fun a => r.ks o au vr a.2) x (wired (X.req o au r) (front (r.at0 o vr) (d0.shuffle o))).1 r.z [] none r.lane = some d := e
  simp only [plan, e0, e, c', id, Option.bind_eq_bind, Option.bind_some]; rfl
variable (o P X au vr x) in
/-- the coin key of Plan's second draft -/
def planCk (live : W → Bool) (r : Ask W) : W := let ks (a : Acct) := r.ks o au vr a.2
  ((draft o P live ks x (X.req o au r) r.z [] none r.lane).map fun d => bCk o P ks x (wired (X.req o au r) (front (r.at0 o vr) (d.shuffle o))).1 r.z [] r.lane).getD au
/-- BUILT. With the given layout and inputs under au, Plan's output (any memo of fewer than 65536 words) is built for a request with the same inputs, values, cap and context.
    The theorem does not cover a baton with no shielded input (Built puts such a range under a one-time key). -/
theorem plan_built (hP : P.Ok) (ow : P.own = false) {low live r p} (h : X.plan o P Au low live au vr x r = some p)
    (hi : ∀ y ∈ r.ins, y.2.pk = y.1.pk o P ∧ y.1.au = au) (hv : rg → ∀ y ∈ r.ins, y.2.v ≤ P.MAX)
    (ne : r.ins ≠ [] ∨ r.2.any (fun y => (X.go o au vr y au).x != 0) = false) {m : List W} (lm : m.length < 65536) :
    ∃ outs chg all f, Built o P Au (fun a => r.ks o au vr a.2) (fun i => (r.ks o au vr i).nk) x { X.req o au r with outs, chg, memo := m } (planCk o P X au vr x live r)
      (p.withMemo m) all f rg ∧ r.ext.till < 2 ^ 32 ∧ (r.at0 o vr = true → ∀ y ∈ r.ins.head?, p.q.first = some y.2) ∧
      ∃ ps : Nat → W, p.q.acts false ~ X.innN o P au vr (ps 0) 8 (ps 0) r.chg :: (r.2.zipIdx 1).map (fun y => X.note o (X.go o au vr y.1 (ps y.2))) ∧
        (⟨f.1, au, f.2.1, 0⟩ : Note W) = ((r.2.zipIdx 1).find? fun y => (X.go o au vr y.1 au).x != 0).elim (X.innN o P au vr (ps 0) 10 au 0) fun y =>
          let g := X.go o au vr y.1 (ps y.2); bat o g.l (X.cm o g) g.x au 0 := by
  obtain ⟨d0, a0, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨d, a, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨p0, c, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  have pm := wired_ins ((front_perm (b := r.at0 o vr) _).trans ((draft_close (Au := Au) (low := low) hP a0).1 ▸ shuffle_perm (o := o) (d := d0)))
  have k0 : (r.ks o au vr 0).au = au := by
    unfold Ask.ks; cases u : r.ins[0]? with
    | none => rfl
    | some y => exact (hi y (mem_of_getElem? u)).2
  have ki : ∀ y ∈ (X.req o au r).ins, (r.ks o au vr y.1.2, y.2) ∈ r.ins := forall_mem_map.2 fun y u => by
    rw [Ask.ks, mem_zipIdx_iff_getElem?.1 u]; exact fst_mem_of_mem_zipIdx u
  have D := draft_ok (nk := fun i => (r.ks o au vr i).nk) (rg := rg) hP a (fun y u => have := hi _ (ki y (pm.mem_iff.1 u)); ⟨this.1, this.2.trans k0.symm, rfl⟩)
    fun g y u => hv g _ (ki y (pm.mem_iff.1 u))
  have B := (Drafted.close (d := X.fill o P au vr r d) hP ⟨asked (As := d.hd.As) ow D.toAsked fill_er rfl (.inl rfl), fill_ok D.ok, D.au⟩ c).shut
  have nz : (wired (X.req o au r) (front (r.at0 o vr) (d0.shuffle o))).1.ins = [] → r.2.any (fun y => (X.go o au vr y au).x != 0) = false := fun u =>
    ne.resolve_left fun v => v (by have := (u ▸ pm).symm.eq_nil; simpa [req] using this)
  generalize r.2.any (fun y => (X.go o au vr y au).x != 0) = own at nz
  have ea : (X.recoin o P au vr own (p0.shut o)).au = (p0.shut o).au ∧ (X.recoin o P au vr own (p0.shut o)).q.tau = (p0.shut o).q.tau := by
    cases own; exact ⟨rfl, rfl⟩
    exact B.au.elim (fun u => ⟨(u.2.2.trans k0).symm, u.2.1.symm⟩) fun u => nomatch nz u.1
  obtain ⟨l', e, e1, ok⟩ := recoin_ok (X := X) (au := au) (vr := vr) (own := own) hP B.ok (fun u => .inl (by subst u; exact ea.1.symm)) rfl
  rw [planCk, a0, Option.map_some, Option.getD_some, ← draft_ck a]
  refine ⟨_, _, l', _, (Built.perm (p := X.recoin o P au vr own (p0.shut o)) (q := { X.req o au r with outs := (l'.filter (!·.1.sp)).map fun y => (y.1.nt.pk, y.1.nt.v.toNat, d.ck), chg := (X.fill o P au vr r d).chg }) pm
    ⟨asked ow B.toAsked e rfl (.inl ea.1), ok, by rw [ea.1, ea.2]; exact B.au⟩).withMemo m _ lm, ?_, fun th y hy => ?_, fun i => ((d.outs[i]?).map (·.psi)).getD au, ?_, by
      simp only [Draft.fee, fill, Option.getD_some]; cases find? _ _ <;> rfl⟩
  · rw [draft_eq] at a0; split at a0; swap; cases a0
    next g => simp only [bGuard, Bool.and_eq_true, decide_eq_true_eq] at g; exact g.1.2
  · obtain ⟨u, pv, a1, a2⟩ := ok.has (ok.cells_pos hP).1
    obtain ⟨ins, ei⟩ := head?_eq_some_iff.1 hy
    have z : 0 ∈ d0.shuffle o := shuffle_perm.symm.subset (mem_range.2 ((draft_close (Au := Au) (low := low) hP a0).1 ▸ by simp [req, ei]; omega))
    rw [SReq.first, head?_eq_getElem?, a1, Option.bind_some, (ok.cell 0 u pv a1 a2).acts, ← chunk_map, e1, ok.lo]
    rw [draft_eq] at a; split at a; swap; cases a
    obtain ⟨gr, _, rfl⟩ := Option.map_eq_some_iff.1 a
    obtain ⟨n, en⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hP.C.1)
    simp [chunk, en, Draft.all, front, th, z, wired, req, ei, fill, bDraft, bSp, Raw.res, Option.filter]
  have t (l : List (Item W)) : (l.filter (·.1.sp == false)).map (·.1.nt) = ((l.map (·.1)).filter (!·.sp)).map (·.nt) := by simp [filter_map, Function.comp_def]
  rw [ok.acts hP, t, e1, filter_map, map_map]
  refine ((((close_ok hP (fill_ok D.ok) c).2.2.1.filter _).map _).trans (.of_eq (fill_ok D.ok).outs.symm)).trans (.of_eq ?_)
  have n : r.ins.length = (wired (X.req o au r) (front (r.at0 o vr) (d0.shuffle o))).1.ins.length := by simpa [req] using pm.length_eq.symm
  have eo : (wired (X.req o au r) (front (r.at0 o vr) (d0.shuffle o))).1.outs = (X.req o au r).outs := rfl
  rw [draft_eq] at a; split at a; swap; cases a
  obtain ⟨gr, _, rfl⟩ := Option.map_eq_some_iff.1 a
  clear ok B D c t e e1 ea
  generalize bCk o P _ x _ r.z [] r.lane = ck
  generalize (wired (X.req o au r) (front (r.at0 o vr) (d0.shuffle o))).1 = w at n eo
  simp only [fill, bDraft, Draft.outs, bO, bFold, ow, eo, n, req, map_nil, append_nil, zipIdx_append, map_append, Nat.zero_add, filterMap_append, mapIdx_eq_zipIdx_map, zipIdx_map, map_map,
    filterMap_map, Function.comp_def, Prod.map, bSp, bOu, Option.map_some, Option.bind_some, Bool.false_and, Bool.false_eq_true, ite_true, ite_false, Bool.true_or,
    filterMap_none, nil_append, Option.isSome_none, Bool.or_self, filterMap_eq_map', length_map, length_zipIdx, id]
  refine ext_getElem? fun i => ?_
  cases i with
  | zero => simp [innN]
  | succ i =>
    simp only [getElem?_map, getElem?_zipIdx, getElem?_cons_succ, Option.map_map]
    cases u : r.2[i]? <;> simp [u, Nat.add_comm 1, note, go, GoF.v]
end LedgerRules.ChainCircuits.FeePay
#print axioms LedgerRules.ChainCircuits.FeePay.plan_built
