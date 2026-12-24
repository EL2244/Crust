import Game.RecursiveStepInstructions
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
    (hv : (C'.K σ.s).vers = (C.K σ.s).vers := by rfl) : Inv P R ET C' { A with gv := gv } W { σ with h := { σ.h with notes := σ.h.notes ++ new } } := by
  have gr : Grow C.pays C'.pays σ.h { σ.h with notes := σ.h.notes ++ new } := ⟨hp ▸ id, id, look_app⟩
  have ad : adrs (C'.K σ.s) = adrs (C.K σ.s) := by funext w; simp only [adrs, ha]
  have en : ∀ {u p e}, (C.K σ.s).pays.lookup u = some p → Ent σ.h (C.K σ.s) p e →
      Ent { σ.h with notes := σ.h.notes ++ new } (C'.K σ.s) p e := fun a g =>
    ⟨g.1.imp fun _ _ => look_app, g.2, g.3.trans (by rw [rest_app hn (k.bk _ _ _ a)])⟩
  have l := I.link
  exact ⟨hp ▸ ⟨l.1, l.2, fun u p e a b => (l.3 u p e a b).imp_left (en ((k.pays u p a).2 _).2), l.4, hb ▸ l.5,
      hb ▸ fun u p e a b => en a (l.6 u p e a b), hb ▸ fun x m => (l.z x m).imp_right (.imp fun _ g => ⟨g.1.trans_le ht, g.2⟩), l.8,
      hb ▸ hv ▸ l.9⟩,
    List.forall_mem_append.2 ⟨fun y m => (I.nts y m).mono gr hg fun _ => id,
      fun y m => (hs y m).mono gr (fun _ => id) fun _ => id⟩,
    by simp only [hn, List.map_append, I.dom, hd], ad ▸ I.adr, fun z m => (I.src z m).imp (by simp only [Coin, ad]; exact id)
      fun ⟨l, a, b⟩ => ⟨l, a, b.mono gr⟩, fun l m => (I.val l m).imp fun _ g => ⟨g.1.mono gr, g.2⟩, I.msk, I.box, hc⟩
theorem PubOk.grow (k : PubOk P C A W) {C' : Pub G} {gv : List (Nat × Note Nat)} {nb : Bool → _}
    (hp : C'.toHist = C.toHist) (hn : ∀ d, (C'.K d).notes = (C.K d).notes ++ nb d ∧ (C'.K d).pays = (C.K d).pays ∧
      (C'.K d).vers = (C.K d).vers) (ho : ∀ x, Hd.Old C x → Hd.Old C' x) (hb : ∀ d, ∀ y ∈ nb d, Hd.Old C' y.1)
    (hs : ∀ u ∈ C'.landed, ∃ p, C.pays.lookup u = some p ∧ ∀ d, (p d).ins ⊆ (C'.K d).spent)
    (gn : (gv.map fun x => (x.2.pk, x.2.rcm, x.2.ψ)).Nodup) : PubOk P C' { A with gv := gv } W := by
  refine ⟨hp ▸ k.adm, hp ▸ fun u p m => (k.pays u p m).imp_right fun g d => (hn d).2.1 ▸ g d,
    fun d => (hn d).2.1 ▸ fun u p a x i => ?_, fun d y m => let ⟨p, g⟩ := k.vr d y ((hn d).2.2 ▸ m)
      ⟨p, (hn d).2.1 ▸ g.1, rest_app (hn d).1 (k.bk d _ _ g.1) ▸ g.2⟩,
    fun d => (hn d).1 ▸ List.forall_mem_append.2 ⟨fun y m => ho _ (k.dom d y m), hb d⟩, hp ▸ hs, gn,
    hp ▸ k.ups, hp ▸ k.ok, k.rc⟩
  obtain ⟨y, g⟩ := Option.isSome_iff_exists.1 (k.bk d u p a x i); rw [(hn d).1, look_app g]; rfl
theorem step_give (k : PubOk P C A W) (a x) : StepOk N P S R rs ω C A W t κ rq (.give a x) := fun ih => by
  obtain ⟨v1, g1⟩ := ask_det (S := S) (rs := rs) (ω := ω) (R := R) k .own [x.rcm, x.pk]
  obtain ⟨c, g2⟩ := ask_det (S := S) (rs := rs) (ω := ω) (R := R) k .cm [v1, x.ψ, x.v]
  simp only [stepT]
  refine Sim.bind (Sim.ask (fun σ n I F => ⟨g1 σ n I F, I.hear _⟩) (Sim.bind (Sim.ask (fun σ n I F =>
    ⟨g2 σ n I F, I.hear _⟩) ?_)))
  split
  swap; exact step_same k rfl (ih _)
  rename_i hc
  obtain ⟨rfl, -, -, nw⟩ := hc
  generalize born _ _ - _ = b
  have k' : PubOk P (C.after P.E (.give x.pk x) (.took x.v b)) { A with gv := A.gv ++ [(C.t, x)] } W :=
    k.grow rfl (fun _ => ⟨rfl, rfl, rfl⟩) (fun y => old_tick)
      (fun d y m => by obtain ⟨w, -, rfl⟩ := List.mem_map.1 m; exact Nat.lt_succ_self _) k.spent
      (by rw [List.map_append, List.nodup_append]
          exact ⟨k.gn, by simp, List.forall_mem_map.2 fun y m => List.forall_mem_singleton.2 (nw y m)⟩)
  refine (ih (.took x.v b) _ W k').move fun σ n I F => ?_
  have I' := I.grow k (C' := C.after P.E (.give x.pk x) (.took x.v b)) (gv := A.gv ++ [(C.t, x)])
    (new := ((C.K σ.s).adr.lookup (.inl x.pk)).toList.map fun w =>
      (.given C.t, ⟨w, (adrs (C.K σ.s) w).idxOf (.inl x.pk) + 1, x.map .w⟩))
    rfl (Nat.le_succ _) rfl rfl rfl (by simp [Function.comp_def]) (List.subset_append_left ..) (fun y m => by
      obtain ⟨w, e, rfl⟩ := List.mem_map.1 m
      exact ⟨x, by simp, rfl, I.adr _ _ _ (adr_idx (by simpa using e)), Nat.succ_ne_zero _⟩) I.chain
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
    (decide (Valid P (Hω ω) (· ∈ B.v) (· ∈ B.s) ch ∧ N6 ch ∧ R.node ch ((forms ch).map (·.2.eff.tx (Hω ω))))) := by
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
    rfl (Nat.le_succ _) rfl rfl rfl ?_ (fun _ => id) (fun y m => (md σ I y m).choose_spec.2.1) fun Y m v mv => ?_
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
    obtain ⟨r, mr, h, i, p, κ, a, w⟩ := I.held hP k F m (ru.2.2.1 _ f).1 (fun j hj => (n5 _ f j hj).1) mv o
    exact ⟨i, p, r.1, κ, lands_of mr h.1 a, w⟩
end PrivacyGame.Recursive
