import Game.CappedInstructionSteps
/-! Give, Block, calls; one weight bounds the plays of both sides -/
namespace PrivacyGame.PrimeOpaque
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
      fun ⟨l, a, b⟩ => ⟨l, a, b.mono gr⟩, fun l m => (I.val l m).imp fun _ g => ⟨g.1.mono gr, g.2⟩, I.box, hc⟩
theorem PubOk.grow (k : PubOk C A W) {C' : Pub G} {gv : List (Nat × Opn × Nat)} {nb : Bool → _}
    (hp : C'.toHist = C.toHist) (hn : ∀ d, (C'.K d).notes = (C.K d).notes ++ nb d ∧ (C'.K d).pays = (C.K d).pays ∧
      (C'.K d).vers = (C.K d).vers) (ho : ∀ x, Hd.Old C x → Hd.Old C' x) (hb : ∀ d, ∀ y ∈ nb d, Hd.Old C' y.1)
    (hs : ∀ u ∈ C'.landed, ∃ p, C.pays.lookup u = some p ∧ ∀ d, (p d).ins ⊆ (C'.K d).spent)
    (gn : (gv.map fun x => (x.2.1.N.pk, x.2.1.N.rcm, x.2.2)).Nodup) : PubOk C' { A with gv := gv } W := by
  refine ⟨hp ▸ k.adm, hp ▸ fun u p m d => (hn d).2.1 ▸ k.pays u p m d,
    fun d => (hn d).2.1 ▸ fun u p a x i => ?_, fun d y m => let ⟨p, g⟩ := k.vr d y ((hn d).2.2 ▸ m)
      ⟨p, (hn d).2.1 ▸ g.1, rest_app (hn d).1 (k.bk d _ _ g.1) ▸ g.2⟩,
    fun d => (hn d).1 ▸ List.forall_mem_append.2 ⟨fun y m => ho _ (k.dom d y m), hb d⟩, hp ▸ hs, gn,
    hp ▸ k.ups, hp ▸ k.ok⟩
  obtain ⟨y, g⟩ := Option.isSome_iff_exists.1 (k.bk d u p a x i); rw [(hn d).1, look_app g]; rfl
theorem step_give (k : PubOk C A W) (a x) : StepOk N P ω C A W t κ (.give a x) := fun ih => by
  obtain ⟨c, g2⟩ := ask_det (P := P) (ω := ω) k .cm [x.N.rcm, x.N.pk, x.N.v, x.N.ψ]
  simp only [stepT]
  refine Sim.bind (Sim.ask (fun σ n I F => ⟨g2 σ n I F, I.hear _⟩) ?_)
  split
  swap; exact step_same k rfl (ih _)
  rename_i hc
  obtain ⟨rfl, -, -, nw⟩ := hc
  generalize born C.L c x.lo = b
  have k' : PubOk (after P C (.give x.N.pk x) (.took x.N.v b)) { A with gv := A.gv ++ [(C.t, x, c)] } W :=
    k.grow rfl (fun _ => ⟨rfl, rfl, rfl⟩) (fun y => old_tick)
      (fun d y m => by obtain ⟨w, -, rfl⟩ := List.mem_map.1 m; exact Nat.lt_succ_self _) k.spent
      (by rw [List.map_append, List.nodup_append]
          exact ⟨k.gn, by simp, List.forall_mem_map.2 fun y m => List.forall_mem_singleton.2 (nw y m)⟩)
  refine (ih (.took x.N.v b) _ W k').move fun σ n I F => ?_
  have I' := I.grow k (C' := after P C (.give x.N.pk x) (.took x.N.v b)) (gv := A.gv ++ [(C.t, x, c)])
    (new := ((C.K σ.s).adr.lookup (.inl x.N.pk)).toList.map fun w =>
      (.given C.t, ⟨w, (adrs (C.K σ.s) w).idxOf (.inl x.N.pk) + 1, x.N.map .w, .w c, x.lo, b⟩))
    rfl (Nat.le_succ _) rfl rfl rfl (by simp [Function.comp_def]) (List.subset_append_left ..) (fun y m => by
      obtain ⟨w, e, rfl⟩ := List.mem_map.1 m
      exact ⟨(x, c), by simp, ⟨rfl, rfl⟩, I.adr _ _ _ (adr_idx (by simpa using e)), Nat.succ_ne_zero _⟩) I.chain
  exact ⟨_, σ.D, I', rfl, fun b u g => I'.enter k' F rfl _ _ _ _ _ _ _ g⟩

theorem lands_of {b r p} (m : r ∈ A.ups) (h : holds P b r.2) (a : C.pays.lookup r.1.u = some p) :
    r.1.u ∈ C.landed ++ (lands P C A b).map (·.1) := by
  by_cases c : r.1.u ∈ C.landed; exact List.mem_append_left _ c
  obtain ⟨i, e⟩ := Option.isSome_iff_exists.1 (show (A.ups.find? fun x => x.1.u = r.1.u && holds P b x.2).isSome from
    List.find?_isSome.2 ⟨r, m, by simp [h]⟩)
  exact List.mem_append_right _ (List.mem_map.2 ⟨(_, i.1.f), List.mem_filterMap.2 ⟨r.1.u, (List.mem_insertionSort _).2
    (List.mem_filter.2 ⟨List.mem_map.2 ⟨_, look_mem a, rfl⟩, by simpa using c⟩), by rw [e]; rfl⟩, rfl⟩)
theorem mem_vals {m v i me ℓ f wd w} (a : w ∈ vals [body m v i me ℓ f wd]) : ∃ κ : Key, κ.Ok m ∧ w = wd κ := by
  simp only [vals, body, List.flatMap_singleton, List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_range,
    List.not_mem_nil, or_false] at a
  rcases a with e | ⟨_, ⟨q, lt, rfl⟩, e | e⟩
  exacts [⟨.chg, trivial, e⟩, ⟨.tg q _, lt, e⟩, ⟨.tg q _, lt, e⟩]
theorem step_block (k : PubOk C A W) (b) : StepOk N P ω C A W t κ (.block b) := fun ih => by
  simp only [stepT]
  split
  swap; exact step_same k rfl (ih _)
  rename_i hc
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
  refine Sim.detB (a := ()) (fun σ n I F => DetOf.needAll fun y m => I.hid k F (List.mem_filter.1 m).1
    (of_decide_eq_true (List.mem_filter.1 m).2)) ?_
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
    exact zi_aux (fun o : Nat × Bool × (Nat ⊕ Nat) × Nat => o.2.1)
      (fun o => ((C.K σ.s).adr.lookup o.2.2.1).map fun _ => Hd.slot x.1 o.1) _
  · simp only [madeT, List.mem_flatMap, List.mem_cons, List.mem_filterMap, List.mem_filter, Option.map_eq_some_iff,
      Option.mem_toList] at m
    obtain ⟨x, -, p, a, e, c, rfl | ⟨⟨⟨j, _, o⟩, i⟩, ⟨m, rfl⟩, w, -, rfl⟩⟩ := m
    exacts [⟨e, c, _, rfl⟩, ⟨e, i, o, ⟨c, p, a, List.mem_zipIdx_iff_getElem?.1 m⟩, rfl⟩]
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
  | .hear .., _ => fun ih => step_same k rfl (ih _) | .give a x, _ => step_give k a x | .block b, _ => step_block k b
theorem sim_call (k : PubOk C A W) {K : Bool → Hon U → Nat × Multiset Obj → Play Tag} (c)
    (ih : ∀ r, SimAt N ω C (fun s h => K s h r) (Inv P C { A with B := r.2 } W)) :
    SimAt N ω C (fun s h => callT P C.L A.B c (K s h)) (Inv P C A W) := by
  cases c with
  | ask c => obtain ⟨v, g⟩ := ask_det k c.1 c.2; exact .ask (fun σ n i F => ⟨g σ n i F, i.hear v⟩) (ih (v, A.B))
  | step w D =>
    refine (asks k D [] fun vs => (ih _).weak fun σ n ⟨I, i⟩ _ => ⟨I.1, I.2, I.3, I.4, I.5, I.6, ?_, I.8⟩).weak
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
  have j : ∀ {β}, J (C.add P.E q) β → P.d = 0 ∨ J (lagged P C q) β → J (PrimeOpaque.add P { C with forms := F } q) β := fun a b =>
    b.elim (fun e => J_mono (H' := C.add P.E q) ⟨List.prefix_rfl, fun y m => by
      obtain ⟨z, -, c, rfl⟩ := g y m; rw [form_eq e]; exact c.1, fun _ => id⟩ a)
      (J_mono ⟨List.prefix_rfl, fun y m => let ⟨z, c, d, e⟩ := g y m
        List.mem_map.2 ⟨z, List.mem_filter.2 ⟨c, decide_eq_true d⟩, e⟩, fun _ => id⟩)
  have al' := al
  simp only [Pub.allows, X, Pub.P, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at al
  obtain ⟨⟨⟨a, b⟩, c, d⟩, e⟩ := al
  simp only [PrimeOpaque.allows, PLag, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨a.2, c, ?_⟩, ?_⟩ <;> cases q <;> simp only [Lag, decide_eq_true_eq] at b d e ⊢
  · exact d
  · exact perm_of (C := C) al'
  · exact ⟨e.1, or_iff_not_imp_left.2 fun n => j (e.2.resolve_left n) (b.imp_right (·.resolve_left n))⟩
  · exact e
  · exact j e.2 (b.imp_right And.left)
theorem sim_game (hE : 0 < P.E) : ∀ (a : Adv G) {F} {C : Pub G} {A W}, PubOk { C with forms := F } A W → Gh P F C.forms C.K →
    SimAt N ω { C with forms := F } (fun s h => gameT P s (t s) a F C h A) (Inv P { C with forms := F } A W)
  | .out b, _, _, _, _, k, _ => .ret b (k.adm.imp fun _ a => ⟨a, a.keeps⟩)
  | .call c a, _, _, _, _, k, g => sim_call k c fun _ => sim_game hE (a _) ⟨k.1, k.2, k.3, k.4, k.5, k.6, k.7, k.8, k.9⟩ g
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
  obtain ⟨u, w, h⟩ := sim_game (N := N) (ω := ω) (t := t) hE a (F := []) (C := .init) (W := []) (A := ⟨[], [], [], 0, []⟩)
    ⟨adm_ex (β := fun _ => id) ⟨nofun, nofun, nofun, nofun⟩, nofun, nofun, nofun, nofun, nofun, .nil, nofun, nofun⟩ nofun
  exact ⟨_, u, w, fun s b n F => h b ⟨s, [], ⟨[], [], []⟩, [], []⟩ n
    ⟨⟨rfl, rfl, nofun, nofun, nofun, nofun, nofun, nofun⟩, nofun, rfl, nofun, nofun, nofun, nofun, nofun⟩ F⟩
end PrivacyGame.PrimeOpaque
