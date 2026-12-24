import Game.LoggedStepBundles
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
    (hc : ∀ Y ∈ C'.L.flatten, ∀ v ∈ Y.words, v ∈ σ.ans ∨ ∃ y, (y, Y) ∈ a.ups ∧ y.u ∈ C'.landed) :
    Inv P E C' { a with gv := gv } W { σ with h := { σ.h with notes := σ.h.notes ++ new } } := by
  have gr : Grow σ.h { σ.h with notes := σ.h.notes ++ new } := ⟨id, look_app⟩
  have ad : adrs (C'.K σ.s) = adrs (C.K σ.s) := by funext w; simp only [adrs, ha]
  have l := I.link
  refine ⟨hp ▸ ⟨l.keys, l.len, l.ent, fun u p b => ?_, hq ▸ l.pk, fun x m => (l.z x m).imp_left (·.trans_le ht)⟩,
    hp ▸ List.forall_mem_append.2 ⟨fun y m => (I.nts y m).mono gr id hg (fun _ => id) fun _ => id,
      fun y m => (hs y m).mono gr id (fun _ => id) (fun _ => id) fun _ => id⟩,
    by simp only [hn, List.map_append, I.dom, hd], ad ▸ I.adr, fun z m => (I.src z m).imp (by simp only [Coin, ad]; exact id)
      fun ⟨l, b, c⟩ => ⟨l, b, c.mono gr⟩, hp ▸ fun l m => (I.val l m).imp (.mono gr id fun _ => id)
      (.imp fun _ g => ⟨g.1.mono gr, g.2⟩), I.box, hc⟩
  rw [hq] at b
  exact (l.pend u p b).imp (fun g c => g ((planned_app hn (k.bk _ _ (look_mem b)).2).1 c)) fun g e c =>
    ⟨(g e c).1.imp fun _ _ ⟨z, d, f⟩ => ⟨z, look_app d, f⟩, (g e c).2,
      (g e c).3.trans (by rw [rest_app hn (k.bk _ _ (look_mem b)).2]), (g e c).4⟩
theorem PubOk.grow (k : PubOk P E C a W) {C' : Pub G} {gv} {nb : Bool → _} (hp : C'.toHist = C.toHist)
    (hn : ∀ d, (C'.K d).notes = (C.K d).notes ++ nb d ∧ (C'.K d).pays = (C.K d).pays ∧ (C'.K d).vers = (C.K d).vers)
    (hs : ∀ u ∈ C'.landed, ∃ p, C.pays.lookup u = some p ∧ ∀ d, (p d).ins ⊆ (C'.K d).spent)
    (gn : (gv.map (·.2)).Nodup) : PubOk P E C' { a with gv := gv } W := by
  refine ⟨by rw [hist, hp]; exact k.adm, hp ▸ fun x m d => (hn d).2.1 ▸ k.pays x m d, fun d => (hn d).2.1 ▸ fun x m =>
    ⟨(k.bk d x m).1, fun y i => ?_⟩, fun d y m => (k.vers d y ((hn d).2.2 ▸ m)).imp fun p g =>
      ⟨(hn d).2.1 ▸ g.1, by rw [rest_app (hn d).1 (k.bk d _ (look_mem g.1)).2]; exact g.2⟩, hp ▸ hs, gn, hp ▸ k.ups,
    by rw [hist, hp]; exact k.ok, hp ▸ fun y m => (k.tr y m).imp_right fun g d => (hn d).2.2 ▸ g d⟩
  obtain ⟨z, g⟩ := Option.isSome_iff_exists.1 ((k.bk d x m).2 y i); rw [(hn d).1, look_app g]; rfl
theorem Inv.enter (k : PubOk P E C a W) {new h b} (I : Inv P E C a W σ) (F : σ.Fix ω tm n)
    (e : σ.h = { h with notes := h.notes ++ new }) : Det n (enter b h new) σ.h := by
  refine Det.bind (DetOf.needAll fun x m => ?_) (.pure e.symm)
  refine (Det.eqT _ _).bind (.pure ?_)
  have m := List.mem_product.1 (show (x.1, x.2) ∈ _ from m)
  have := I.key_inj k F (y := x.1) (e ▸ List.mem_append_right _ m.1) (y' := x.2) (e ▸ m.2)
  simp; tauto
theorem adr_idx {K : Book G} {b w} (e : K.adr.lookup b = some w) : (adrs K w)[(adrs K w).idxOf b]? = some b :=
  List.getElem?_idxOf (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨look_mem e, by simp⟩, rfl⟩)
theorem step_give (k : PubOk P E C a W) (v x) : StepOk E N P ω C a W t κ (.give v x) := fun ih => by
  obtain ⟨v1, g1⟩ := ask_det (P := P) (E := E) (ω := ω) (C := C) (a := a) (W := W) .own [x.rcm, x.pk]
  obtain ⟨c, g2⟩ := ask_det (P := P) (E := E) (ω := ω) (C := C) (a := a) (W := W) .cm [v1, x.ψ, x.v]
  simp only [stepT]
  refine Sim.bind (Sim.ask (fun σ n I F => ⟨g1 σ n I F, I.hear _⟩) (Sim.bind (Sim.ask
    (I' := fun σ => Inv P E C a W σ ∧ c ∈ σ.ans) (fun σ n I F => ⟨g2 σ n I F, I.hear _, .head _⟩) ?_)))
  split
  swap; exact (step_same k rfl (ih _)).weak fun _ _ I _ => I.1
  rename_i hc
  generalize C.L.findIdx _ + 1 = b
  have k' : PubOk P E (C.after E (.give v x) (.took x.v b)) { a with gv := a.gv ++ [(C.t, v, c)] } W :=
    k.grow rfl (fun _ => ⟨rfl, rfl, rfl⟩) k.spent (by
      rw [List.map_append, List.nodup_append]
      exact ⟨k.gn, by simp, fun y m z m' e => hc.2.2.2 (by cases List.mem_singleton.1 m'; cases e; exact m)⟩)
  refine (ih (.took x.v b) _ W k').move fun σ n ⟨I, m⟩ F => ?_
  have I' := I.grow k (C' := C.after E (.give v x) (.took x.v b)) (gv := a.gv ++ [(C.t, v, c)])
    (new := ((C.K σ.s).adr.lookup (.inl v)).toList.map fun w =>
      (.given C.t, ⟨w, ⟨(adrs (C.K σ.s) w).idxOf (.inl v) + 1, .w x.rcm, .w c⟩, x.map .w⟩))
    rfl (Nat.le_succ _) rfl rfl rfl (by simp [Function.comp_def]) (List.subset_append_left ..) (fun y i => by
      obtain ⟨w, e, rfl⟩ := List.mem_map.1 i
      exact ⟨v, c, by simp, rfl, m, I.adr _ _ _ (adr_idx (by simpa using e))⟩) I.chain
  exact ⟨_, σ.D, I', rfl, fun b u g => I'.enter k' F rfl _ _ _ _ _ _ _ g⟩
theorem mem_lands {b x} (m : x ∈ lands C a b) : x.1 ∉ C.landed ∧ x.1 ∈ C.pays.map (·.1) ∧
    ∃ r ∈ a.ups, r.1.u = x.1 ∧ r.1.f = x.2 ∧ r.2 ∈ b := by
  simp only [lands, List.mem_filterMap, Option.map_eq_some_iff, List.mem_insertionSort, List.mem_filter,
    decide_eq_true_eq] at m
  obtain ⟨u, ⟨d, c⟩, r, e, rfl⟩ := m
  have := List.find?_some e; simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨c, d, r, List.mem_of_find?_eq_some e, this.1, rfl, this.2⟩
theorem Int.cm_plan {h : Hon U} {s π i p y κ x t q k ψ v} (g : Int h ((Loc.key i p y κ).sym E s π) x)
    (q : Eqv n (.cm t q k ψ v) x) : ∃ e, h.plans.lookup y.u = some e ∧ e.t = t := by
  generalize hb : (Loc.key i p y κ).sym E s π = z at g
  cases g <;> try exact q.elim
  all_goals cases κ <;> cases hb; exact ⟨_, ‹_›, q.1.symm⟩
theorem perm_idx {c : List Nat} {k} (l : k < c.length) : (perm c).getD ((perm c).idxOf k) 0 = k := by
  simp [List.getD, List.getElem?_idxOf ((perm_perm c).symm.subset (List.mem_range.2 l))]
theorem Inv.new (I : Inv P E C a W σ) (k : PubOk P E C a W) {l x} (m : x ∈ newT σ.s C σ.h l) :
    Shape C.pays σ.s σ.h a.gv σ.D σ.ans x ∧ ∃ u ∈ l.map (·.1), x.1 = .rest u ∨ ∃ j, x.1 = .slot u j := by
  simp only [newT, madeT, List.mem_flatMap, Option.mem_toList, List.mem_cons, List.mem_filterMap, List.mem_filter,
    Option.map_eq_some_iff] at m
  obtain ⟨z, m, p, b, e, c, rfl | ⟨⟨⟨j, _, o⟩, i⟩, ⟨d, rfl⟩, w, -, rfl⟩⟩ := m
  · exact ⟨⟨e, z.2, c, rfl⟩, _, List.mem_map_of_mem m, .inl rfl⟩
  · have d := List.mem_zipIdx_iff_getElem?.1 d
    obtain ⟨e', c', -, -, -, f, -⟩ := I.plan k ⟨b, rfl⟩
    cases c.symm.trans c'
    refine ⟨⟨e, p, _, o, c, b, ?_, rfl⟩, _, List.mem_map_of_mem m, .inr ⟨_, rfl⟩⟩
    rw [perm_idx (by have := lt_of d; have := (k.fit b σ.s).2.2; simp only at *; omega)]; exact d
theorem step_block (k : PubOk P E C a W) (b) : StepOk E N P ω C a W t κ (.block b) := fun ih => by
  simp only [stepT]
  split
  swap; exact step_same k rfl (ih _)
  rename_i hc
  have k' : PubOk P E (C.after E (.block b) (.joined (lands C a b))) a W :=
    k.grow (gv := a.gv) rfl (fun _ => ⟨rfl, rfl, rfl⟩) (List.forall_mem_append.2 ⟨fun u m => (k.spent u m).imp fun _ g =>
      ⟨g.1, fun d => List.subset_append_of_subset_left _ (g.2 d)⟩, List.forall_mem_map.2 fun x m =>
      (look_some (mem_lands m).2.1).imp fun p g => ⟨g, fun d z i =>
        List.mem_append_right _ (List.mem_flatMap.2 ⟨x, m, by simpa [g] using i⟩)⟩⟩) k.gn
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
    ((ih (.joined (lands C a b)) a W k').move fun σ n I F => ?_)
  · obtain ⟨s, u, mu, hu⟩ := I.new k m
    obtain ⟨u', e, q, _, _, _, c, d, f, g⟩ := (I.made F s).resolve_left (by rintro ⟨g, e⟩; simp [e] at hu)
    obtain rfl : u' = u := by rcases g with ⟨g, -⟩ | ⟨_, _, _, -, -, -, g⟩ <;> simpa [g] using hu
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, d, List.mem_map, List.mem_flatMap, leaves]
    rintro ⟨v, ⟨b', h1, Y, h2, h3⟩, h4⟩
    obtain ⟨i, p, y, κ, z', l, -, i', q⟩ := I.onchain k F f h4.symm ⟨Y, List.mem_flatten.2 ⟨b', h1, h2⟩,
      List.mem_append_left _ (List.mem_append_right _ h3)⟩
    obtain ⟨e', c', j⟩ := i'.cm_plan q
    obtain ⟨z, mz, rfl⟩ := List.mem_map.1 mu
    exact (mem_lands mz).1 ((I.link.idx c' c j).1 ▸ l)
  have I' := I.grow k (C' := C.after E (.block b) (.joined (lands C a b))) (gv := a.gv) (new := newT σ.s C σ.h (lands C a b))
    rfl (Nat.le_succ _) rfl rfl rfl ?_ (fun _ => id) (fun y m => (I.new k m).1) fun Y m v mv => ?_
  · exact ⟨_, σ.D, I', rfl, fun b u g => I'.enter k' F rfl _ _ _ _ _ _ _ g⟩
  · simp only [newT, List.map_flatMap]
    refine List.flatMap_congr fun x _ => List.flatMap_congr fun p m => ?_
    obtain ⟨e, c, -⟩ := I.plan k ⟨Option.mem_toList.1 m, rfl⟩
    simp only [madeT, c, Option.toList_some, List.flatMap_singleton, Side.made, List.map_cons, List.map_filterMap,
      Option.map_map, Function.comp_def, List.cons.injEq, mkNT, true_and]
    exact zi_aux (fun o : Nat × Bool × (Nat ⊕ Nat) × Nat => o.2.1)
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
/-- X' refuses all that the six clauses refuse -/
def Covers (X' : Pub G → Query G → Bool) : Prop := ∀ (C : Pub G) q, C.allows E P.M X' q → C.allows E P.M (X P E) q
variable {X' : Pub (sig U) → Query (sig U) → Bool}
theorem sim_game (hP : P.Ok) (hX : Covers E P X') : ∀ (A : Adv G) {C a W}, PubOk P E C a W →
    SimAt P N ω C a (fun s h => gameT P E s (t s) X' A C h a) (Inv P E C a W)
  | .out b, _, _, _, k => .ret b (k.adm.imp fun _ a => ⟨a, a.keeps⟩)
  | .call (.ask c) A, _, a, _, k =>
    let ⟨v, g⟩ := ask_det c.1 c.2
    .ask (fun σ n i F => ⟨g σ n i F, i.hear v⟩) (sim_game hP hX (A (v, a.B)) k)
  | .call (.free Y g D) A, _, a, _, k => by
    refine (asks (a := a) D [] fun vs => (sim_game hP hX (A _) (a := { a with B := if Y.group g ⊆ vs then (Y, g) ::ₘ a.B else a.B })
      ⟨k.1, k.2, k.3, k.4, k.5, k.6, k.7, k.8, k.9⟩).weak fun σ n i _ => ?_).weak fun σ n i _ => ⟨i, List.nil_subset _⟩
    refine ⟨i.1.1, i.1.2, i.1.3, i.1.4, i.1.5, i.1.6, fun x m => ?_, i.1.8⟩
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
      | give v x => exact step_give k v x
      | block b => exact step_block k b
    · exact step_same (κ := fun s r => gameT P E s (t s) X' (A r.1) (C.after E q r.1) r.2.1 r.2.2) (r := .refused) k
        (by cases q <;> rfl) fun a' W' k' => sim_game hP hX (A .refused) k'
theorem one_weight (hP : P.Ok) (hX : Covers E P X') (A : Adv G) : ∃ 𝓑 u, Bal N [] 𝓑 u ∧
    ∀ s b n, Fix ω [] [] n → UB N ω b (playT P E s (t s) X' A) [] [] n (u s b []) := by
  obtain ⟨u, w, h⟩ := sim_game (N := N) (P := P) (ω := ω) (t := t) hP hX A (C := .init) (a := ⟨[], [], 0, []⟩) (W := [])
    ⟨⟨fun _ => .refl _, nofun, nofun⟩, nofun, nofun, nofun, nofun, .nil, nofun, nofun, nofun⟩
  exact ⟨_, u, w, fun s b n F => h b ⟨s, [], ⟨[], [], []⟩, [], []⟩ n
    ⟨⟨rfl, rfl, fun _ _ _ e => (nomatch e.1), nofun, fun _ _ => rfl, nofun⟩, nofun, rfl, nofun, nofun, nofun, nofun, nofun⟩ F⟩
end PrivacyGame.Logged
