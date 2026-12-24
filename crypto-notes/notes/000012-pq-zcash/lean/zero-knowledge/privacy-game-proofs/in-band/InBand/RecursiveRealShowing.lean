import InBand.RecursiveRealBooks
import InBand.RecursiveServedShape
/-! Showing names, forms and openings; seen and unseen instructions, Build, Hear -/
namespace PrivacyGame.Recursive
open PrunedLedger Hide
set_option synthInstance.maxSize 4000
variable {U : Nat} {P : Params} {S : PrunedLedger.Scheme Nat} {R : Pubr} {ω : K Tag Nat → Nat} {s t : Bool}
  {C : Pub (sig U)} {h : Hon U} {σ : Priv (sig U)}
local notation "G" => sig U
local notation "ET" => envT (U := U) S (rsOf ω U)
local notation "ER" => envR (U := U) S ω
local notation "EV" => Tm.ev ω
variable {K : Book (sig U)} {ps : List (Nat × (Bool → Side (sig U)))} {fs : List Frm} {L : Chain} {ld : List Nat} {τ : Nat}
  {a : Aux} {V : View U}
local notation "RI" => RInv P S R ω s
local notation "SC" => scheme (U := U) P S R
theorem RInv.tock (I : RI K ps fs L ld τ h a V) {K' τ'} (g : τ ≤ τ' := by first | exact le_rfl | exact Nat.le_succ _)
    (e1 : K'.adr = K.adr := by first | rfl | exact List.append_nil _) (e2 : K'.notes = K.notes := by rfl)
    (e3 : K'.pays = K.pays := by first | rfl | exact List.append_nil _)
    (e4 : K'.vers = K.vers := by first | rfl | exact List.append_nil _) : RI K' ps fs L ld τ' h a V := I.tick e1 e2 e3 e4 g
theorem look_nd {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {x} (d : (l.map (·.1)).Nodup) (m : x ∈ l) :
    l.lookup x.1 = some x.2 := by
  obtain ⟨y, e⟩ := look_some (List.mem_map_of_mem (f := (·.1)) m)
  rw [e, List.inj_on_of_nodup_map d m (look_mem e) rfl]
theorem Srv.dec {adr p} {e : Entry U T} (v : Srv P S ω adr p e) (d) : Srv P S ω adr p { e with dec := d } :=
  ⟨v.ok, v.q, v.ins, v.outs, v.rm⟩
theorem den_name : ∀ (l : List (Nat × (Bool → Side G))) {ps h}, RI K ps fs L ld τ h a V → (l.map (·.1)).Nodup →
    (∀ x ∈ l, ps.lookup x.1 = none ∧ K.pays.lookup x.1 = some (x.2 s) ∧ (x.2 false).common = (x.2 s).common ∧
      (h.pend.lookup x.1).isSome) →
    DenS ω t (nameT s t ET l h) fun h' => RI K (ps ++ l) fs L ld τ h' a V ∧ h'.pend = h.pend
  | [], _, _, I, _, _ => .of (.pure rfl) ⟨by rwa [List.append_nil], rfl⟩
  | x :: l, ps, h, I, nd, g => by
    obtain ⟨g1, g2, g3, g4⟩ := g x (.head _)
    obtain ⟨e, c⟩ := Option.isSome_iff_exists.1 g4
    have v := ((I.pend _ _ g2).2.2 e c).1
    refine .got c (.den (.dec _) (.den (Den.each _ _ fun _ _ => .dec _) ?_))
    generalize hd : decT _ _ = d
    have eo : EOk P S ω { e with dec := d } := by
      refine ⟨⟨fun i hi => ?_, ?_⟩, v.ok⟩
      · have hi : i < (sl (x.2 s)).length := by rw [(sl_perm _).length_eq, List.length_range, ← v.len]; exact hi
        have : (sl (x.2 s))[i] < (x.2 false).slots.length :=
          (Prod.mk.inj g3).1 ▸ List.mem_range.1 ((sl_perm _).subset (List.getElem_mem hi))
        rw [← hd]; refine (decT_coin ..).trans ?_
        rw [if_neg (by omega), ← homω.coin]; simp [hi, this, (sl_nd _).idxOf_getElem]; rfl
      · rw [← hd]; refine (decT_coin ..).trans ?_; rw [← homω.coin]; rfl
    have nd := List.nodup_cons.1 nd
    refine (den_name l (ps := ps ++ [x]) (h := { h with plans := h.plans ++ [(x.1, { e with dec := d })] })
      ⟨I.wal, I.w1, I.w2, I.box, I.took, I.nts, I.adr, I.adr0, I.nd, I.pend, fun u p b => ?_, fun u b => ?_, I.u1, I.u2, I.u3,
        I.a1, I.a2, I.gvn, I.rules, I.tb⟩ nd.2 fun z m => (g z (.tail _ m)).imp_left fun b => ?_).imp
      fun _ b => ⟨by simpa using b.1, b.2⟩
    · rcases look_cases b with b | ⟨-, b⟩
      · obtain ⟨b, c, e, d, f, g, k⟩ := I.live _ _ b; exact ⟨b, c, e, d, f, look_app g, k⟩
      · obtain ⟨rfl, rfl⟩ := look_one b; exact ⟨g2, g3, e, d, c, look_new (I.live0 _ g1), eo⟩
    · have c : u ≠ x.1 := fun c => by rw [c, look_new g1] at b; cases b
      rw [look_ne c] at b ⊢; exact I.live0 _ b
    · rwa [look_ne fun c => nd.1 (List.mem_map.2 ⟨z, m, c⟩)]
variable (P S ω) in
def fU (pd : List (Nat × Entry U T)) (ℓ an : Nat) (y : Frm) : Form × Box :=
  (pd.lookup y.u).elim (⟨⟨0, 0, 0, [], [], []⟩, 0, 0, [], 0, 0⟩, ⟨[], []⟩) fun e => upR P S ω (e.ev ω) y ℓ an
variable (S ω) in
def oU (K : Book G) (pd : List (Nat × Entry U T)) (u : Nat) : List (Nat × (Nat × Nat) × Opn) :=
  (K.pays.lookup u).toList.flatMap fun p => (pd.lookup u).toList.flatMap fun e => openR u p (opsR S ω u (e.ev ω))
theorem mb_sum (B : Box) : ∀ ys : List (Form × Box),
    (ys.map (mb ·.2)).sum + mb B = mb ⟨ys.flatMap (·.2.v) ++ B.v, ys.flatMap (·.2.s) ++ B.s⟩
  | [] => zero_add _
  | y :: ys => by rw [List.map_cons, List.sum_cons, add_assoc, mb_sum B ys]; simp [mb]
theorem f2_eq {α β} {f : α → β} {l l'} (g : List.Forall₂ (fun a b => b = f a) l l') : l' = l.map f := by
  induction g <;> simp_all
theorem f2_perm {α β} {f : α → List β} {l l'} (g : List.Forall₂ (fun a b => List.Perm b (f a)) l l') :
    l'.flatten.Perm (l.flatMap f) := by
  induction g with
  | nil => exact .nil
  | cons a _ ih => exact a.append ih
theorem RInv.add_look (I : RI K C.pays fs L ld τ h a V) {q} (hK : K.pays = (C.pre s q).pays) {u p}
    (e : (C.add P.E q).pays.lookup u = some p) : K.pays.lookup u = some (p s) := by
  rcases look_cases e with e | ⟨-, e⟩
  exacts [(I.live _ _ e).1, hK ▸ (mem_news (look_mem e)).2.2 s]
theorem reveal_no (I : RI K C.pays fs L ld τ h a V) {q ℓ vs out tst y} (hK : K.pays = (C.pre s q).pays) (hp : C.P P.E q)
    (m : y ∈ C.vers false q) (n : h.pend.lookup y.u = none) : revealT P R s t ET C q ℓ vs out tst h a = pure (.fail, h, a) := by
  obtain ⟨p, b, -⟩ := of_decide_eq_true (Bool.and_eq_true_iff.1 hp).1 y m
  exact if_neg fun c => by simpa [n] using (I.pend _ _ (I.add_look hK b)).1.1 (c y m p b)
theorem reveal_yes (hP : P.Ok) (I : RI K C.pays fs C.L ld τ h a V) {q ℓ vs out tst} (hK : K.pays = (C.pre s q).pays) (hp : C.P P.E q)
    (n : ∀ y ∈ C.vers false q, (h.pend.lookup y.u).isSome)
    (hv : ∀ y ∈ vs, y.u ∈ (C.vers false q).map (·.u) ∧ ∃ x ∈ V.ups, x.1.form P.E = y) :
    let F := fU P S ω h.pend ℓ (anchor P (Hω ω) ((fullChain P C.L).take ℓ))
    DenS ω t (revealT P R s t ET C q ℓ vs out tst h a) fun r => tst (vs.map fun y => (F y).1) ∧
      r.1 = .sent [] (out (vs.map fun y => (F y).1)) (((C.vers false q).map (·.u)).flatMap (oU S ω K h.pend) : List _) false ∧
      RI K (C.add P.E q).pays (fs ++ vs) C.L ld τ r.2.1 r.2.2 { V with box := (vs.map fun y => mb (F y).2).sum + V.box } := by
  intro F
  have hp := of_decide_eq_true (Bool.and_eq_true_iff.1 hp).1
  rw [revealT, if_pos (by exact fun y m p b => (I.pend _ _ (I.add_look hK b)).1.2 (n y m))]
  refine (den_name _ I (news_nodup C q) fun x m => ?_).bind ?_
  · obtain ⟨b, c, d⟩ := mem_news m
    obtain ⟨y, my, e⟩ := List.mem_map.1 b
    obtain ⟨p, f, g⟩ := hp y my
    have : (C.pays ++ C.news q).lookup x.1 = some x.2 := by simp [List.lookup_append, c, look_nd (news_nodup C q) m]
    rw [← e] at this; cases this.symm.trans f
    exact ⟨c, hK ▸ d s, by cases s; exacts [rfl, g], e ▸ n y my⟩
  rintro h' ⟨J, e⟩
  have lv : ∀ u ∈ (C.vers false q).map (·.u), ∃ p e0 e1, (C.add P.E q).pays.lookup u = some p ∧ K.pays.lookup u = some (p s) ∧
      (p false).common = (p s).common ∧ h.pend.lookup u = some e0 ∧ h'.plans.lookup u = some e1 ∧ e1.ev ω = e0.ev ω ∧
      Srv P S ω V.adr (p s) e1 ∧ EOk P S ω e1 := List.forall_mem_map.2 fun y m => by
    obtain ⟨p, f, -⟩ := hp y m
    obtain ⟨b, c, e0, d, g, k, o⟩ := J.live _ _ f
    exact ⟨p, e0, _, f, b, c, e ▸ g, k, rfl, ((J.pend _ _ b).2.2 _ g).1.dec d, o⟩
  refine (DenS.each (Q := fun y b => b = F y) _ fun y m => ?_).bind fun ys hy => (DenS.need _).bind fun _ ht =>
    (DenS.each (Q := fun u b => List.Perm b (oU S ω K h.pend u)) _ fun u m => ?_).bind fun os ho => .of (.pure rfl) ?_
  · obtain ⟨p, e0, e1, b, -, c, d, f, g, v, o⟩ := lv _ (hv y m).1
    simp only [F, fU, d, Option.elim, ← g]; exact den_show hP b f v o c
  · obtain ⟨p, e0, e1, b, k, c, d, f, g, v, o⟩ := lv _ m
    simp only [oU, k, d, Option.toList_some, List.flatMap_singleton, ← g]; exact den_open b f v o c
  cases f2_eq hy
  refine ⟨by rwa [List.map_map] at ht, by rw [List.map_map]; exact congrArg (Ans.sent _ _ · _) (Quot.sound (f2_perm ho)), J.wal, J.w1, J.w2,
    by rw [← mb_sum, List.map_map, J.box]; rfl, J.took, J.nts, J.adr, J.adr0, J.nd, J.pend, J.live, J.live0, J.u1, J.u2, J.u3,
    List.forall_mem_append.2 ⟨fun r m => (J.a1 r m).imp_left (List.mem_append_left _), ?_⟩,
    List.forall_mem_append.2 ⟨fun y m => (J.a2 y m).imp_left fun ⟨Y, b⟩ => ⟨Y, List.mem_append_left _ b⟩, fun y m =>
      ⟨⟨_, List.mem_append_right _ (by rw [List.map_map, zip_map]; exact List.mem_map_of_mem m)⟩, (hv y m).2⟩⟩, J.gvn, J.rules, J.tb⟩
  rw [List.map_map, zip_map]
  refine List.forall_mem_map.2 fun y m => ⟨List.mem_append_right _ m, ?_⟩
  obtain ⟨p, e0, e1, -, -, -, d, -⟩ := lv _ (hv y m).1
  exact ⟨e0, ℓ, e ▸ d, by simp only [F, fU, d, Function.comp]; rfl⟩
variable (P S R ω s) in
abbrev RC (C : Pub G) := RInv P S R ω s (C.K s) C.pays C.forms C.L C.landed C.t
variable (P S R ω s C σ) in
def Done (q : Query G) (r : Ans G × Hon U × Aux) : Prop := (answer P.E SC ω s C σ q).1 = r.1 ∧
  RC P S R ω s (C.after P.E q r.1) r.2.1 r.2.2 (view (answer P.E SC ω s C σ q).2)
variable {rq : Nat → Option (List (Nat × Nat))}
local notation "RS" q:max => DenS ω t (stepT P R s t ET rq C h a q) (Done P S R ω s C σ q)
theorem ver_common {i : Bool → Ins G} (c : (i false).common = (i true).common) (d) : (i false).ver τ = (i d).ver τ := by
  cases d; rfl
  cases a : i false <;> cases b : i true <;> simp_all [Ins.common, Ins.ver]
theorem den_addr {en} (w) : DenS ω t (execT P R s t ET en C h (.addr w)) fun h' => h' = h ∧
    ∀ k ∈ List.range ((adrs (C.K s) w).length + 1), pkv S ω w k ≠ pkv S ω w ((adrs (C.K s) w).length + 1) := by
  refine (DenS.needAll (fun k => !decide (pkv S ω w k = pkv S ω w ((adrs (C.K s) w).length + 1))) fun k _ => ?_).bind
    fun _ g => .of (.pure rfl) ⟨rfl, fun k m => by simpa using g k m⟩
  exact (Den.eqT _ _).bind (.pure (by simp only [tm, tm0, payee_ev]; rfl))
theorem run_addr (I : RC P S R ω s C h a (view σ)) (w) :
    (σ.run SC ω C [w] (SC).addr).1 = some (adr (pkv S ω w ((adrs (C.K s) w).length + 1)) (name U ω 1 w (name U ω 0 C.t 0 % 8))) ∧
    view (σ.run SC ω C [w] (SC).addr).2 =
      { view σ with cur := fun w' => ([(w, { (view σ).cur w with n := ((view σ).cur w).n + 1 })].lookup w').getD ((view σ).cur w') } :=
  run_eq (l := [_]) (by simp only [scheme, List.map_cons, List.head?_cons, Option.map_some, View.held, pkv]; rw [(I.wal w).1, ← (I.wal w).2]; rfl)
theorem exec_ask (I : RC P S R ω s C h a (view σ)) {lo hi x} (ok : (C.K s).ok P.M C.L.length (.ask lo hi x)) :
    ∃ y, h.key x = some y ∧ (σ.exec SC ω s C (.ask lo hi x)).1 =
      some ⟨[(List.range' lo (hi - lo)).map fun f => (f, (y.full S ω).nf (Hω ω) f)], none⟩ ∧
      RC P S R ω s C h a (view (σ.exec SC ω s C (.ask lo hi x)).2) := by
  have ok := (of_decide_eq_true ok).2
  have rn : ∀ w z, (σ.run SC ω C [w] ((SC).ask z lo hi)).1 = ((SC).ask z lo hi ω C.t C.L [(view σ).held w] σ.box).1 ∧
      RC P S R ω s C h a (view (σ.run SC ω C [w] ((SC).ask z lo hi)).2) := fun w z => by
    obtain ⟨e1, e2⟩ := run_eq (P := P) (S := S) (R := R) (ω := ω) (C := C) (σ := σ) (ws := [w]) (m := (SC).ask z lo hi) rfl
    have : ∀ r w', let c := (([w].zip [{ (view σ).cur w with reqs := r }]).lookup w').getD ((view σ).cur w')
        c.a = ((view σ).cur w').a ∧ c.n = ((view σ).cur w').n ∧ c.plans = ((view σ).cur w').plans := fun r w' => by
      by_cases c : w' = w
      · simp [c]
      · rw [look_none.2 (by simpa using c)]; exact ⟨rfl, rfl, rfl⟩
    exact ⟨e1, e2 ▸ ⟨fun w' => ⟨(this _ w').1.trans (I.wal w').1, (this _ w').2.1.trans (I.wal w').2⟩,
      fun u p b => (congrArg _ (this _ _).2.2).trans (I.w1 u p b), fun u b => ⟨(I.w2 u b).1, fun w' =>
        (congrArg _ (this _ _).2.2).trans ((I.w2 u b).2 w')⟩, I.box, I.took, I.nts, I.adr, I.adr0, I.nd, I.pend, I.live,
      I.live0, I.u1, I.u2, I.u3, I.a1, I.a2, I.gvn, I.rules, I.tb⟩⟩
  cases x with
  | out => exact absurd rfl ok
  | decoy w d =>
    exact ⟨_, rfl, (rn w _).imp_left (·.trans (by simp only [scheme, List.head?_cons, Option.elim, View.held, (I.wal w).1]; rfl))⟩
  | note x =>
    cases c : (C.K s).notes.lookup x with
    | none => simp [Book.who, Book.owners, c] at ok
    | some z =>
      obtain ⟨y, b, e, -, -, k⟩ := I.look c
      refine ⟨y, b, ?_⟩
      obtain ⟨z', a1, -, a2, a3⟩ := I.tlook b
      simp only [Priv.exec, Priv.alg, show σ.took.lookup x = _ from a1, Option.map_some, Option.elim, Book.who,
        Book.owners, List.filterMap_cons, c, ← e, List.filterMap_nil]
      exact (rn _ _).imp_left (·.trans (by
        simp only [scheme, List.head?_cons, Option.elim, View.held, (I.wal _).1, Sum.elim_inl, I.idx k a2,
          show σ.box.2.res _ = _ from a3]; rfl))
theorem add_nil {q} (e : C.vers false q = []) : (C.add P.E q).pays = C.pays ∧ (C.add P.E q).forms = C.forms := by
  simp only [Pub.add, Pub.news, e]; exact ⟨by simp, by split <;> simp⟩
theorem seen_quiet {i β x} (I : RC P S R ω s C h a V) (e : C.vers false (.seen i β) = [])
    (e1 : (C.pre s (.seen i β)).adr = (C.K s).adr) (e2 : (C.pre s (.seen i β)).pays = (C.K s).pays)
    (e3 : (C.pre s (.seen i β)).vers = (C.K s).vers) : RC P S R ω s (C.after P.E (.seen i β) (.sent x none 0 false)) h a V := by
  have := add_nil (P := P) e
  simp only [RC, Pub.after, Pub.book, this]; exact I.tick (by exact e1) (by rfl) (by exact e2) (by exact e3) (Nat.le_succ _)
theorem seen_ver (hP : P.Ok) {i β y} (hp : C.P P.E (.seen i β)) (e0 : C.vers false (.seen i β) = [y])
    (ea : answer P.E SC ω s C σ (.seen i β) = (σ.exec SC ω s C (i s)).2.show SC (C.pre s (.seen i β)) (some y)
      ((σ.exec SC ω s C (i s)).1.map (·, false))) (r : Ran P S R ω s C σ a (i s) y h) :
    DenS ω t (revealT P R s t ET C (.seen i β) (P.L + 1 + y.r) ((C.vers false (.seen i β)).map (·.form P.E))
      (·.head?.map .inl) (fun _ => true) h a) (Done P S R ω s C σ (.seen i β)) := by
  obtain ⟨r1, r2, I, r4⟩ := r
  cases c : h.pend.lookup y.u with
  | none =>
    rw [reveal_no I rfl hp (e0 ▸ .head _) c]
    simp only [c, Option.map_none] at r1
    exact .of (.pure rfl) ⟨by rw [ea, r1]; rfl, by rw [ea, r1]; exact (r4 c).tock⟩
  | some e =>
    simp only [c, Option.map_some, Option.toList_some, List.map_singleton] at r1 I
    refine (reveal_yes hP I rfl hp (by simp only [e0, List.forall_mem_singleton, c]; rfl) (by simp [e0, Ver.form])).imp ?_
    rintro ⟨_, r⟩ ⟨-, rfl, J⟩
    have c' : h.pend.lookup (y.form P.E).u = some e := c
    simp only [e0, List.map_singleton, fU, c', Option.elim, List.sum_singleton] at J ⊢
    refine ⟨by rw [ea, r1]; simp only [Priv.show, Option.map_some, opened, oU, c, List.flatMap_singleton,
      Option.toList_some, List.zip_cons_cons, List.zip_nil_right]; rfl, ?_⟩
    rw [ea, r1]
    simp only [RC, Pub.after, Pub.book, Pub.add, e0, Priv.show, Option.map_some, r2]
    exact J.tock
theorem rstep_seen (hP : P.Ok) (hS : S.Correct) (I : RC P S R ω s C h a (view σ)) {i β}
    (al : C.allows P.E P.M (X P R) (.seen i β)) : RS (.seen i β) := by
  simp only [Pub.allows, Bool.and_eq_true, decide_eq_true_eq, X, Xs, Xr] at al
  obtain ⟨⟨⟨x, -, -, rm⟩, hp⟩, ok, -⟩ := al
  have e0 : C.vers false (.seen i β) = ((i s).ver C.t).toList :=
    congrArg Option.toList (ver_common (of_decide_eq_true (Bool.and_eq_true_iff.1 hp).2) s)
  have ok := ok s; have x := x s; have rm := rm s
  simp only [stepT]
  cases hi : i s <;> rw [hi] at ok x e0 rm
  · rename_i w
    refine (den_addr w).bind ?_
    rintro _ ⟨rfl, g⟩
    obtain ⟨e1, e2⟩ := run_addr I w
    refine .den (.shw _) (.den (.shw _) (.den (.shw _) ((DenS.need _).bind fun _ nw => .of (.pure rfl)
      ⟨by simp only [answer, hi, Prod.map, e1, tm, tm0, payee_ev]; rfl, ?_⟩)))
    simp only [answer, hi, Prod.map, id, e2, RC, Pub.after, Pub.book, tm, tm0, payee_ev] at nw ⊢
    exact (I.addAdr (τ' := C.t) (r := .inl (adr _ (name U ω 1 w (name U ω 0 C.t 0 % 8)))) g (fun _ _ => id) (fun _ => ⟨_, rfl, pk_adr .., _, Nat.mod_lt _ (by omega), ek_adr ..⟩)
      (by rintro _ ⟨⟩; rw [pk_adr]; exact of_decide_eq_true nw) fun _ _ => id).tock
  · rename_i w
    obtain ⟨e1, e2⟩ := run_ro (P := P) (S := S) (R := R) (ω := ω) (C := C) (σ := σ) (ws := [w]) (m := (SC).wake) rfl
    refine .den (.pure rfl) (.of (.pure rfl) ⟨by simp only [answer, hi]; rfl, ?_⟩)
    have : view (answer P.E SC ω s C σ (.seen i β)).2 = view σ := by
      simp only [answer, hi]; refine Eq.trans ?_ e2; simp [Priv.show, Priv.exec, Priv.alg, e1, Book.who, view]
    rw [this]; exact seen_quiet I e0 (by simp [Pub.pre, hi, Book.add]) (by simp [Pub.pre, hi, Book.add]) (by simp [Pub.pre, hi, Book.add, Ins.ver])
  · refine (exec_pay hP hS I ok (fun j => x _ rfl j (by revert j; decide)) (of_decide_eq_true rm)).bind fun _ r => ?_
    have := seen_ver (t := t) hP hp e0 (by simp only [answer, hi]; rfl) (hi ▸ r)
    exact this
  · refine (exec_redo hP hS I ok fun z m => x z m 2 (by decide)).bind fun _ r => ?_
    have := seen_ver (t := t) hP hp e0 (by simp only [answer, hi]; rfl) (hi ▸ r)
    exact this
  · obtain ⟨y, b, e1, e2⟩ := exec_ask I ok
    refine .den (.pure rfl) (.got b (.den (Den.each _ _ fun _ _ => .shw _) (.of (.pure rfl)
      ⟨by simp only [answer, hi, e1, zip_map, nf_ev]; rfl, ?_⟩)))
    have : view (answer P.E SC ω s C σ (.seen i β)).2 = view (σ.exec SC ω s C (i s)).2 := by
      simp only [answer, hi]; simp [Priv.show, e1, view]
    rw [this, hi]; exact seen_quiet e2 e0 (by simp [Pub.pre, hi, Book.add]) (by simp [Pub.pre, hi, Book.add]) (by simp [Pub.pre, hi, Book.add, Ins.ver])
theorem serve_ro (ws) : ∀ (l : List (List (Nat × Nat))) (σ : Priv G), view (l.foldl (fun σ z =>
    let a := σ.run SC ω C [] ((SC).serve z); a.1.elim a.2 fun y => (a.2.run SC ω C ws ((SC).hear C.t y)).2) σ) = view σ
  | [], _ => rfl
  | z :: l, σ => (serve_ro ws l _).trans ((run_ro rfl).2.trans (run_ro (ws := []) (m := (SC).serve z) rfl).2)
theorem unseen_ver {i y} (ea : answer P.E SC ω s C σ (.unseen s i) = (.sent ((σ.exec SC ω s C i).1.elim [] (·.reqs)) none 0 false,
      { (σ.exec SC ω s C i).2 with ups := σ.ups ++ ((σ.exec SC ω s C i).1.bind (·.made)).toList.map (y, ·) }))
    (r : Ran P S R ω s C σ a i y h) : Done P S R ω s C σ (.unseen s i) (.sent [] none 0 false, h, a) := by
  obtain ⟨r1, -, I, -⟩ := r
  simp only [Done, ea, r1, RC, Pub.after, Pub.book, Function.update_self]
  cases c : h.pend.lookup y.u <;> rw [c] at I <;> exact ⟨rfl, I⟩
theorem rstep_unseen (hP : P.Ok) (hS : S.Correct) (I : RC P S R ω s C h a (view σ)) {d i}
    (al : C.allows P.E P.M (X P R) (.unseen d i)) : RS (.unseen d i) := by
  simp only [Pub.allows, Bool.and_eq_true, decide_eq_true_eq, X, Xs, Xr] at al
  obtain ⟨⟨⟨x, -, -, rm⟩, -⟩, ok⟩ := al
  simp only [stepT]
  split
  swap
  · rename_i c
    refine .den (.pure rfl) (.of (.pure rfl) ?_)
    simp only [Done, answer, ne_eq, c, not_false_eq_true, if_true, RC, Pub.after, Pub.book, Function.update_of_ne (Ne.symm c)]
    exact ⟨trivial, I.tock⟩
  subst d
  cases i with
  | addr w =>
    refine (den_addr w).bind ?_
    rintro _ ⟨rfl, g⟩
    obtain ⟨e1, e2⟩ := run_addr I w
    refine .of (.pure rfl) ⟨by simp [answer], ?_⟩
    have : view (answer P.E SC ω s C σ (.unseen s (.addr w))).2 = { view (σ.run SC ω C [w] (SC).addr).2 with
        adr := σ.adr ++ [(C.t, adr (pkv S ω w ((adrs (C.K s) w).length + 1)) (name U ω 1 w (name U ω 0 C.t 0 % 8)))] } := by
      simp [answer, e1, view]
    simp only [this, e2, RC, Pub.after, Pub.book, Function.update_self]
    exact (I.addAdr g (fun r x => by cases r; exacts [id, look_app]) (fun c => ⟨_, look_new (I.adr0 _ c), pk_adr .., _, Nat.mod_lt _ (by omega), ek_adr ..⟩) nofun
      fun x c b => (look_ne fun e => c (congrArg _ e)).trans b).tock
  | pay =>
    exact (exec_pay hP hS I ok (fun j => x _ rfl j (by revert j; decide)) (of_decide_eq_true rm)).bind fun _ r =>
      .of (.pure rfl) (unseen_ver (by simp [answer, Ins.ver]) r)
  | redo =>
    exact (exec_redo hP hS I ok fun z m => x z m 2 (by decide)).bind fun _ r =>
      .of (.pure rfl) (unseen_ver (by simp [answer, Ins.ver]) r)
  | wake w =>
    refine .den (.pure rfl) (.of (.pure rfl) ⟨by simp [answer, Ins.ver], ?_⟩)
    simp only [answer, ne_eq, not_true_eq_false, if_false, Ins.ver, serve_ro, RC, Pub.after, Pub.book, Function.update_self]
    erw [(run_ro (ws := [w]) (m := (SC).wake) rfl).2]
    exact I.tock
  | ask =>
    refine .den (.pure rfl) (.of (.pure rfl) ⟨by simp [answer, Ins.ver], ?_⟩)
    simp only [answer, ne_eq, not_true_eq_false, if_false, Ins.ver, serve_ro, RC, Pub.after, Pub.book, Function.update_self]
    erw [serve_ro]
    exact (exec_ask I ok).choose_spec.2.2.tock
theorem rstep_hear (I : RC P S R ω s C h a (view σ)) (x y)
    (hr : ((((C.K s).seen.lookup x).getD []).head?.bind fun w => ((view σ).cur w).reqs.lookup x) = rq x) : RS (.hear x y) := by
  obtain ⟨e1, e2⟩ := run_ro (P := P) (S := S) (R := R) (ω := ω) (C := C) (σ := σ) (ws := ((C.K s).seen.lookup x).getD [])
    (m := (SC).hear x y) rfl
  refine .den (Den.each (f := fun c : Call => (Play.ask c.1 c.2 : M Nat)) (·.val (Hω ω)) _ fun _ _ _ => rfl)
    (.of (.pure rfl) ⟨by simp only [answer, e1, Priv.show, ← hr, List.head?_map, Option.bind_map]; simp [opened]; rfl, ?_⟩)
  have : view (answer P.E SC ω s C σ (.hear x y)).2 = view σ := by
    refine Eq.trans ?_ e2; simp [answer, Priv.show, e1, view]
  rw [this]; exact I.tock
theorem mapM_none {α β} {f : α → Option β} {x} : ∀ {l : List α}, x ∈ l → f x = none → l.mapM f = none
  | y :: l, m, e => by
    rcases List.mem_cons.1 m with rfl | m
    · simp [List.mapM_cons, e]
    · simp [List.mapM_cons, mapM_none m e]
theorem sum_perm {α β γ} (f : α → γ) (g : β → γ) : ∀ l : List (α ⊕ β),
    (l.map (·.elim f g)).Perm ((l.filterMap (·.getLeft?)).map f ++ (l.filterMap (·.getRight?)).map g)
  | [] => .nil
  | .inl _ :: l => (sum_perm f g l).cons _
  | .inr _ :: l => ((sum_perm f g l).cons _).trans List.perm_middle.symm
theorem find_all {vs : List Ver} : ∀ x : List (Form ⊕ Nat), (∀ z ∈ x.filterMap (·.getRight?), ∃ w,
      vs.find? (·.s = z) = some w.1 ∧ σ.ups.find? (·.1.s = z) = some w) → ∃ l, x.mapM σ.find = some l ∧
    l.filterMap (·.getLeft?) = x.filterMap (·.getLeft?) ∧ l.filterMap (·.getRight?) ⊆ σ.ups ∧
    (l.filterMap (·.getRight?)).map (·.1) = x.filterMap fun z => z.getRight?.bind fun s => vs.find? (·.s = s)
  | [], _ => ⟨[], rfl, rfl, nofun, rfl⟩
  | .inl y :: x, g => by
    obtain ⟨l, a, b, c, d⟩ := find_all x g
    exact ⟨.inl y :: l, by simp [List.mapM_cons, a, Priv.find], congrArg (y :: ·) b, c, d⟩
  | .inr z :: x, g => by
    obtain ⟨l, a, b, c, d⟩ := find_all x fun z m => g z (.tail _ m)
    obtain ⟨w, e1, e2⟩ := g z (.head _)
    exact ⟨.inr w :: l, by simp only [List.mapM_cons, a, Priv.find, Sum.elim_inr, e2]; rfl, b,
      List.cons_subset.2 ⟨List.mem_of_find?_eq_some e2, c⟩, by simp only [List.filterMap_cons, Sum.getRight?_inr, Option.bind_some, e1, ← d]; rfl⟩
variable (P S ω K h) in
/-- the word that a label stands for -/
def val : Sym U → Nat
  | .lab (.note x, f) => (h.notes.lookup x).elim 0 fun y => (tm P ET (y.nf f)).ev ω
  | .lab (.out u j, b) => ((K.pays.lookup u).bind fun p => (h.pend.lookup u).map fun e =>
      let i := (p.outs.map (·.1)).idxOf j; let y := e.q.outs.getD i (.w 0, 0)
      (tm P ET (if b = 1 then .pad { e with dec := EV } i else .cm { e with dec := EV } (some i) y.1 y.2)).ev ω).getD 0
  | .chg u f => (fU P S ω h.pend 0 0 ⟨u, 0, f⟩).1.cms
  | _ => 0
theorem words_val (hP : P.Ok) (I : RI K ps fs L ld τ h a V) {H : Hist G} {ℓ an} {vs : List Frm} (g : ∀ y ∈ vs,
    (h.pend.lookup y.u).isSome ∧ ∃ p, H.pays.lookup y.u = some p ∧ K.pays.lookup y.u = some (p s) ∧
      (p false).common = (p s).common) :
    (words (vs.map fun y => (fU P S ω h.pend ℓ an y).1)).Perm ((labels s H vs).map (val P S ω h K)) := by
  simp only [words, labels, List.flatMap_map, List.map_flatMap]
  refine .flatMap_left _ fun y m => ?_
  obtain ⟨c, p, b, d, f⟩ := g y m
  obtain ⟨e, c⟩ := Option.isSome_iff_exists.1 c
  obtain ⟨v, i, -⟩ := (I.pend _ _ d).2.2 e c
  have eo : EOk P S ω { e with dec := EV } := ⟨⟨fun i _ => homω.coin .., homω.coin ..⟩, v.ok⟩
  simp only [b, Option.toList_some, List.flatMap_singleton, List.map_append, List.map_flatMap, List.map_cons, List.map_nil,
    val, fU, c, Option.elim, (Prod.mk.inj f).1]
  refine .append_right _ ?_
  have o : (((Entry.ord ET { e with dec := EV }).map (·.2)).map ((sl (p s)).getD · 0)).Perm (List.range (p s).slots.length) := by
    refine ((show List.Perm _ (List.range (sl (p s)).length) from ?_).map _).trans (by rw [map_getD]; exact sl_perm _)
    rw [(sl_perm _).length_eq, List.length_range, ← v.len]
    exact ((List.perm_insertionSort _ _).map Prod.snd).trans (by simp [List.range_eq_range', Req.n])
  refine (List.Perm.of_eq ?_).trans (o.flatMap_right _)
  rw [← map_getD ((Entry.ord ET { e with dec := EV }).map (·.2)), List.length_map, ord_len, List.map_map, List.flatMap_map]
  show List.flatMap _ ((Entry.ev ω { e with dec := EV }).pairs P ER y.e) = _
  rw [pairs_ev hP eo _ y.f, List.flatMap_map]
  refine List.flatMap_congr fun q m => ?_
  show _ = [val P S ω h K (.lab (lab ((p s).name y.u ((sl (p s)).getD (actAt ET { e with dec := EV } q) 0)) y.e 0)),
    val P S ω h K (.lab (lab ((p s).name y.u ((sl (p s)).getD (actAt ET { e with dec := EV } q) 0)) y.e 1))]
  rcases ord_cases (E := ET) { e with dec := EV } (List.mem_range.1 m) with ⟨k, x, r, g⟩ | ⟨k, x, r, g⟩
  · obtain ⟨z, d1, d2⟩ := (f2_get i).2 r
    simp only [actAt_eq g, rid_in g, Side.name, sl_in d1, lab, Thing.isOut, val, d2]; rfl
  · obtain ⟨o, d1, -⟩ := (f2_get v.outs).2 r
    have ix : ((p s).outs.map (·.1)).idxOf o.1 = k := by
      obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 d1
      have := (List.nodup_append.1 (sl_nd (p s))).2.1.idxOf_getElem (i := k) (by simpa using l)
      rwa [List.getElem_map] at this
    simp only [actAt_eq g, rid_out g, v.ins, sl_out d1, (out_name (List.mem_of_getElem? d1)).1]
    simp only [lab, Thing.isOut, val, d, c, Option.bind_some, Option.map_some, ix, List.getD, show e.q.outs[k]? = _ from r]; rfl
theorem den_cms (hP : P.Ok) (I : RI K C.pays fs L ld τ h a V) {u} (m : u ∈ C.pays.map (·.1)) :
    DenS ω t (cmsT P s t ET C.toHist h u) fun ms => ∀ y ℓ an, y.u = u → ms ⊆ (fU P S ω h.pend ℓ an y).1.shows := by
  obtain ⟨p, b⟩ := look_some m
  obtain ⟨c, -, e, d, f, g, eo⟩ := I.live _ _ b
  have v := ((I.pend _ _ c).2.2 e f).1.dec d
  refine .got b (.got g (.of (Den.each _ _ fun _ _ => .shw _) ?_))
  rintro y ℓ an rfl _ m
  simp only [opens, List.mem_map, List.mem_filterMap, Option.map_eq_some_iff, List.mem_range, ← v.len] at m
  obtain ⟨_, ⟨q, l, o, k, rfl⟩, rfl⟩ := m
  simp only [fU, f, Option.elim]
  show _ ∈ List.flatMap _ ((Entry.ev ω { e with dec := d }).pairs P ER y.e)
  rw [pairs_ev hP eo _ y.f, List.flatMap_map]
  refine List.mem_flatMap.2 ⟨q, List.mem_range.2 l, ?_⟩
  rcases ord_cases (E := ET) { e with dec := d } l with ⟨j, x, r, g⟩ | ⟨j, x, r, g⟩
  · rw [actAt_eq g, Side.opn, sl_in (List.getElem?_eq_getElem (v.ins ▸ (List.getElem?_eq_some_iff.1 r).1))] at k; cases k
  · simp only [rid_out g]; exact .head _
theorem den_eff (I : RI K C.pays fs L ld τ h a V) {y : Frm} {ℓ an} (m : y.u ∈ C.pays.map (·.1)) :
    DenS ω t (effT P s t ET C.toHist h y) (· = (blank (fU P S ω h.pend ℓ an y).1, (fU P S ω h.pend ℓ an y).1.eff.tx (Hω ω))) := by
  obtain ⟨p, b⟩ := look_some m
  obtain ⟨c, k, e, d, f, g, eo⟩ := I.live _ _ b
  have v := ((I.pend _ _ c).2.2 e f).1.dec d
  obtain ⟨cs, dc, hc, -⟩ := den_cells (u := y.u) v k
  refine .got b (.got g (.den (Den.each _ _ fun _ _ => .shw _) (.den dc (.den (.shw _) (.of (.pure rfl) ?_)))))
  clear dc
  simp only [Side.common, Prod.mk.injEq] at k
  have : (fU P S ω h.pend ℓ an y).1 = formR P S ω (Entry.ev ω { e with dec := d }) y ℓ := by simp only [fU, f]; rfl
  rw [txT, homω.h, ev_w, this, formR, ← eo.eff]
  generalize ({ e with dec := d } : Entry U T) = e at v hc
  have : ({ (formOf P (p false) y 0 fun _ => 0).eff with memo := srt cs, A := ((List.range (((p false).slots.length + P.C - 1) / P.C)).map
      fun j => (tm P ET (.A e j)).ev ω) } : Eff Nat) = { (e.eff P ET).map EV with memo := srt cs } := by
    simp only [formOf, Entry.eff, Entry.plan, plan, Eff.map, Req.c, v.len, List.map_map, k]
    congr 1 <;> first | rfl | (rw [v.q]; done)
  rw [this, hc]; rfl
theorem DenOf.heldT (B ch Y) : Den ω (heldT P B ch Y)
    (decide (HeldProofs P (Hω ω) (· ∈ B.v) (· ∈ B.s) (anchor P (Hω ω) (ch.take Y.ℓ)) Y), Y.eff.tx (Hω ω)) :=
  (Den.shw _).bind ((Den.shw _).bind (.pure (by rw [ev_anchor, txT, homω.h, ev_w]; rfl)))
theorem mb_perm {A B D : Box} (a : (A.v ++ B.v).Perm D.v) (b : (A.s ++ B.s).Perm D.s) : mb A + mb B = mb D :=
  Prod.ext (Quot.sound a) (Quot.sound b)
theorem add_forms {k x β} (c : k ≠ .none) :
    (C.add P.E (.build k x β)).forms = C.forms ++ (C.vers false (.build k x β)).map (·.form P.E) := by
  cases k; exact absurd rfl c; rfl; rfl
set_option maxHeartbeats 400000 in
theorem rstep_build (hP : P.Ok) (I : RC P S R ω s C h a (view σ)) {k x β}
    (al : C.allows P.E P.M (X P R) (.build k x β)) (nm : Named P R C (.build k x β)) : RS (.build k x β) := by
  simp only [Pub.allows, Bool.and_eq_true, decide_eq_true_eq] at al
  obtain ⟨⟨xh, hp⟩, bk, -⟩ := al
  replace xh := of_decide_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 xh).2).1
  obtain ⟨p1, p2⟩ := of_decide_eq_true (Bool.and_eq_true_iff.1 hp).2
  replace p1 : ((x false).filterMap (·.getLeft?)).Perm ((x s).filterMap (·.getLeft?)) := by cases s; exacts [.refl _, p1]
  have pf : k ≠ .none → ((C.vers false (.build k x β)).map (·.form P.E)).Perm ((C.vers s (.build k x β)).map (·.form P.E)) :=
    fun c => by rw [if_neg c] at p2; cases s; exacts [.refl _, p2]
  have pu : ((C.vers false (.build k x β)).map (·.u)).Perm ((C.vers s (.build k x β)).map (·.u)) := by
    by_cases c : k = .none
    · rw [if_pos c] at p2; cases s; exacts [.refl _, p2]
    · simpa [Function.comp_def, Ver.form] using (pf c).map (·.u)
  have same : ∀ z y w, (C.K s).vers.find? (·.s = z) = some y → σ.ups.find? (·.1.s = z) = some w → w.1 = y := fun z y w e1 e2 =>
    I.u3 _ (I.u1 w (List.mem_of_find?_eq_some e2)).1 _ (List.mem_of_find?_eq_some e1) (by
      have := List.find?_some e1; have := List.find?_some e2; simp_all)
  have pre : ∀ {f : List (Bool × Nat) → Nat → List (Form × Nat) → List (List Nat) → M (Ans G × Hon U × Aux)} {zs Q}, (∀ ms, (∀ m ∈ ms.flatten, ∀ ℓ an,
      m ∈ words (((C.vers false (.build k x β)).map (·.form P.E)).map fun y => (fU P S ω h.pend ℓ an y).1)) → DenS ω t
      (f (zs.map fun Y => (decide (HeldProofs P (Hω ω) (· ∈ a.B.v) (· ∈ a.B.s) (anchor P (Hω ω) ((fullChain P C.L).take Y.ℓ)) Y),
        Y.eff.tx (Hω ω))) (anchor P (Hω ω) ((fullChain P C.L).take (top P R C.L)))
        ((((C.vers false (.build k x β)).map (·.form P.E)).filter (·.u ∈ C.pays.map (·.1))).map fun y =>
          let Y := (fU P S ω h.pend (top P R C.L) (anchor P (Hω ω) ((fullChain P C.L).take (top P R C.L))) y).1
          (blank Y, Y.eff.tx (Hω ω))) ms) Q) → DenS ω t (each (heldT P a.B (fullChain P C.L)) zs >>= fun v =>
      shw (anchorT P ((fullChain P C.L).take (top P R C.L))) >>= fun an => each (effT P s t ET C.toHist h)
        (((C.vers false (.build k x β)).map (·.form P.E)).filter (·.u ∈ C.pays.map (·.1))) >>= fun es => each (cmsT P s t ET C.toHist h)
        (((C.vers false (.build k x β)).map (·.u)).filter (· ∈ C.pays.map (·.1))) >>= f v an es) Q := fun g => by
    refine .den (Den.each _ _ fun Y _ => DenOf.heldT _ _ Y) (.den (.shw _) ((DenS.each _ fun y m =>
      den_eff I (of_decide_eq_true (List.mem_filter.1 m).2)).bind fun es he => (DenS.each _ fun u m =>
      den_cms hP I (of_decide_eq_true (List.mem_filter.1 m).2)).bind fun ms b =>
        f2_eq he ▸ ev_anchor (ω := ω) _ ▸ g ms fun m c ℓ an => ?_))
    obtain ⟨l, c, d⟩ := List.mem_flatten.1 c
    obtain ⟨i, c⟩ := List.mem_iff_getElem?.1 c
    obtain ⟨u, e, f⟩ := (f2_get b).2 c
    obtain ⟨y, e', rfl⟩ := List.mem_map.1 (List.mem_filter.1 (List.mem_of_getElem? e)).1
    exact List.mem_flatMap.2 ⟨_, List.mem_map_of_mem (List.mem_map_of_mem e'), List.mem_append_left _ (f _ ℓ an rfl d)⟩
  by_cases n : ∀ y ∈ C.vers false (.build k x β), (h.pend.lookup y.u).isSome
  swap
  · simp only [not_forall, Option.not_isSome_iff_eq_none] at n
    obtain ⟨y, m, n⟩ := n
    obtain ⟨y', m', e⟩ := List.mem_map.1 (pu.subset (List.mem_map_of_mem m))
    obtain ⟨z, mz, b⟩ := List.mem_filterMap.1 m'
    have : (x s).mapM σ.find = none := mapM_none mz (by
      cases z; cases b
      rename_i z
      cases c : σ.ups.find? (·.1.s = z) with
      | none => simp only [Priv.find, Sum.elim_inr, c]; rfl
      | some w =>
        obtain ⟨-, _, _, d, -⟩ := I.u1 w (List.mem_of_find?_eq_some c)
        rw [same z y' w b c, e, n] at d; cases d)
    have fl : DenS ω t (pure (.fail, h, a)) (Done P S R ω s C σ (.build k x β)) :=
      .of (.pure rfl) ⟨by simp only [answer, this]; rfl, by simp only [answer, this]; exact I.tock⟩
    simp only [stepT, reveal_no I rfl hp m n]
    split; exact fl
    obtain ⟨p, b, -⟩ := of_decide_eq_true (Bool.and_eq_true_iff.1 hp).1 y m
    exact pre fun ms _ => by
      rwa [if_neg fun c => by simpa [n] using (I.pend _ _ (I.add_look rfl b)).1.1 (c.1 y m p b)]
  obtain ⟨l, l1, l2, l3, l4⟩ := find_all (σ := σ) (vs := (C.K s).vers) (x s) fun z m => by
    obtain ⟨y, b⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 (show ∃ y ∈ (C.K s).vers, decide (y.s = z) by
      simpa using bk s z m))
    obtain ⟨z', mz, e⟩ := List.mem_filterMap.1 m
    obtain ⟨y0, m0, e0⟩ := List.mem_map.1 (pu.symm.subset (List.mem_map_of_mem (List.mem_filterMap.2 ⟨z', mz, by rw [e]; exact b⟩)))
    obtain ⟨mm, c⟩ := (I.u2 y (List.mem_of_find?_eq_some b)).2.2 (e0 ▸ n y0 m0)
    obtain ⟨w, d⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 (show ∃ w ∈ σ.ups, decide (w.1.s = z) from
      ⟨_, c, by have := List.find?_some b; exact this⟩))
    exact ⟨w, same z y w b d ▸ b, d⟩
  replace l4 : _ = C.vers s (.build k x β) := l4
  have op : (opened (C.K s) (l.filterMap (·.getRight?))).Perm
      (((C.vers false (.build k x β)).map (·.u)).flatMap (oU S ω (C.K s) h.pend)) := by
    refine (List.Perm.of_eq ?_).trans (pu.symm.flatMap_right _)
    rw [← l4, List.map_map, List.flatMap_map]
    refine List.flatMap_congr fun w m => ?_
    obtain ⟨-, e, an, b, c⟩ := I.u1 w (l3 m)
    simp only [oU, Function.comp, b, c, Option.toList_some, List.flatMap_singleton]; rfl
  simp only [stepT]
  split
  · subst k
    refine (reveal_yes hP I rfl hp n (vs := []) nofun).imp ?_
    rintro ⟨_, r⟩ ⟨-, rfl, J⟩
    simp only [Done, answer, l1, Option.elim, if_true]
    exact ⟨congrArg (Ans.sent _ _ · _) (Quot.sound op), by
      simp only [List.map_nil, List.sum_nil, zero_add] at J; exact J.tock⟩
  rename_i c
  refine pre fun ms hm => ?_
  replace hm := fun m b => hm m b (top P R C.L) (anchor P (Hω ω) ((fullChain P C.L).take (top P R C.L)))
  have hp' := of_decide_eq_true (Bool.and_eq_true_iff.1 hp).1
  have cm : ∀ u p, (C.add P.E (.build k x β)).pays.lookup u = some p → (p false).common = (p s).common := fun u p b => by
    rcases look_cases b with d | ⟨-, d⟩
    · exact (I.live _ _ d).2.1
    · obtain ⟨y, m, e⟩ := List.mem_map.1 (mem_news (look_mem d)).1
      obtain ⟨p', f, g⟩ := hp' y m
      cases b.symm.trans ((show y.u = u from e) ▸ f); cases s; exacts [rfl, g]
  have wv := words_val (ℓ := (top P R C.L)) (an := anchor P (Hω ω) ((fullChain P C.L).take (top P R C.L))) (H := C.add P.E (.build k x β)) hP I
    (vs := (C.vers false (.build k x β)).map (·.form P.E)) (List.forall_mem_map.2 fun y m =>
      ⟨n y m, (hp' y m).imp fun p b => ⟨b.1, I.add_look rfl b.1, by cases s; exacts [rfl, b.2]⟩⟩)
  have ry := reveal_yes (t := t) (ℓ := (top P R C.L)) (a := { a with B := ⟨((x false).filterMap (·.getLeft?)).flatMap
      (insts P (anchor P (Hω ω) ((fullChain P C.L).take (top P R C.L)))) ++ a.B.v, a.B.s⟩ }) (V := { view σ with box := mb _ })
    (out := fun ys => some (.inr (((x false).filterMap (·.getLeft?)).map ({ · with ℓ := (top P R C.L) }) ++ ys : List Form)))
    (tst := (Apart · (others k C.L ((x false).filterMap (·.getLeft?))))) hP ⟨I.wal, I.w1, I.w2, rfl, I.took, I.nts,
      I.adr, I.adr0, I.nd, I.pend, I.live, I.live0, I.u1, I.u2, I.u3, I.a1, I.a2, I.gvn, I.rules, I.tb⟩ rfl hp n
    (vs := (C.vers false (.build k x β)).map (·.form P.E)) (List.forall_mem_map.2 fun y m => ⟨List.mem_map_of_mem m, by
      have := (pf c).subset (List.mem_map_of_mem m)
      rw [← l4, List.map_map] at this
      obtain ⟨w, b, d⟩ := List.mem_map.1 this; exact ⟨w, l3 b, d⟩⟩)
  rw [List.filter_eq_self.2 (by exact List.forall_mem_map.2 fun y m => decide_eq_true (nm _ _ _ rfl s
    (fun y m p b => (I.pend _ _ (I.add_look rfl b)).1.2 (n y m)) y m)), List.map_map (l := others ..), zip_map]
  generalize hF : fU P S ω h.pend _ _ = F at hm wv ry ⊢
  have lift : ∀ w ∈ l.filterMap (·.getRight?), F (w.1.form P.E) = ({ w.2.up.1 with ℓ := (top P R C.L) },
      ⟨insts P (anchor P (Hω ω) ((fullChain P C.L).take (top P R C.L))) w.2.up.1, w.2.up.2.s⟩) := fun w m => by
    obtain ⟨-, e, an, b, c⟩ := I.u1 w (l3 m)
    have b : h.pend.lookup (w.1.form P.E).u = some e := b
    simp only [← hF, fU, b, c, Option.elim, madeR, upR, boxOf]; rfl
  have pm : ∀ {γ} (g : Form × Box → γ) (g' : Form × Box → γ), (∀ w ∈ l.filterMap (·.getRight?), g w.2.up = g' (F (w.1.form P.E))) →
      (((l.filterMap (·.getRight?)).map (·.2.up)).map g).Perm
        (((C.vers false (.build k x β)).map (·.form P.E)).map fun y => g' (F y)) := fun g g' e => by
    refine (List.Perm.of_eq ?_).trans ((pf c).symm.map _)
    rw [← l4, List.map_map, List.map_map, List.map_map]; exact List.map_congr_left e
  have m1 : (l.map (·.map id (·.2.up))).filterMap (·.getLeft?) = (x s).filterMap (·.getLeft?) := by
    rw [← l2, List.filterMap_map]; exact List.filterMap_congr fun z _ => by cases z <;> rfl
  have m2 : (l.map (·.map id (·.2.up))).filterMap (·.getRight?) = (l.filterMap (·.getRight?)).map (·.2.up) := by
    rw [List.map_filterMap, List.filterMap_map]; exact List.filterMap_congr fun z _ => by cases z <;> rfl
  have pz : (others k C.L ((x s).filterMap (·.getLeft?))).Perm (others k C.L ((x false).filterMap (·.getLeft?))) :=
    p1.symm.append_right _
  have pw : (words (((l.filterMap (·.getRight?)).map (·.2.up)).map (·.1))).Perm
      (words (((C.vers false (.build k x β)).map (·.form P.E)).map fun y => (F y).1)) := by
    simp only [words, List.flatMap_def, List.map_map (l := List.map _ _)]
    exact (pm _ (fun x => x.1.shows ++ [x.1.cms]) fun w m => by rw [lift w m]; rfl).flatten
  have eb : (SC).build k (l.map (·.map id (·.2.up))) ω C.t C.L [] σ.box = if R.build k C.L
      ((others k C.L ((x false).filterMap (·.getLeft?))).map fun Z => (Z, Z.eff.tx (Hω ω)) : List _)
      (((C.vers false (.build k x β)).map (·.form P.E)).map fun y => (blank (F y).1, (F y).1.eff.tx (Hω ω)) : List _) ∧
      (∀ Z ∈ others k C.L ((x false).filterMap (·.getLeft?)), N1 P Z ∧
        HeldProofs P (Hω ω) (· ∈ a.B.v) (· ∈ a.B.s) (anchor P (Hω ω) ((fullChain P C.L).take Z.ℓ)) Z) ∧
      Apart (((C.vers false (.build k x β)).map (·.form P.E)).map fun y => (F y).1) (others k C.L ((x false).filterMap (·.getLeft?)))
      then (some (Multiset.ofList (((x false).filterMap (·.getLeft?)).map (fun Y : Form => { Y with ℓ := (top P R C.L) }) ++
        ((C.vers false (.build k x β)).map (·.form P.E)).map fun y => (F y).1)), [],
        (((C.vers false (.build k x β)).map (·.form P.E)).map fun y => mb (F y).2).sum + mb ⟨((x false).filterMap
          (·.getLeft?)).flatMap (insts P (anchor P (Hω ω) ((fullChain P C.L).take (top P R C.L)))) ++ a.B.v, a.B.s⟩, σ.box.2)
      else (none, [], σ.box) := by
    simp only [scheme, m1, m2, show σ.box.1 = mb a.B from I.box]
    refine if_congr (and_congr ?_ (and_congr ?_ ((and_iff_left fun g => ?grid).trans ?_))) ?_ rfl
    case grid =>
      simp only [List.forall_mem_map]; intro w m
      obtain ⟨-, e, an, -, d⟩ := I.u1 w (l3 m)
      rw [d]; exact xh c g s _ (l4 ▸ List.mem_map_of_mem m)
    · rw [Multiset.coe_eq_coe.2 (pz.map _), List.map_map (l := List.map _ _),
        Multiset.coe_eq_coe.2 (pm _ (fun x => (blank x.1, x.1.eff.tx (Hω ω))) fun w m => by rw [lift w m]; rfl)]; rfl
    · simp only [pz.mem_iff]; rfl
    · simp only [Apart, pw.nodup_iff, pw.mem_iff, (show (words _).Perm (words _) from pz.flatMap_right _).mem_iff]
    · have := mb_sum ⟨((x false).filterMap (·.getLeft?)).flatMap (insts P (anchor P (Hω ω) ((fullChain P C.L).take (top P R C.L)))) ++ a.B.v, a.B.s⟩
        (((C.vers false (.build k x β)).map (·.form P.E)).map F)
      rw [List.map_map (l := List.map _ _)] at this
      refine Prod.ext (congrArg some (Quot.sound ?_)) (Prod.ext rfl (Prod.ext (Eq.trans (mb_perm ?_ ?_) this.symm) rfl))
      · rw [List.map_append, List.map_map (l := List.map _ _)]
        exact (p1.symm.map _).append (pm _ (·.1) fun w m => by rw [lift w m]; rfl)
      · simp only [List.flatMap_append, List.append_assoc]
        refine List.Perm.append ?_ ((p1.symm.flatMap_right _).append_right _)
        simp only [List.flatMap_def, List.map_map (l := List.map _ _)]
        exact (pm _ (·.2.v) fun w m => by rw [lift w m]; rfl).flatten
      · refine List.Perm.append_right _ ?_
        simp only [List.flatMap_def, List.map_map (l := List.map _ _)]
        exact (pm _ (·.2.s) fun w m => by rw [lift w m]).flatten
  simp only [List.all_map, List.all_eq_true, Function.comp, decide_eq_true_eq]
  split
  · rename_i hc
    refine ry.imp ?_
    rintro ⟨_, r⟩ ⟨ht, rfl, J⟩
    obtain ⟨e1, e2⟩ := run_ro (P := P) (S := S) (R := R) (ω := ω) (C := C) (σ := σ) (ws := []) (eb.trans (if_pos
      ⟨hc.2.2.1, fun Z m => ⟨hc.2.2.2.1 Z m, hc.2.2.2.2.1 Z m⟩, of_decide_eq_true ht⟩))
    simp only [Done, answer, l1, Option.elim, if_neg c, Prod.map, e1, id, e2]
    refine ⟨congrArg (Ans.sent _ _ · _) (Quot.sound op), ?_⟩
    simp only [RC, Pub.after, Pub.book, add_forms c]
    exact J.tock
  · rename_i hc
    obtain ⟨e1, e2⟩ := run_ro (P := P) (S := S) (R := R) (ω := ω) (C := C) (σ := σ) (ws := []) (eb.trans (if_neg fun ⟨c1, c2, c3, c4⟩ =>
      hc ⟨fun y m p b => (I.pend _ _ (I.add_look rfl b)).1.2 (n y m), ⟨(wv.nodup_iff.1 c3).of_map _, fun r m o z z1 z2 => by
        obtain ⟨Z, mz, o1, o2, -⟩ := of_decide_eq_true o
        obtain ⟨-, e, ℓ, b, d⟩ := I.a1 r m
        obtain ⟨p, f⟩ : ∃ p, (C.add P.E (.build k x β)).pays.lookup r.1.u = some p := by
          cases f : (C.add P.E (.build k x β)).pays.lookup r.1.u; simp [labels, f] at z1; exact ⟨_, rfl⟩
        have := (words_val (ℓ := ℓ) (an := 0) (H := C.add P.E (.build k x β)) (vs := [r.1]) hP I (List.forall_mem_singleton.2
          ⟨by rw [b]; rfl, p, f, I.add_look rfl f, cm _ _ f⟩)).symm.subset (List.mem_map_of_mem z1)
        refine c4 _ (wv.symm.subset (List.mem_map_of_mem z2)) (List.mem_flatMap.2 ⟨Z, mz, ?_⟩)
        simpa only [words, List.map_singleton, List.flatMap_singleton, fU, b, Option.elim, upR, ← d, Form.shows, ← o1, ← o2]
          using this⟩, c1, fun Z m => (c2 Z m).1, fun Z m => (c2 Z m).2, fun m b => c4 m (hm m b)⟩))
    refine .of (.pure rfl) ?_
    simp only [Done, answer, l1, Option.elim, if_neg c, Prod.map, e1, id, e2]
    exact ⟨trivial, I.tock⟩
end PrivacyGame.Recursive
