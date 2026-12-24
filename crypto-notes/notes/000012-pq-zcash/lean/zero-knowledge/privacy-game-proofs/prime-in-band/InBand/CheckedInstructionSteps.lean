import InBand.CheckedTestsOffBad
/-! Seen and unseen instructions, Build -/
namespace PrivacyGame.PrimeChecked
open PrunedLedger Hide
set_option linter.unusedSectionVars false
variable [Dial]
set_option synthInstance.maxSize 4000
variable {U N : Nat} {P : Par} {ω : K Tag Nat → Nat} {n : T → T}
  {C : Pub (sig U)} {A : Aux} {W : List (Loc U × Nat)} {σ : Hid (Hon U) (Id U)}
local notation "G" => sig U
variable {t : Bool → Bool} {κ : Bool → Ans (sig U) × Hon U × Aux → Play Tag}
variable (N ω P t C A W κ) in
def StepOk (q : Query G) : Prop :=
  (∀ a A' W', PubOk (after P C q a) A' W' → SimAt N ω (after P C q a) (fun s h => κ s (a, h, A'))
    (Inv P (after P C q a) A' W')) →
  SimAt N ω C (fun s h => stepT P s (t s) C.forms C h A q (κ s)) (Inv P C A W)
theorem Inv.congr {C'} (I : Inv P C A W σ) (a : C'.pays = C.pays) (b1 : (C'.K σ.s).adr = (C.K σ.s).adr)
    (b2 : (C'.K σ.s).notes = (C.K σ.s).notes) (b3 : (C'.K σ.s).pays = (C.K σ.s).pays) (c : C.t ≤ C'.t)
    (e : C'.L = C.L) (f : C'.landed = C.landed) : Inv P C' A W σ := by
  have en : ∀ {p e}, Fit σ.h (C.K σ.s) p e → Fit σ.h (C'.K σ.s) p e := fun g => ⟨g.1, g.2, by simp only [g.3, Side.rest, b2]⟩
  have ad : adrs (C'.K σ.s) = adrs (C.K σ.s) := by funext w; simp only [adrs, b1]
  have l := I.link
  exact ⟨a ▸ ⟨l.1, l.2, fun u p e a b => (l.3 u p e a b).imp_left en, l.4, b3 ▸ fun u p a c => l.5 u p a (c.of (own_eq b2.symm _)), b3 ▸ fun u p e a b => en (l.6 u p e a b),
    b3 ▸ fun x m => (l.z x m).imp_right (·.trans_le c), l.8⟩, a ▸ I.nts, b2 ▸ I.dom, ad ▸ I.adr,
    a ▸ fun z m => (I.src z m).imp_left (by simp only [ad]; exact id), a ▸ I.val, I.box, e ▸ f ▸ I.chain, a ▸ I.ex⟩
theorem old_tick {x : Hd} {H K} (o : x.Old C) : x.Old ⟨H, C.t + 1, C.L, K, C.landed⟩ := by
  cases x; exacts [Nat.lt_succ_of_lt o, o, o]
theorem PubOk.add (k : PubOk C A W) {K'} (h : ∀ d, K' d = C.K d ∨ ∃ a i, ((C.K d).ok P.M C.L.length i ∧ i.room) ∧
    K' d = (C.K d).add C.t a i) : PubOk { C with K := K', t := C.t + 1 } A W := by
  have f : ∀ d, (K' d).notes = (C.K d).notes ∧ (K' d).spent = (C.K d).spent ∧
      ∀ {u p}, (C.K d).pays.lookup u = some p → (K' d).pays.lookup u = some p := fun d => by
    rcases h d with e | ⟨a, i, -, e⟩ <;> rw [e]; exacts [⟨rfl, rfl, id⟩, ⟨rfl, rfl, look_app⟩]
  refine ⟨k.adm, fun u p a d => (k.pays u p a d).imp_right (f d).2.2, fun d => ?_, fun d => ?_,
    fun d y m => old_tick (k.dom d y ((f d).1 ▸ m)), fun u m => (k.spent u m).imp fun _ g => ⟨g.1, fun d => (f d).2.1 ▸ g.2 d⟩,
    k.gn, k.ups, k.ok, fun d => ?_, k.ex.2, fun u m p a d => (f d).1 ▸ k.ex.3 u m p a d, k.ex.4, k.ex.5⟩ <;>
    rcases h d with e | ⟨a, i, ⟨o, rm⟩, e⟩ <;> simp only [e]
  rotate_right 2
  · exact k.ex.hon d
  · have up : ∀ {x}, ((C.K d).adr.lookup x).isSome → (((C.K d).add C.t a i).adr.lookup x).isSome := fun g => by
      obtain ⟨_, g⟩ := Option.isSome_iff_exists.1 g; exact Option.isSome_iff_exists.2 ⟨_, look_app g⟩
    refine fun u p b => (look_cases b).elim (fun b => (k.ex.hon d u p b).imp_left fun g o m c => up (g o m c)) fun b => ?_
    cases i <;> try (cases b.2; done)
    obtain ⟨-, rfl⟩ := look_one b.2
    exact ⟨fun x m c => up ((of_decide_eq_true o).2.1 x m c), (of_decide_eq_true rm).2⟩
  · exact k.bk d
  · intro u p b
    refine (look_cases b).elim (k.bk d u p) fun b x m => ?_
    cases i <;> try (cases b.2; done)
    obtain ⟨-, rfl⟩ := look_one b.2
    exact Option.isSome_iff_exists.2 (((of_decide_eq_true o).2.2.1.2.2 x m).2.imp fun _ => And.left)
  · exact k.vr d
  · refine List.forall_mem_append.2 ⟨fun y m => (k.vr d y m).imp fun _ g => ⟨look_app g.1, g.2⟩, fun y m => ?_⟩
    cases i <;> try (cases m; done)
    all_goals cases List.mem_singleton.1 m; have o := of_decide_eq_true o
    · exact ⟨_, look_new (Option.isNone_iff_eq_none.1 o.1), o.2.2.2.2.1⟩
    · exact o.imp fun _ g => ⟨look_app g.1, g.2.2.2.1⟩
theorem Inv.look (I : Inv P C A W σ) {x r} (e : (C.K σ.s).notes.lookup x = some r) :
    ∃ y, σ.h.notes.lookup x = some y := look_some (I.dom ▸ List.mem_map.2 ⟨_, look_mem e, rfl⟩)
theorem Inv.addr (I : Inv P C A W σ) {K' a w D} (hK : K' σ.s = (C.K σ.s).add C.t a (.addr w)) (d : σ.D ⊆ D)
    (d' : ∀ z ∈ D, z ∈ σ.D ∨ (z.1 = .pk w ((adrs (C.K σ.s) w).length + 1) ∨ z.1 = .ek w (Dial.kx ((adrs (C.K σ.s) w).length + 1))) ∧ ∃ v, a = .inl v)
    (nw : ∀ v, a = .inl v → (.pk w ((adrs (C.K σ.s) w).length + 1), v.1) ∈ D ∧ (.ek w (Dial.kx ((adrs (C.K σ.s) w).length + 1)), v.2) ∈ D) :
    Inv P { C with K := K', t := C.t + 1 } A W { σ with D := D } := by
  have l := (I.congr (C' := { C with t := C.t + 1 }) rfl rfl rfl rfl (Nat.le_succ _) rfl rfl).link
  refine ⟨?_, fun y m => (I.nts y m).mono .rfl (fun _ => id) d, I.dom.trans (by simp only [hK]; rfl), fun w' i v e => ?_,
    fun z m => (d' z m).elim (fun m => (I.src z m).imp_left fun ⟨w', j, a, b⟩ =>
      ⟨w', j, a, b.imp fun _ b => ?_⟩) fun e => .inl ⟨_, _, e.1, e.2.imp fun _ b => ?_⟩,
    fun l m => (I.val l m).imp fun _ g => ⟨g.1, d g.2⟩, I.box, I.chain, fun x m => (I.ex.1 x m).mono .rfl d, I.ex.2⟩
  · simp only [hK, Book.add, List.append_nil]
    exact ⟨l.1, l.2, fun u p e a b => (l.3 u p e a b).imp_left fun g => ⟨g.1, g.2, g.3⟩, l.4, l.5,
      fun u p e a b => let g := l.6 u p e a b; ⟨g.1, g.2, g.3⟩, l.7, l.8⟩
  · simp only [hK, adrs_add] at e; split at e
    · rcases app_cases e with e | ⟨rfl, rfl⟩
      · exact (I.adr _ _ _ e).imp (@d _) (@d _)
      · subst w'; exact nw _ rfl
    · exact (I.adr _ _ _ (by simpa using e)).imp (@d _) (@d _)
  · simp [hK, adrs_add, b]
  · simp only [hK, adrs_add]; exact get_app b
theorem Inv.exec (I : Inv P C A W σ) (k : PubOk C A W) (F : σ.Fix ω tm n) {i b K'}
    (o : (C.K σ.s).ok P.M C.L.length i)
    (hK : K' σ.s = (C.K σ.s).add C.t (.inr C.t) i) : ∃ h', Det n (execT P σ.s b C σ.h i) h' ∧
      Inv P { C with K := K', t := C.t + 1 } A W { σ with h := h' } ∧
      ((∀ u p r f, i = .pay u p r f → ¬ Shape P (C.K σ.s) p) → h' = σ.h) := by
  have X := ctx F
  have same : (∀ w, i ≠ .addr w) → (∀ u p r f, i ≠ .pay u p r f) → Inv P { C with K := K', t := C.t + 1 } A W σ :=
    fun a c => I.congr rfl (by cases i <;> first | exact absurd rfl (a _) | simp [hK, Book.add]) (congrArg Book.notes hK :)
      (by cases i <;> first | exact absurd rfl (c _ _ _ _) | simp [hK, Book.add])
      (Nat.le_succ _) rfl rfl
  cases i with
  | wake => exact ⟨_, .pure rfl, same nofun nofun, fun _ => rfl⟩
  | ask => exact ⟨_, .pure rfl, same nofun nofun, fun _ => rfl⟩
  | addr w =>
    refine ⟨_, Det.bind (DetOf.needAll fun j m => ?_) (.pure rfl), I.addr hK (fun _ => id) (fun _ => .inl) nofun, fun _ => rfl⟩
    refine (Det.eqT _ _).bind (.pure ?_)
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]; intro e
    cases (X.eqv (x := .pk ..) (y := .pk ..) trivial trivial e).2
    simp at m
  | redo u r f =>
    refine ⟨_, ?_, same nofun nofun, fun _ => rfl⟩
    obtain ⟨p, a, w, -⟩ := of_decide_eq_true o
    simp only [execT]
    cases e : σ.h.pend.lookup u; exact .pure rfl
    exact Det.bind (I.free k F (I.link.pend _ _ _ a e) w) (.pure rfl)
  | pay u p r f =>
    obtain ⟨nw, -, w, -⟩ := of_decide_eq_true o
    have nw := Option.isNone_iff_eq_none.1 nw
    have l := I.link
    have np : σ.h.pend.lookup u = none := look_none.2 fun m => by
      obtain ⟨x, m', rfl⟩ := List.mem_map.1 m; have := (l.z x m').1; rw [nw] at this; cases this
    have en : Fit σ.h (C.K σ.s) p (entry σ.s C σ.h p (P.em p.info r) (some f)) := by
      refine ⟨f2_look _ fun x m => ?_, ⟨List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun o _ =>
        ⟨rfl, fun a e => by rw [e]; rfl⟩), List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun o _ =>
        ⟨rfl, fun a e => by rw [e]; rfl⟩), rfl⟩, rfl⟩
      obtain ⟨-, z, a, -⟩ := w.2.2 x m
      exact I.look a
    have fin : ∀ ex : List (Nat × TE U), (Shape P (C.K σ.s) p → ex = [(u, entry σ.s C σ.h p (P.em p.info r) (some f))]) →
        ex ⊆ [(u, entry σ.s C σ.h p (P.em p.info r) (some f))] → Inv P { C with K := K', t := C.t + 1 } A W
          { σ with h := { σ.h with pend := σ.h.pend ++ ex } } := fun ex e1 e2 => by
      have gr : Grow C.pays C.pays σ.h { σ.h with pend := σ.h.pend ++ ex } := ⟨id, id, id⟩
      have ad : adrs (K' σ.s) = adrs (C.K σ.s) := by funext w; simp [adrs, hK, Book.add]
      refine ⟨?_, I.nts, I.dom.trans (by simp only [hK]; rfl), ad ▸ I.adr, fun z m => (I.src z m).imp (by simp only [ad]; exact id)
        fun ⟨l, a, b⟩ => ⟨l, a, b.mono gr⟩, fun l m => (I.val l m).imp fun _ g => ⟨g.1.mono gr, g.2⟩, I.box, I.chain, I.ex⟩
      simp only [hK]
      refine ⟨l.1, l.2, fun u p e a b => (l.3 u p e a b).imp_left fun g => ⟨g.1, g.2, g.3⟩,
        fun x m => (l.4 x m).imp fun _ g => ⟨List.mem_append_left _ g.1, g.2⟩, fun u' p' a c => ?_, fun u' p' e a c => ?_,
        List.forall_mem_append.2 ⟨fun x m => ?_, fun x m => ?_⟩, fun x m y m' e => ?_⟩
      · rcases look_cases a with a | ⟨-, a⟩
        · obtain ⟨e, g⟩ := Option.isSome_iff_exists.1 (l.has _ _ a c); rw [look_app g]; rfl
        · obtain ⟨rfl, rfl⟩ := look_one a; rw [e1 c, look_new np]; rfl
      · rcases look_cases a with a | ⟨a', a⟩ <;> rcases look_cases c with c | ⟨-, c⟩
        · have g := l.6 _ _ _ a c; exact ⟨g.1, g.2, g.3⟩
        · cases List.mem_singleton.1 (e2 (look_mem c)); cases nw.symm.trans a
        · have := (l.z _ (look_mem c)).1; rw [a'] at this; cases this
        · cases List.mem_singleton.1 (e2 (look_mem c)); obtain ⟨-, rfl⟩ := look_one a; exact ⟨en.1, en.2, en.3⟩
      · obtain ⟨a, b⟩ := l.z x m
        obtain ⟨e, g⟩ := Option.isSome_iff_exists.1 a
        exact ⟨by erw [look_app g]; rfl, Nat.lt_succ_of_lt b⟩
      · cases List.mem_singleton.1 (e2 m); exact ⟨by erw [look_new nw]; rfl, Nat.lt_succ_self _⟩
      · rcases List.mem_append.1 m with m | m <;> rcases List.mem_append.1 m' with m' | m'
        · exact l.zi x m y m' e
        · cases List.mem_singleton.1 (e2 m'); exact absurd e (l.z x m).2.ne
        · cases List.mem_singleton.1 (e2 m); exact absurd e (l.z y m').2.ne'
        · cases List.mem_singleton.1 (e2 m); cases List.mem_singleton.1 (e2 m'); rfl
    simp only [execT]; split
    · exact ⟨_, Det.bind (I.free k F en w) (.pure rfl), fin _ (fun _ => rfl) fun _ => id,
        fun c => absurd ‹_› (c _ _ _ _ rfl)⟩
    · exact ⟨_, .pure rfl, by simpa using fin [] (absurd · ‹_›) nofun, fun _ => rfl⟩
theorem step_same (k : PubOk C A W) {q a} (e : book P C q a = C)
    (ih : ∀ A' W', PubOk (after P C q a) A' W' → SimAt N ω (after P C q a) (fun s h => κ s (a, h, A'))
      (Inv P (after P C q a) A' W')) : SimAt N ω C (fun s h => κ s (a, h, A)) (Inv P C A W) := by
  simp only [after, e] at ih
  exact (ih A W (k.add (P := P) fun _ => .inl rfl)).weak fun _ _ I _ => I.congr rfl rfl rfl rfl (Nat.le_succ _) rfl rfl
theorem step_unseen (k : PubOk C A W) (d i) (al : allows P C (.unseen d i)) :
    StepOk N P ω C A W t κ (.unseen d i) := fun ih => by
  simp only [allows, Bool.and_eq_true, decide_eq_true_eq] at al
  refine (ih (.sent [] none 0 false) A W (k.add (P := P) fun d' => ?_)).move fun σ n I F => ?_
  · by_cases e : d' = d
    · subst e; exact .inr ⟨_, i, ⟨al.2, al.1.1.1.1⟩, Function.update_self ..⟩
    · exact .inl (Function.update_of_ne e ..)
  by_cases e : d = σ.s
  · subst e
    obtain ⟨h', a, b, -⟩ := I.exec (b := t σ.s) k F al.2 (Function.update_self ..)
    exact ⟨h', σ.D, b, rfl, fun _ _ g => by simp only [stepT, if_true]; exact a _ _ _ _ _ _ _ g⟩
  · have := Function.update_of_ne (Ne.symm e) ((C.K d).add C.t (.inr C.t) i) C.K
    exact ⟨σ.h, σ.D, I.congr rfl (congrArg _ this) (congrArg _ this) (congrArg _ this) (Nat.le_succ _) rfl rfl, rfl,
      fun _ _ g => by simp only [stepT, if_neg e]; exact g⟩
theorem reveal_or {q β} (xx : Both serves C q) (pp : PLag P C q) (j : J (add P C q) β) :
    (∀ y ∈ C.vers false q, ∃ p ∈ (add P C q).pays.lookup y.u, ∀ d, Shape P (C.K d) (p d)) ∨
    ∃ y ∈ C.vers false q, ∃ p ∈ (add P C q).pays.lookup y.u, ∀ d, ¬ Shape P (C.K d) (p d) := by
  refine or_iff_not_imp_right.2 fun c y m => ?_
  obtain ⟨p, a, b⟩ := of_decide_eq_true (Bool.and_eq_true_iff.1 pp).1 y m
  exact ⟨p, a, fun d => by_contra fun g => c ⟨y, m, p, a, fun d' g' =>
    have w := of_decide_eq_true xx y m p a
    g ((shape_iff j a b w d).2 ((shape_iff j a b w d').1 g'))⟩⟩
theorem reveal_fail {q s b ℓ vs out xs ok h y p} (m : y ∈ C.vers false q) (a : p ∈ (add P C q).pays.lookup y.u)
    (g : ¬ Shape P (C.K s) (p s)) : revealT P s b C q ℓ vs out xs ok h A = pure (.fail, h, A) := if_neg fun c => g (c y m p a)
theorem step_build (hE : 0 < P.E) (k : PubOk C A W) (c x β) (al : allows P C (.build c x β)) :
    StepOk N P ω C A W t κ (.build c x β) := fun ih => by
  simp only [allows, Bool.and_eq_true, decide_eq_true_eq] at al
  obtain ⟨⟨⟨-, xx⟩, pp⟩, j⟩ := al
  rcases reveal_or xx pp j with g | ⟨y, m, p, a, g⟩
  swap
  · refine (step_same k rfl (ih .fail)).mono fun σ _ I _ => ⟨I, fun _ _ u => ?_⟩
    simp only [stepT, reveal_fail m a (g _), ite_self]; exact u
  have k1 := k.add (P := P) fun _ => .inl rfl
  simp only [stepT]
  split
  · exact (sim_reveal (C0 := C) k1 rfl (fun _ => rfl) (fun _ => rfl) j pp g (vs := []) (xs := []) nofun nofun (fun _ _ _ _ _ _ _ _ _ => rfl)
      fun x os => ih (.sent [] x os false)).weak fun _ _ I _ => I.congr rfl rfl rfl rfl (Nat.le_succ _) rfl rfl
  rename_i nc
  have fm : (C.vers false (.build c x β)).map (form P) ⊆ (add P C (.build c x β)).forms := fun y m =>
    List.mem_append_right _ (by cases c; exacts [absurd rfl nc, m, m])
  have bi := builds_iff (P := P) (L := C.L) (a := A) (k := c) (xs := (x false).filterMap (·.getLeft?)) (adm_ex j).choose_spec
    (List.forall_mem_append.2 ⟨fun y m l a => by
      simp only [locs, List.mem_flatMap, List.mem_cons, List.mem_map, Option.mem_toList, List.mem_range,
        List.mem_append] at a
      obtain ⟨p, a, (rfl | ⟨_, -, rfl⟩) | rfl | rfl | rfl | ⟨q, lt, _, -, rfl⟩⟩ := a
      exacts [trivial, trivial, fm m, trivial, trivial, ⟨fm m, ⟨a, rfl⟩, lt⟩], List.forall_mem_map.2 fun r m l a => by
      obtain ⟨i, a⟩ := List.mem_iff_getElem?.1 a
      obtain ⟨v, -, a⟩ := (f2_get ((k.ups r m).mono (le_add P C _) fun _ => id).locs.choose_spec.2).2 a
      exact (k.ok _ a).1.mono (le_add P C _)⟩)
  simp only [bi]
  split
  swap; exact step_same k rfl (ih .fail)
  rename_i bd
  refine (sim_reveal (C0 := C) k1 rfl (fun _ => rfl) (fun _ => rfl) j pp g ?_ (List.forall_mem_map.2 fun Y m =>
    ⟨Y.r, (top_ep hE ..).symm, by simpa only [wd, recs, lift, top_ep hE] using (bd.1.1 Y m).2.2.1⟩)
    (fun _ W σ n ys k' I F q => decide_eq_true ⟨I.nodup k' F ((bi _).2 bd) q, I.nodup2 k' F ((bi _).2 bd) q⟩)
    fun x os => ih (.sent [] x os false)).weak fun _ _ I _ => I.congr rfl rfl rfl rfl (Nat.le_succ _) rfl rfl
  have pm := of_decide_eq_true (Bool.and_eq_true_iff.1 pp).2 nc
  have vs : ∀ d, ∀ z ∈ C.vers d (.build c x β), z ∈ (C.K d).vers := fun d z m => by
    obtain ⟨_, -, e⟩ := List.mem_filterMap.1 m
    obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e; exact List.mem_of_find?_eq_some e
  refine fun y m => ⟨fm m, ?_, top_ep hE .., fun d => ?_⟩
  · obtain ⟨z, b, rfl⟩ := List.mem_map.1 m; exact List.mem_map_of_mem b
  · obtain ⟨z, b, rfl⟩ := List.mem_map.1 (show y ∈ (C.vers d _).map _ by cases d; exacts [m, pm.subset m])
    exact ⟨z, vs d z b, rfl, rfl⟩
theorem seen_cases {i : Bool → Ins G} (e : (i false).common = (i true).common) : (∃ w : Bool → _, i = fun d => .addr (w d)) ∨
    (∃ w : Bool → _, i = fun d => .wake (w d)) ∨ (∃ lo hi, ∃ x : Bool → _, i = fun d => .ask lo hi (x d)) ∨
    (∃ u r f, ∃ p : Bool → _, i = fun d => .pay u (p d) r f) ∨ ∃ u r f, i = fun _ => .redo u r f := by
  have f : ∀ {j : Bool → Ins G}, i false = j false → i true = j true → i = j := fun a b => funext fun d => by
    cases d; exacts [a, b]
  cases a : i false <;> cases b : i true <;> simp only [a, b, Ins.common, List.cons.injEq, and_true, true_and] at e <;>
    try omega
  · exact .inl ⟨(cond · _ _), f a b⟩
  · exact .inr (.inl ⟨(cond · _ _), f a b⟩)
  · obtain ⟨rfl, rfl, rfl⟩ := e; exact .inr (.inr (.inr (.inl ⟨_, _, _, (cond · _ _), f a b⟩)))
  · obtain ⟨rfl, rfl, rfl⟩ := e; exact .inr (.inr (.inr (.inr ⟨_, _, _, f a b⟩)))
  · obtain ⟨rfl, rfl⟩ := e; exact .inr (.inr (.inl ⟨_, _, (cond · _ _), f a b⟩))
theorem step_seen (k : PubOk C A W) (i β) (al : allows P C (.seen i β)) :
    StepOk N P ω C A W t κ (.seen i β) := fun ih => by
  simp only [allows, Bool.and_eq_true, decide_eq_true_eq] at al
  obtain ⟨⟨⟨⟨rm, ky⟩, xx⟩, pp⟩, o, j⟩ := al
  replace rm := of_decide_eq_true rm
  let C1 : Pub G := { C with K := fun d => C.pre d (.seen i β), t := C.t + 1 }
  have k1 : PubOk C1 A W := k.add fun d => .inr ⟨_, _, ⟨o d, rm d⟩, rfl⟩
  have ex := fun σ n (I : Inv P C A W σ) (F : σ.Fix ω tm n) =>
    I.exec (b := t σ.s) (K' := C1.K) k F (o _) rfl
  have ih' : ∀ rq x os A' W', PubOk { C1 with toHist := add P C (.seen i β) } A' W' → SimAt N ω
      { C1 with toHist := add P C (.seen i β) } (fun s h => κ s (.sent rq x os false, h, A'))
      (Inv P { C1 with toHist := add P C (.seen i β) } A' W') := fun rq x os A' W' k' =>
    (ih (.sent rq x os false) A' W' ⟨k'.1, k'.2, k'.3, k'.4, k'.5, k'.6, k'.7, k'.8, k'.9, k'.ex.1, k'.ex.2, k'.ex.3, k'.ex.4, k'.ex.5⟩).weak
      fun _ _ I _ => I.congr rfl rfl rfl rfl le_rfl rfl rfl
  have via : SimAt N ω C1 (fun s h => seenT P s (t s) C (.seen i β) h A (i s) (κ s)) (Inv P C1 A W) →
      SimAt N ω C (fun s h => stepT P s (t s) C.forms C h A (.seen i β) (κ s)) (Inv P C A W) := fun g =>
    g.move fun σ n I F => let ⟨h', a, b, _⟩ := ex σ n I F; ⟨h', σ.D, b, rfl, fun _ _ u => a _ _ _ _ _ _ _ u⟩
  have stay : (∀ s u p r f, i s = .pay u p r f → ¬ Shape P (C.K s) p) → SimAt N ω C (fun s h =>
      seenT P s (t s) C (.seen i β) h A (i s) (κ s)) (Inv P C A W) →
      SimAt N ω C (fun s h => stepT P s (t s) C.forms C h A (.seen i β) (κ s)) (Inv P C A W) := fun c g =>
    g.mono fun σ n I F => let ⟨h', a, _, b⟩ := ex σ n I F; ⟨I, fun _ _ u => a _ _ _ _ _ _ _ (b (c _) ▸ u)⟩
  have ver : ∀ u r f, (∀ d, (i d).ver C.t = some ⟨C.t, u, r, f⟩) → (∀ s h, seenT P s (t s) C (.seen i β) h A (i s) =
      revealT P s (t s) C (.seen i β) (fun _ => r) ((C.vers false (.seen i β)).map (form P))
        (·.head?.map .inl) [] (fun _ => true) h A) → J (add P C (.seen i β)) β →
      SimAt N ω C (fun s h => stepT P s (t s) C.forms C h A (.seen i β) (κ s)) (Inv P C A W) := by
    intro u r f hy e j
    rcases reveal_or xx pp j with g | ⟨y, m, p, a, g⟩
    · refine via ?_
      simp only [e]
      refine sim_reveal k1 rfl (fun _ => rfl) (fun _ => rfl) j pp g (fun y m => ⟨List.mem_append_right _ m, ?_, ?_⟩) nofun
        (fun _ _ _ _ _ _ _ _ _ => rfl) (ih' [])
      · obtain ⟨z, b, rfl⟩ := List.mem_map.1 m; exact List.mem_map_of_mem b
      · simp only [Pub.vers, hy, Option.toList_some, List.map_singleton, List.mem_singleton] at m
        exact ⟨m ▸ rfl, fun d => ⟨⟨C.t, u, r, f⟩, List.mem_append_right _ (by simp [hy]), m ▸ rfl, m ▸ rfl⟩⟩
    · refine stay (fun s u' p' r' f' c => ?_) ((step_same k rfl (ih .fail)).mono fun σ _ I _ => ⟨I, fun _ _ u => ?_⟩)
      · have o := o s; have h1 := hy s
        simp only [Pub.vers, hy, Option.toList_some, List.mem_singleton] at m; subst m
        rw [c] at o h1; cases h1
        have nw := Option.isNone_iff_eq_none.1 (of_decide_eq_true o).1
        rcases look_cases a with a | ⟨-, a⟩
        · cases nw.symm.trans (k.pays _ _ a s).2
        · have := (mem_news (look_mem a)).2.2 s
          simp only [Pub.pre, Book.add, c, look_new nw, Option.some.injEq] at this; exact this ▸ g s
      · simp only [e, reveal_fail m a (g _)]; exact u
  rcases seen_cases (of_decide_eq_true (Bool.and_eq_true_iff.1 pp).2) with
    ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨lo, hi, x, rfl⟩ | ⟨u, r, f, p, rfl⟩ | ⟨u, r, f, rfl⟩
  · refine stay nofun (Sim.bind ?_)
    have fr : ∀ {σ n x}, Inv P C A W σ → x = .pk (w σ.s) ((adrs (C.K σ.s) (w σ.s)).length + 1) ∨
        x = .ek (w σ.s) (Dial.kx ((adrs (C.K σ.s) (w σ.s)).length + 1)) ∧ kin (C.K σ.s) (.addr (w σ.s)) = [] → ∀ z ∈ σ.D, ¬ Eqv n x z.1 := fun I e z m q => by
      rcases I.src z m with ⟨_, _, c, _, d⟩ | ⟨l, -, i⟩
      · rcases c with c | c <;> rcases e with rfl | ⟨rfl, e⟩ <;> rw [c] at q <;> try exact q
        · obtain ⟨rfl, g⟩ := q; have := (List.getElem?_eq_some_iff.1 d).1; omega
        · obtain ⟨rfl, g⟩ := q; exact List.not_mem_nil (e ▸ mem_kin.2 ⟨_, d, g.symm⟩)
      · generalize z.1 = x at i q; generalize l.sym _ _ = a at i; rcases e with rfl | ⟨rfl, -⟩ <;> cases i <;> exact q
    refine Sim.new (x := fun s _ => Id.pk (w s) ((adrs (C.K s) (w s)).length + 1)) (J := fun v σ' => ∃ σ, Inv P C A W σ ∧
      σ' = σ.add (.pk (w σ.s) ((adrs (C.K σ.s) (w σ.s)).length + 1)) v)
      (fun σ n I F => ⟨(ctx F).fresh trivial (fr I (.inl rfl)), fun v => ⟨σ, I, rfl⟩⟩) fun v => Sim.bind ?_
    replace ky : ∀ d, kin (C.K d) (.addr (w d)) ⊆ kin (C.K (!d)) (.addr (w (!d))) := of_decide_eq_true ky
    rcases ek : kin (C.K false) (.addr (w false)) with _ | ⟨y, _⟩; swap
    · have old : ∀ σ, Inv P C A W σ → (.ek (w σ.s) (Dial.kx ((adrs (C.K σ.s) (w σ.s)).length + 1)), y.2) ∈ σ.D := fun σ I => by
        obtain ⟨_, a, b⟩ := mem_kin.1 (show y ∈ kin (C.K σ.s) (.addr (w σ.s)) by
          cases σ.s; exacts [ek ▸ .head _, ky false (ek ▸ .head _)])
        exact b ▸ (I.adr _ _ _ a).2
      refine Sim.det (a := y.2) (by rintro _ n ⟨σ, I, rfl⟩ F; exact DetOf.shw ((ctx F).hit (.tail _ (old σ I))))
        ((ih (.addr (v, y.2)) A W (k.add fun d => .inr ⟨_, _, ⟨o d, rfl⟩, rfl⟩)).weak ?_)
      rintro _ n ⟨σ, I, rfl⟩ F
      exact I.addr rfl (fun _ => .tail _) (List.forall_mem_cons.2 ⟨.inr ⟨.inl rfl, _, rfl⟩, fun _ => .inl⟩)
        fun _ e => by cases e; exact ⟨.head _, .tail _ (old σ I)⟩
    have nil : ∀ d, kin (C.K d) (.addr (w d)) = [] := fun d => by cases d; exacts [ek, List.subset_nil.1 (ek ▸ ky true)]
    refine Sim.new (x := fun s _ => Id.ek (w s) (Dial.kx ((adrs (C.K s) (w s)).length + 1))) (k := fun s h x => κ s (.addr (v, x), h, A))
      (J := fun x => Inv P (after P C (.seen (fun d => .addr (w d)) β) (.addr (v, x))) A W) ?_
      fun x => ih (.addr (v, x)) A W (k.add fun d => .inr ⟨_, _, ⟨o d, rfl⟩, rfl⟩)
    rintro _ n ⟨σ, I, rfl⟩ F
    exact ⟨(ctx F).fresh trivial (List.forall_mem_cons.2 ⟨id, fr I (.inr ⟨rfl, nil _⟩)⟩), fun x => I.addr rfl (fun _ m => .tail _ (.tail _ m))
      (List.forall_mem_cons.2 ⟨.inr ⟨.inr rfl, _, rfl⟩, List.forall_mem_cons.2 ⟨.inr ⟨.inl rfl, _, rfl⟩, fun _ => .inl⟩⟩)
      fun _ e => by cases e; exact ⟨.tail _ (.head _), .head _⟩⟩
  · have e : add P C (.seen (fun d => .wake (w d)) β) = C.toHist := by simp [add, shown, Pub.add, Pub.news, Pub.vers, Ins.ver]
    rw [e] at ih'; exact via (ih' _ _ _ _ _ k1)
  · have j := j.resolve_left (by simp [Ins.common])
    have e : add P C (.seen (fun d => .ask lo hi (x d)) β) = { C.toHist with asks := C.asks ++ [⟨lo, hi, x⟩] } := by
      simp [add, shown, Pub.add, Pub.news, Pub.vers, Ins.ver]; funext d; cases d <;> rfl
    rw [e] at ih' j
    have le : C.toHist.Le { C.toHist with asks := C.asks ++ [⟨lo, hi, x⟩] } :=
      ⟨List.prefix_rfl, fun _ => id, List.subset_append_left ..⟩
    have wh := fun d => (of_decide_eq_true (o d)).2
    let ky := fun s (h : Hon U) => (h.key (x s)).getD ⟨((C.K s).who _).head (wh s), 0, .zero, .w 0, 0, 0⟩
    have hk : ∀ σ, Inv P C1 A W σ → σ.h.key (x σ.s) = some (ky σ.s σ.h) := fun σ I => by
      obtain ⟨y, e⟩ : ∃ y, σ.h.key (x σ.s) = some y := by
        have := wh σ.s
        cases e : x σ.s <;> simp only [e, Book.who, Book.owners] at this
        · cases c : (C.K σ.s).notes.lookup ‹Hd›; simp [c] at this
          exact I.look c
        · exact ⟨_, rfl⟩
        · exact absurd rfl this
      simp [ky, e]
    refine via (SimOf.got hk (Sim.bind (Sim.shrink (Sim.weak (showAll (J := fun s _ h => h.key (x s) = some (ky s h)) (P := P)
      (C := { C1 with toHist := { C.toHist with asks := C.asks ++ [⟨lo, hi, x⟩] } }) (l := fun f => .pos (.ask ⟨lo, hi, x⟩ f))
      (List.range' lo (hi - lo)) ⟨adm_ex j, k1.2, k1.3, k1.4, k1.5, k1.6, k1.7, fun r m => (k1.8 r m).mono le fun _ => id,
        fun l m => (k1.9 l m).imp_left (.mono le), k1.ex.1, k1.ex.2, k1.ex.3, k1.ex.4, k1.ex.5⟩
      (fun f m => ⟨⟨by simp, ?_, ?_, fun d => ?_⟩, trivial, fun s π h _ j => .nf j⟩)
      fun vs W' _ _ _ k' => (ih' _ _ _ { A with asked := A.asked ++ [(C.t, (List.range' lo (hi - lo)).zip vs)] } _
        ⟨k'.1, k'.2, k'.3, k'.4, k'.5, k'.6, k'.7, k'.8, k'.9, k'.ex.1, k'.ex.2, k'.ex.3, k'.ex.4, k'.ex.5⟩).weak
        fun _ _ ⟨I, _⟩ _ => ⟨I.1, I.2, I.3, I.4, I.5, I.6, I.7, I.8, I.9⟩)
      fun σ _ I _ => ⟨I.congr rfl rfl rfl rfl le_rfl rfl rfl, hk σ I⟩) fun τ a => a.mono le)))
    · simp at m ⊢; omega
    · simp at m ⊢; omega
    · have := wh d; show (x d).isOut = false
      cases e : x d <;> first | rfl | exact absurd (by simp only [e, Book.who]) this
  · exact ver u r f (fun _ => rfl) (fun _ _ => rfl) (j.resolve_left (by simp [Ins.common]))
  · exact ver u r f (fun _ => rfl) (fun _ _ => rfl) (j.resolve_left (by simp [Ins.common]))
end PrivacyGame.PrimeChecked
