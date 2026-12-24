import InBand.RecursiveStepNaming
/-! The induction step for the attacker's moves in the privacy game: seen and unseen wallet instructions, Build and Hear -/
namespace PrivacyGame.Recursive
open PrunedLedger Hide
set_option synthInstance.maxSize 4000
variable {U N : Nat} {P : Params} {S : PrunedLedger.Scheme Nat} {R : Pubr} {rs : List Nat} {ω : K Tag Nat → Nat} {n : T → T}
  {C : Pub (sig U)} {A : Aux} {W : List (Loc U × Nat)} {σ : Hid (Hon U) (Id U)}
local notation "G" => sig U
local notation "ET" => envT S rs
local notation "tt" => tm P (envT S rs)
variable {t : Bool → Bool} {κ : Bool → Ans (sig U) × Hon U × Aux → Play Tag} {rq : Nat → Option (List (Nat × Nat))}
variable (N ω P S R rs t C A W κ rq) in
def StepOk (q : Query G) : Prop :=
  (∀ a A' W', PubOk P (C.after P.E q a) A' W' → SimAt N ω P S rs (C.after P.E q a) (fun s h => κ s (a, h, A'))
    (Inv P R (envT S rs) (C.after P.E q a) A' W')) →
  SimAt N ω P S rs C (fun s h => stepT P R s (t s) (envT S rs) rq C h A q (κ s)) (Inv P R (envT S rs) C A W)
theorem Inv.congr {C'} (I : Inv P R ET C A W σ) (a : C'.pays = C.pays) (b1 : (C'.K σ.s).adr = (C.K σ.s).adr)
    (b2 : (C'.K σ.s).notes = (C.K σ.s).notes) (b3 : (C'.K σ.s).pays = (C.K σ.s).pays) (c : C.t ≤ C'.t)
    (e : C'.L = C.L) (f : C'.landed = C.landed) (b4 : (C.K σ.s).vers <+: (C'.K σ.s).vers := by exact List.prefix_rfl) :
    Inv P R ET C' A W σ := by
  obtain ⟨vs, b4⟩ := b4
  have en : ∀ {p e}, Ent σ.h (C.K σ.s) p e → Ent σ.h (C'.K σ.s) p e := fun g => ⟨g.1, g.2, by simp only [g.3, Side.rest, b2]⟩
  have ad : adrs (C'.K σ.s) = adrs (C.K σ.s) := by funext w; simp only [adrs, b1]
  have l := I.link
  exact ⟨a ▸ ⟨l.1, l.2, fun u p e a b => (l.3 u p e a b).imp_left en, l.4, b3 ▸ l.5, b3 ▸ fun u p e a b => en (l.6 u p e a b),
    b3 ▸ fun x m => (l.z x m).imp_right (.imp fun _ g => ⟨g.1.trans_le c, g.2⟩), l.8, b3 ▸ b4 ▸ fun u p e a b =>
      let ⟨y, τ, c, d⟩ := l.9 u p e a b; ⟨y, τ, by rw [List.find?_append, c]; rfl, d⟩⟩, a ▸ I.nts, b2 ▸ I.dom, ad ▸ I.adr,
    a ▸ fun z m => (I.src z m).imp_left (by simp only [Coin, ad]; exact id), a ▸ I.val, I.msk, I.box, e ▸ f ▸ I.chain,
    a ▸ f ▸ I.x.mono .rfl (b1 ▸ id) (b3 ▸ id) (fun _ => id) fun _ => id⟩
theorem old_tick {x : Hd} {H K} (o : x.Old C) : x.Old ⟨H, C.t + 1, C.L, K, C.landed⟩ := by
  cases x; exacts [Nat.lt_succ_of_lt o, o, o]
theorem PubOk.add (k : PubOk P C A W) {K'} (h : ∀ d, K' d = C.K d ∨ ∃ a i, (C.K d).ok P.M C.L.length i ∧
    K' d = (C.K d).add C.t a i) : PubOk P { C with K := K', t := C.t + 1 } A W := by
  have f : ∀ d, (K' d).notes = (C.K d).notes ∧ (K' d).spent = (C.K d).spent ∧
      ∀ {u p}, (C.K d).pays.lookup u = some p → (K' d).pays.lookup u = some p := fun d => by
    rcases h d with e | ⟨a, i, -, e⟩ <;> rw [e]; exacts [⟨rfl, rfl, id⟩, ⟨rfl, rfl, look_app⟩]
  refine ⟨k.adm, fun u p a => (k.pays u p a).imp_right fun g d => (g d).imp_right (f d).2.2, fun d => ?_, fun d => ?_,
    fun d y m => old_tick (k.dom d y ((f d).1 ▸ m)), fun u m => (k.spent u m).imp fun _ g => ⟨g.1, fun d => (f d).2.1 ▸ g.2 d⟩,
    k.gn, k.ups, k.ok, k.rc, fun w j v m => (k.ek w j v m).imp fun _ g d => show _ ∈ (K' d).adr from (h d).elim (· ▸ g d)
      fun ⟨_, _, _, e⟩ => e ▸ List.mem_append_left _ (g d)⟩ <;> rcases h d with e | ⟨a, i, o, e⟩ <;> simp only [e]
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
theorem Inv.look (I : Inv P R ET C A W σ) {x r} (e : (C.K σ.s).notes.lookup x = some r) :
    ∃ y, σ.h.notes.lookup x = some y ∧ y.a = r.owner := by
  have := congrArg (List.lookup x) I.dom
  rwa [look_map NT.a, look_map Rec.owner, e, Option.map_some, Option.map_eq_some_iff] at this
theorem Inv.addr (I : Inv P R ET C A W σ) {K' a w D} (hK : K' σ.s = (C.K σ.s).add C.t a (.addr w)) (d : σ.D ⊆ D)
    (d' : ∀ z ∈ D, z ∈ σ.D ∨ z.1 = .pk w ((adrs (C.K σ.s) w).length + 1))
    (nw : ∀ v, a = .inl v → (.pk w ((adrs (C.K σ.s) w).length + 1), pkOf v) ∈ D) :
    Inv P R ET { C with K := K', t := C.t + 1 } A W { σ with D := D } := by
  have l := (I.congr (C' := { C with t := C.t + 1 }) rfl rfl rfl rfl (Nat.le_succ _) rfl rfl).link
  refine ⟨?_, fun y m => (I.nts y m).mono .rfl (fun _ => id) d, I.dom.trans (by simp only [hK]; rfl), fun w' i v e => ?_,
    fun z m => (d' z m).elim (fun m => (I.src z m).imp_left (.imp_right (.imp_right fun ⟨w', j, a, b⟩ =>
      ⟨w', j, a, b.trans ?_⟩))) fun e => .inl (.inr (.inr ⟨_, _, e, ?_⟩)),
    fun l m => (I.val l m).imp fun _ g => ⟨g.1, d g.2⟩, fun e m => (I.msk e m).imp fun _ g => d g, I.box, I.chain,
    I.x.mono (K' := K' σ.s) .rfl (hK ▸ look_app) (hK ▸ look_app) (fun _ => id) fun _ => id⟩
  · simp only [hK, Book.add, Ins.ver, Option.toList_none, List.append_nil]
    exact ⟨l.1, l.2, fun u p e a b => (l.3 u p e a b).imp_left fun g => ⟨g.1, g.2, g.3⟩, l.4, l.5,
      fun u p e a b => let g := l.6 u p e a b; ⟨g.1, g.2, g.3⟩, l.7, l.8, l.9⟩
  · simp only [hK, adrs_add] at e; split at e
    · rcases app_cases e with e | ⟨rfl, rfl⟩
      · exact d (I.adr _ _ _ e)
      · subst w'; exact nw _ rfl
    · exact d (I.adr _ _ _ (by simpa using e))
  · simp [hK, adrs_add]
  · simp [hK, adrs_add]
theorem Inv.exec (I : Inv P R ET C A W σ) (k : PubOk P C A W) (F : σ.Fix ω tt n) {i b K'}
    (o : (C.K σ.s).ok P.M C.L.length i) (x0 : ∀ y ∈ sideOf (C.K σ.s) i, onPay P (C.K σ.s) y.1 y.2 0)
    (x1 : inTime P R (C.K σ.s) i) (hK : K' σ.s = (C.K σ.s).add C.t (.inr C.t) i) : ∃ h', Det n (execT P R σ.s b ET A.enc C σ.h i) h' ∧
      Inv P R ET { C with K := K', t := C.t + 1 } A W { σ with h := h' } ∧
      ((∀ u p r f, i = .pay u p r f → ¬ Shape P R p) → h' = σ.h) := by
  have X := I.ctx F
  have same : (∀ w, i ≠ .addr w) → (∀ u p r f, i ≠ .pay u p r f) → Inv P R ET { C with K := K', t := C.t + 1 } A W σ :=
    fun a c => I.congr rfl (by cases i <;> first | exact absurd rfl (a _) | simp [hK, Book.add]) (congrArg Book.notes hK :)
      (by cases i <;> first | exact absurd rfl (c _ _ _ _) | simp [hK, Book.add])
      (Nat.le_succ _) rfl rfl (by simp only [hK]; exact List.prefix_append ..)
  cases i with
  | wake => exact ⟨_, .pure rfl, same nofun nofun, fun _ => rfl⟩
  | ask => exact ⟨_, .pure rfl, same nofun nofun, fun _ => rfl⟩
  | addr w =>
    refine ⟨_, Det.bind (DetOf.needAll fun j m => ?_) (.pure rfl), I.addr hK (fun _ => id) (fun _ => .inl) nofun, fun _ => rfl⟩
    refine (Det.eqT _ _).bind (.pure ?_)
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]; intro e
    cases (X.eqv0 (x := .pk ..) (y := .pk ..) trivial trivial Tag.noConfusion Tag.noConfusion e).eq (.inl Tag.noConfusion)
    simp at m
  | redo u r f =>
    refine ⟨_, ?_, same nofun nofun, fun _ => rfl⟩
    obtain ⟨p, a, w, -⟩ := of_decide_eq_true o
    simp only [execT]
    cases e : σ.h.pend.lookup u; exact .pure rfl
    refine Det.bind (a := ()) ?_ (Det.bind (I.free k F (I.link.pend _ _ _ a e) fun x m => (w.2.2 x m).1) (.pure rfl))
    obtain ⟨y, τ, c, d, g⟩ := I.link.eb _ _ _ a e
    rw [need, if_pos]; exact .pure rfl
    have := of_decide_eq_true x1 p a
    rw [g, lastEp]; cases l : R.last p.info; simp
    exact decide_eq_true ((Nat.min_le_left ..).trans ((this _ l y c).trans
      (Nat.add_le_add_right (Nat.div_le_div_right (by omega)) _)))
  | pay u p r f =>
    obtain ⟨nw, hon, w, -⟩ := of_decide_eq_true o
    have nw := Option.isNone_iff_eq_none.1 nw
    have l := I.link
    have np : σ.h.pend.lookup u = none := look_none.2 fun m => by
      obtain ⟨x, m', rfl⟩ := List.mem_map.1 m; have := (l.z x m').1; rw [nw] at this; cases this
    have en : Ent σ.h (C.K σ.s) p (entry P R σ.s ET C σ.h p) := by
      refine ⟨f2_look _ fun x m => ?_, List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun o _ =>
        ⟨rfl, fun a e => by rw [e]; rfl⟩), rfl⟩
      obtain ⟨-, z, a, -⟩ := w.2.2 x m
      have mz : z.owner ∈ (C.K σ.s).owners p.ins := List.mem_filterMap.2 ⟨x, m, by rw [show _ = _ from a]; rfl⟩
      exact (I.look a).imp fun y g => ⟨g.1, g.2.trans (of_decide_eq_true (x0 _ rfl) _ mz)⟩
    have fin : ∀ ex : List (Nat × Entry U T), (Shape P R p → ex = [(u, entry P R σ.s ET C σ.h p)]) →
        ex ⊆ [(u, entry P R σ.s ET C σ.h p)] → Inv P R ET { C with K := K', t := C.t + 1 } A W
          { σ with h := { σ.h with pend := σ.h.pend ++ ex } } := fun ex e1 e2 => by
      have gr : Grow C.pays C.pays σ.h { σ.h with pend := σ.h.pend ++ ex } := ⟨id, id, id⟩
      have ad : adrs (K' σ.s) = adrs (C.K σ.s) := by funext w; simp [adrs, hK, Book.add]
      have xm := I.x.mono (K' := K' σ.s) (a' := A) .rfl (hK ▸ look_app) (hK ▸ look_app) (fun _ => id) fun _ => id
      refine ⟨?_, I.nts, I.dom.trans (by simp only [hK]; rfl), ad ▸ I.adr, fun z m => (I.src z m).imp (by simp only [Coin, ad]; exact id)
        fun ⟨l, a, b⟩ => ⟨l, a, b.mono gr⟩, fun l m => (I.val l m).imp fun _ g => ⟨g.1.mono gr, g.2⟩, I.msk, I.box, I.chain,
        xm.sb, xm.en, fun y m => ?pk, xm.lnd⟩
      case pk =>
        simp only []
        rcases List.mem_append.1 m with m | m; rcases List.mem_append.1 m with m | m
        · exact xm.pk y (List.mem_append_left _ m)
        · cases List.mem_singleton.1 (e2 m)
          refine ⟨p, hK ▸ look_new nw, List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun o mo c => ?_)⟩
          obtain ⟨w', b⟩ := Option.isSome_iff_exists.1 (hon o mo c)
          refine ⟨w', hK ▸ look_app b, ?_⟩
          generalize o.2.2.1 = z at *
          cases z; exacts [.inl rfl, .inr ⟨_, by simp only [adrT, Sum.elim_inr, b]; rfl⟩]
        · exact xm.pk y (List.mem_append_right _ m)
      simp only [hK]
      refine ⟨l.1, l.2, fun u p e a b => (l.3 u p e a b).imp_left fun g => ⟨g.1, g.2, g.3⟩,
        fun x m => (l.4 x m).imp fun _ g => ⟨List.mem_append_left _ g.1, g.2⟩, fun u' p' a c => ?_, fun u' p' e a c => ?_,
        List.forall_mem_append.2 ⟨fun x m => ?_, fun x m => ?_⟩, fun x m y m' e => ?_, fun u' p' e a c => ?eb⟩
      case eb =>
        rcases look_cases a with a | ⟨a', a⟩ <;> rcases look_cases c with c | ⟨-, c⟩
        · obtain ⟨y, τ, c, d⟩ := l.9 _ _ _ a c; exact ⟨y, τ, by simp only [Book.add, List.find?_append, c]; rfl, d⟩
        · cases List.mem_singleton.1 (e2 (look_mem c)); cases nw.symm.trans a
        · have := (l.z _ (look_mem c)).1; rw [a'] at this; cases this
        · cases List.mem_singleton.1 (e2 (look_mem c)); obtain ⟨-, rfl⟩ := look_one a
          refine ⟨⟨C.t, u, r, f⟩, _, ?_, w.1, rfl⟩
          rw [Book.add, List.find?_append, List.find?_eq_none.2 fun y m c => ?_]; simp [Ins.ver]
          obtain ⟨_, b, -⟩ := k.vr _ y m
          rw [of_decide_eq_true c, nw] at b; cases b
      · rcases look_cases a with a | ⟨-, a⟩
        · obtain ⟨e, g⟩ := Option.isSome_iff_exists.1 (l.has _ _ a c); rw [look_app g]; rfl
        · obtain ⟨rfl, rfl⟩ := look_one a; rw [e1 c, look_new np]; rfl
      · rcases look_cases a with a | ⟨a', a⟩ <;> rcases look_cases c with c | ⟨-, c⟩
        · have g := l.6 _ _ _ a c; exact ⟨g.1, g.2, g.3⟩
        · cases List.mem_singleton.1 (e2 (look_mem c)); cases nw.symm.trans a
        · have := (l.z _ (look_mem c)).1; rw [a'] at this; cases this
        · cases List.mem_singleton.1 (e2 (look_mem c)); obtain ⟨-, rfl⟩ := look_one a; exact ⟨en.1, en.2, en.3⟩
      · obtain ⟨a, i, b, c⟩ := l.z x m
        obtain ⟨e, g⟩ := Option.isSome_iff_exists.1 a
        exact ⟨by erw [look_app g]; rfl, i, Nat.lt_succ_of_lt b, c⟩
      · cases List.mem_singleton.1 (e2 m); exact ⟨by erw [look_new nw]; rfl, C.t, Nat.lt_succ_self _, rfl⟩
      · rcases List.mem_append.1 m with m | m <;> rcases List.mem_append.1 m' with m' | m'
        · exact l.zi x m y m' e
        · cases List.mem_singleton.1 (e2 m'); obtain ⟨-, i, b, c⟩ := l.z x m
          have := Tm.atom.inj (c.symm.trans e); omega
        · cases List.mem_singleton.1 (e2 m); obtain ⟨-, i, b, c⟩ := l.z y m'
          have := Tm.atom.inj (e.trans c); omega
        · cases List.mem_singleton.1 (e2 m); cases List.mem_singleton.1 (e2 m'); rfl
    simp only [execT]; split
    · exact ⟨_, Det.bind (I.free k F en fun x m => (w.2.2 x m).1) ((I.apartT F I.x.en).bind (.pure rfl)), fin _ (fun _ => rfl) fun _ => id,
        fun c => absurd ‹_› (c _ _ _ _ rfl)⟩
    · exact ⟨_, .pure rfl, by simpa using fin [] (absurd · ‹_›) nofun, fun _ => rfl⟩
theorem step_same (k : PubOk P C A W) {q a} (e : C.book P.E q a = C)
    (ih : ∀ A' W', PubOk P (C.after P.E q a) A' W' → SimAt N ω P S rs (C.after P.E q a) (fun s h => κ s (a, h, A'))
      (Inv P R ET (C.after P.E q a) A' W')) : SimAt N ω P S rs C (fun s h => κ s (a, h, A)) (Inv P R ET C A W) := by
  simp only [Pub.after, e] at ih
  exact (ih A W (k.add fun _ => .inl rfl)).weak fun _ _ I _ => I.congr rfl rfl rfl rfl (Nat.le_succ _) rfl rfl
theorem step_unseen (k : PubOk P C A W) (d i) (al : C.allows P.E P.M (X P R) (.unseen d i)) :
    StepOk N P S R rs ω C A W t κ rq (.unseen d i) := fun ih => by
  simp only [Pub.allows, X, Xs, Xh, Bool.and_eq_true, decide_eq_true_eq] at al
  refine (ih (.sent [] none 0 false) A W (k.add fun d' => ?_)).move fun σ n I F => ?_
  · by_cases e : d' = d
    · subst e; exact .inr ⟨_, i, al.2, Function.update_self ..⟩
    · exact .inl (Function.update_of_ne e ..)
  by_cases e : d = σ.s
  · subst e
    obtain ⟨h', a, b, -⟩ := I.exec (b := t σ.s) k F al.2 (fun y m => al.1.1.1 y m 0 (by simp)) al.1.1.2.1
      (Function.update_self ..)
    exact ⟨h', σ.D, b, rfl, fun _ _ g => by simp only [stepT, if_true]; exact a _ _ _ _ _ _ _ g⟩
  · have := Function.update_of_ne (Ne.symm e) ((C.K d).add C.t (.inr C.t) i) C.K
    exact ⟨σ.h, σ.D, I.congr rfl (congrArg _ this) (congrArg _ this) (congrArg _ this) (Nat.le_succ _) rfl rfl
      ⟨[], (List.append_nil _).trans (congrArg Book.vers this).symm⟩, rfl,
      fun _ _ g => by simp only [stepT, if_neg e]; exact g⟩
theorem reveal_or {q β} (pp : C.P P.E q) (j : J (C.add P.E q) β) :
    (∀ y ∈ C.vers false q, ∃ p ∈ (C.add P.E q).pays.lookup y.u, ∀ d, Shape P R (p d)) ∨
    ∃ y ∈ C.vers false q, ∃ p ∈ (C.add P.E q).pays.lookup y.u, ∀ d, ¬ Shape P R (p d) := by
  refine or_iff_not_imp_right.2 fun c y m => ?_
  obtain ⟨p, a, b⟩ := of_decide_eq_true (Bool.and_eq_true_iff.1 pp).1 y m
  exact ⟨p, a, fun d => by_contra fun g => c ⟨y, m, p, a, fun d' g' =>
    g ((shape_iff j a b d).2 ((shape_iff j a b d').1 g'))⟩⟩
theorem reveal_fail {q s b ℓ vs out tst h y p} (m : y ∈ C.vers false q) (a : p ∈ (C.add P.E q).pays.lookup y.u)
    (g : ¬ Shape P R (p s)) : revealT P R s b ET C q ℓ vs out tst h A = pure (.fail, h, A) := if_neg fun c => g (c y m p a)
theorem step_build (hP : P.Ok) (k : PubOk P C A W) (c x β) (al : C.allows P.E P.M (X P R) (.build c x β)) :
    StepOk N P S R rs ω C A W t κ rq (.build c x β) := fun ih => by
  simp only [Pub.allows, Bool.and_eq_true, decide_eq_true_eq] at al
  obtain ⟨⟨-, pp⟩, -, j⟩ := al
  simp only [stepT]
  split
  · rcases reveal_or (R := R) pp j with g | ⟨y, m, p, a, g⟩
    · exact (sim_reveal (C0 := C) (k.add fun _ => .inl rfl) rfl rfl (fun _ => rfl) j g (vs := []) nofun (fun _ _ _ _ _ _ _ _ _ => rfl)
        fun x os => ih (.sent [] x os false)).weak fun _ _ I _ => I.congr rfl rfl rfl rfl (Nat.le_succ _) rfl rfl
    · simp only [reveal_fail m a (g _)]; exact step_same k rfl (ih .fail)
  rename_i nc
  have pm := (of_decide_eq_true (Bool.and_eq_true_iff.1 pp).2).2; rw [if_neg nc] at pm
  have vs : ∀ d, ∀ z ∈ C.vers d (.build c x β), z ∈ (C.K d).vers := fun d z m => by
    obtain ⟨_, -, e⟩ := List.mem_filterMap.1 m
    obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e; exact List.mem_of_find?_eq_some e
  have fm : (C.vers false (.build c x β)).map (·.form P.E) ⊆ (C.add P.E (.build c x β)).forms := fun y m =>
    List.mem_append_right _ (by cases c; exacts [absurd rfl nc, m, m])
  refine Sim.detB (fun σ n I F => Det.each _ _ fun Z _ => DetOf.heldT (I.ctx F) _ Z) (Sim.detB (fun σ n I F =>
    DetOf.shw ((I.ctx F).anchor _)) (Sim.weak (Sim.bind (simEach (J := fun _ _ _ => True) (R := R) (Q := fun _ _ _ => True)
      (Le := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ => id) (fun _ _ _ _ _ => id) _ (fun y m W K k' ih => ?_) k
      fun es W0 _ _ k0 => Sim.bind (simEach (Q := Cms) Ext.rfl' Ext.trans'
      (fun _ _ _ _ s g i p q a v c m => (g i p q a v c (s.2 _ _ _ _ _ _ _ m)).imp fun _ b => ⟨b.1, s.1 b.2⟩) _
      (fun u m W K k' ih => ?_) k0 fun ms W1 _ q1 k1 => Sim.weak ?_ fun σ _ I _ => I.1))) fun σ _ I _ => ⟨I, trivial⟩))
  · obtain ⟨p, a⟩ := look_some (of_decide_eq_true (List.mem_filter.1 m).2); exact sim_eff k' a ih
  · obtain ⟨p, a⟩ := look_some (of_decide_eq_true (List.mem_filter.1 m).2); exact sim_cms k' ⟨a, rfl⟩ ih
  have cl := fun zs => clear_iff (A := A) (zs := zs) j fm fun r m => List.mem_append_left _ (k.form m)
  rcases reveal_or (R := R) pp j with g | ⟨y, m, p, a, g⟩
  swap
  · refine (step_same k1 rfl (ih .fail)).mono fun σ _ I _ => ⟨I, fun _ _ u => ?_⟩
    rw [if_neg fun c => g _ (c.1 y m p a)]; exact u
  have hc : ∀ s, (∀ y ∈ C.vers false (.build c x β), ∀ p ∈ (C.add P.E (.build c x β)).pays.lookup y.u, Shape P R (p s)) ↔
      True := fun s => iff_true_intro fun y a p f => by obtain ⟨p', f', g⟩ := g y a; cases f.symm.trans f'; exact g s
  simp only [hc, cl _ _]
  split
  swap; exact step_same k1 rfl (ih .fail)
  rename_i hh
  obtain ⟨-, h1, -, h2, h3, h4⟩ := hh
  simp only [List.all_map, List.all_eq_true, Function.comp, decide_eq_true_eq] at h3
  have k2 := k1.add fun _ => .inl rfl
  generalize anchor P _ ((fullChain P C.L).take (top P R C.L)) = an
  refine (sim_reveal (C0 := C) (A := { A with B := ⟨((x false).filterMap (·.getLeft?)).flatMap (insts P an) ++ A.B.v, A.B.s⟩ })
    ⟨k2.1, k2.2, k2.3, k2.4, k2.5, k2.6, k2.7, k2.8, k2.9, k2.10, k2.11⟩ rfl rfl
    (fun _ => rfl) j g (fun y m => ⟨fm m, ?_, fun d => ?_⟩) (fun W' ys σ n s k' f I F => decide_eq_true
      (I.apart hP k' F f ((cl _ _).2 h1) (fun Z m => ⟨h2 Z m, _, fun j l => List.mem_append_right _ ((h3 Z m).1 j l).1, (h3 Z m).2⟩)
        fun i p u q a v c m mu => ?_)) fun x os => ih (.sent [] x os false)).weak fun _ _ I _ =>
    (Inv.congr (C' := { C with t := C.t + 1 }) I rfl rfl rfl rfl (Nat.le_succ _) rfl rfl).setBox
      (List.forall_mem_append.2 ⟨fun y m => ?_, fun _ => .inl⟩)
  · obtain ⟨z, b, rfl⟩ := List.mem_map.1 m; exact List.mem_map_of_mem b
  · obtain ⟨z, b, rfl⟩ := List.mem_map.1 (show y ∈ (C.vers d _).map _ by cases d; exacts [m, pm.subset m])
    exact ⟨z, vs d z b, rfl, rfl⟩
  · have m := s.2 _ _ _ _ _ _ _ m
    obtain ⟨b, mb, f⟩ := f2_mem q1.flip (List.mem_filter.2 ⟨show u ∈ _ by simpa [Ver.form] using mu,
      decide_eq_true (List.mem_map.2 ⟨_, look_mem (k1.ok _ m).1.1, rfl⟩)⟩)
    obtain ⟨w, a, e⟩ := f _ _ _ _ _ _ m
    exact ⟨w, h4 w (List.mem_flatten.2 ⟨b, mb, a⟩), s.1 e⟩
  · obtain ⟨Z, z, m⟩ := List.mem_flatMap.1 m
    obtain ⟨j, l, rfl⟩ := List.mem_map.1 m
    exact .inr (.inl ⟨_, ((h3 Z (List.mem_append_left _ z)).1 j (List.mem_range.1 l)).1, rfl⟩)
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
theorem step_seen (k : PubOk P C A W) (i β) (al : C.allows P.E P.M (X P R) (.seen i β)) :
    StepOk N P S R rs ω C A W t κ rq (.seen i β) := fun ih => by
  simp only [Pub.allows, X, Xs, Xh, Bool.and_eq_true, decide_eq_true_eq] at al
  obtain ⟨⟨⟨x0, x3, sh, -⟩, pp⟩, o, j⟩ := al
  let C1 : Pub G := { C with K := fun d => C.pre d (.seen i β), t := C.t + 1 }
  have k1 : PubOk P C1 A W := k.add fun d => .inr ⟨_, _, o d, rfl⟩
  have ex := fun σ n (I : Inv P R ET C A W σ) (F : σ.Fix ω tt n) =>
    I.exec (b := t σ.s) (K' := C1.K) k F (o _) (fun y m => x0 _ y m 0 (by simp)) (x3 _) rfl
  have ih' : ∀ rq x os A' W', PubOk P { C1 with toHist := C.add P.E (.seen i β) } A' W' → SimAt N ω P S rs
      { C1 with toHist := C.add P.E (.seen i β) } (fun s h => κ s (.sent rq x os false, h, A'))
      (Inv P R ET { C1 with toHist := C.add P.E (.seen i β) } A' W') := fun rq x os A' W' k' =>
    (ih (.sent rq x os false) A' W' ⟨k'.1, k'.2, k'.3, k'.4, k'.5, k'.6, k'.7, k'.8, k'.9, k'.10, k'.11⟩).weak
      fun _ _ I _ => I.congr rfl rfl rfl rfl le_rfl rfl rfl
  have via : SimAt N ω P S rs C1 (fun s h => seenT P R s (t s) ET C (.seen i β) h A (i s) (κ s)) (Inv P R ET C1 A W) →
      SimAt N ω P S rs C (fun s h => stepT P R s (t s) ET rq C h A (.seen i β) (κ s)) (Inv P R ET C A W) := fun g =>
    g.move fun σ n I F => let ⟨h', a, b, _⟩ := ex σ n I F; ⟨h', σ.D, b, rfl, fun _ _ u => a _ _ _ _ _ _ _ u⟩
  have stay : (∀ s u p r f, i s = .pay u p r f → ¬ Shape P R p) → SimAt N ω P S rs C (fun s h =>
      seenT P R s (t s) ET C (.seen i β) h A (i s) (κ s)) (Inv P R ET C A W) →
      SimAt N ω P S rs C (fun s h => stepT P R s (t s) ET rq C h A (.seen i β) (κ s)) (Inv P R ET C A W) := fun c g =>
    g.mono fun σ n I F => let ⟨h', a, _, b⟩ := ex σ n I F; ⟨I, fun _ _ u => a _ _ _ _ _ _ _ (b (c _) ▸ u)⟩
  have ver : ∀ u r f, (∀ d, (i d).ver C.t = some ⟨C.t, u, r, f⟩) → (∀ s h, seenT P R s (t s) ET C (.seen i β) h A (i s) =
      revealT P R s (t s) ET C (.seen i β) (P.L + 1 + r) ((C.vers false (.seen i β)).map (·.form P.E))
        (·.head?.map .inl) (fun _ => true) h A) → J (C.add P.E (.seen i β)) β →
      SimAt N ω P S rs C (fun s h => stepT P R s (t s) ET rq C h A (.seen i β) (κ s)) (Inv P R ET C A W) := by
    intro u r f hy e j
    rcases reveal_or (R := R) pp j with g | ⟨y, m, p, a, g⟩
    · refine via ?_
      simp only [e]
      refine sim_reveal k1 rfl rfl (fun _ => rfl) j g (fun y m => ⟨List.mem_append_right _ m, ?_, fun d => ?_⟩)
        (fun _ _ _ _ _ _ _ _ _ => rfl) (ih' [])
      · obtain ⟨z, b, rfl⟩ := List.mem_map.1 m; exact List.mem_map_of_mem b
      · simp only [Pub.vers, hy, Option.toList_some, List.map_singleton, List.mem_singleton] at m
        exact ⟨⟨C.t, u, r, f⟩, List.mem_append_right _ (by simp [hy]), m ▸ rfl, m ▸ rfl⟩
    · refine stay (fun s u' p' r' f' c => ?_) ((step_same k rfl (ih .fail)).mono fun σ _ I _ => ⟨I, fun _ _ u => ?_⟩)
      · have o := o s; have h1 := hy s
        simp only [Pub.vers, hy, Option.toList_some, List.mem_singleton] at m; subst m
        rw [c] at o h1; cases h1
        have nw := Option.isNone_iff_eq_none.1 (of_decide_eq_true o).1
        rcases look_cases a with a | ⟨-, a⟩
        · cases nw.symm.trans ((k.pays _ _ a).2 s).2
        · have := (mem_news (look_mem a)).2.2 s
          simp only [Pub.pre, Book.add, c, look_new nw, Option.some.injEq] at this; exact this ▸ g s
      · simp only [e, reveal_fail m a (g _)]; exact u
  rcases seen_cases (of_decide_eq_true (Bool.and_eq_true_iff.1 pp).2) with
    ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨lo, hi, x, rfl⟩ | ⟨u, r, f, p, rfl⟩ | ⟨u, r, f, rfl⟩
  · have k0 : ∀ {C : Pub G} {W l v}, PubOk P C A W → Loc.Ok C.toHist l → (∀ i p u q a c, l ≠ .rcm i p u q a c) →
        (∀ w j, l = .ek w j → ∃ a, ∀ d, (Sum.inl a, w d) ∈ (C.K d).adr) → PubOk P C A ((l, v) :: W) := fun k a b c =>
      ⟨k.1, k.2, k.3, k.4, k.5, k.6, k.7, fun r m => (k.ups r m).mono le_rfl' fun _ => .tail _, List.forall_mem_cons.2 ⟨a, k.ok⟩,
        fun _ _ _ _ _ _ _ m d => (k.rc _ _ _ _ _ _ _ ((List.mem_cons.1 m).resolve_left fun e =>
          b _ _ _ _ _ _ (Prod.mk.inj e).1.symm) d).imp fun _ => .tail _,
        fun w j v m => (List.mem_cons.1 m).elim (fun e => c w j (Prod.mk.inj e).1.symm) (k.ek w j v)⟩
    refine stay nofun (Sim.weak (Sim.bind (show1 (J := fun _ _ _ => True) (R := R) (l := .ix C.t) k trivial
      (fun _ _ => RcOk.two (W := W) trivial) (fun _ _ _ _ _ => .nm) fun j => Sim.bind (show1 (l := .ek w (j % 8))
      (k0 (l := .ix C.t) k trivial nofun nofun) trivial (List.forall_mem_cons.2 ⟨trivial, fun z m => ?_⟩) (fun _ _ _ _ _ => .nm) fun e =>
      Sim.bind ?_))) fun _ _ I _ => ⟨I, trivial⟩)
    · obtain ⟨_ | _ | _ | _ | _ | _ | _, v⟩ := z <;> try trivial
      obtain ⟨a, g⟩ := k.ek _ _ _ m
      exact of_decide_eq_true sh _ (.head _) _ (.head _) rfl _ (g false) _ (g true) rfl rfl
    refine Sim.new (x := fun s _ => Id.pk (w s) ((adrs (C.K s) (w s)).length + 1))
      (J := fun v σ => Inv P R ET (C.after P.E (.seen (fun d => .addr (w d)) β) (.addr (adr v e))) A
        ((.ek w (j % 8), e) :: (.ix C.t, j) :: W) σ ∧ (.pk (w σ.s) ((adrs (C.K σ.s) (w σ.s)).length + 1), v) ∈ σ.D ∧
        ∀ x ∈ (C.K σ.s).adr, ∀ b ∈ x.1.getLeft?, ∃ i < (adrs (C.K σ.s) x.2).length, (.pk x.2 (i + 1), pkOf b) ∈ σ.D)
      (fun σ n ⟨I, _⟩ F => ⟨?_, fun v => ⟨?_, .head _, fun x m b c => ?_⟩⟩) fun v => Sim.detB (a := ()) (fun σ n I F => ?_)
      ((ih (.addr (adr v e)) A _ (k0 (l := .ek ..) (k0 (l := .ix _) (k.add fun d => .inr ⟨_, _, o d, rfl⟩) trivial nofun nofun) trivial nofun
        fun _ _ c => ⟨_, fun d => by cases c; exact List.mem_append_right _ (.head _)⟩)).weak fun _ _ I _ => I.1)
    · refine (I.ctx F).fresh trivial ((I.ctx F).closed Tag.noConfusion) fun z m q => ?_
      rcases I.src z m with c | ⟨l, -, i⟩ <;> rw [← q.eq (.inl Tag.noConfusion)] at *
      · simp [Coin] at c
      · generalize hx : Id.pk _ _ = x at i; generalize l.sym _ _ = a at i; cases i <;> cases hx
    · exact I.addr rfl (fun _ => .tail _) (fun z m => (List.mem_cons.1 m).symm.imp_right (congrArg Prod.fst))
        fun _ e => by cases e; rw [pk_adr]; exact .head _
    · obtain ⟨i, g⟩ := List.mem_iff_getElem?.1 (show .inl b ∈ adrs (C.K σ.s) x.2 from
        List.mem_map.2 ⟨x, List.mem_filter.2 ⟨m, by simp⟩, Sum.getLeft?_eq_some_iff.1 c⟩)
      exact ⟨i, (List.getElem?_eq_some_iff.1 g).1, .tail _ (I.adr _ _ _ g)⟩
    · rw [need, if_pos]; exact .pure rfl
      refine decide_eq_true fun x m b c g => ?_
      obtain ⟨i, l, d⟩ := I.2.2 x m b c
      obtain ⟨e1, e2⟩ := Id.pk.inj ((I.1.ctx F).uniq (g ▸ d) I.2.1)
      rw [e1] at l; omega
  · have e : C.add P.E (.seen (fun d => .wake (w d)) β) = C.toHist := by simp [Pub.add, Pub.news, Pub.vers, Ins.ver]
    rw [e] at ih'; exact via (ih' _ _ _ _ _ k1)
  · have j := j.resolve_left (by simp [Ins.common])
    have e : C.add P.E (.seen (fun d => .ask lo hi (x d)) β) = { C.toHist with asks := C.asks ++ [⟨lo, hi, x⟩] } := by
      simp [Pub.add, Pub.news, Pub.vers, Ins.ver]; funext d; cases d <;> rfl
    rw [e] at ih' j
    have le : C.toHist.Le { C.toHist with asks := C.asks ++ [⟨lo, hi, x⟩] } :=
      ⟨List.prefix_rfl, fun _ => id, List.subset_append_left ..⟩
    have wh := fun d => (of_decide_eq_true (o d)).2
    let ky := fun s (h : Hon U) => (h.key (x s)).getD ⟨((C.K s).who _).head (wh s), 0, .zero⟩
    have hk : ∀ σ, Inv P R ET C1 A W σ → σ.h.key (x σ.s) = some (ky σ.s σ.h) := fun σ I => by
      obtain ⟨y, e⟩ : ∃ y, σ.h.key (x σ.s) = some y := by
        have := wh σ.s
        cases e : x σ.s <;> simp only [e, Book.who, Book.owners] at this
        · cases c : (C.K σ.s).notes.lookup ‹Hd›; simp [c] at this
          exact (I.look c).imp fun _ => And.left
        · exact ⟨_, rfl⟩
        · exact absurd rfl this
      simp [ky, e]
    refine via (SimOf.got hk (Sim.bind (Sim.shrink (Sim.weak (showAll (J := fun s _ h => h.key (x s) = some (ky s h)) (R := R)
      (C := { C1 with toHist := { C.toHist with asks := C.asks ++ [⟨lo, hi, x⟩] } }) (l := fun f => .pos (.ask ⟨lo, hi, x⟩ f))
      (List.range' lo (hi - lo)) ⟨adm_ex j, k1.2, k1.3, k1.4, k1.5, k1.6, k1.7, fun r m => (k1.8 r m).mono le fun _ => id,
        fun l m => (k1.9 l m).mono le, k1.10, k1.11⟩ (fun f m => ⟨⟨by simp, ?_, ?_, fun d => ?_⟩, trivial, fun s π h _ j => .nf j⟩)
      fun vs W' _ _ _ k' => (ih' _ _ _ _ _ k').weak fun _ _ I _ => I.1)
      fun σ _ I _ => ⟨I.congr rfl rfl rfl rfl le_rfl rfl rfl, hk σ I⟩) fun τ a => a.mono le)))
    · simp at m ⊢; omega
    · simp at m ⊢; omega
    · have := wh d; show (x d).isOut = false
      cases e : x d <;> first | rfl | exact absurd (by simp only [e, Book.who]) this
  · exact ver u r f (fun _ => rfl) (fun _ _ => rfl) (j.resolve_left (by simp [Ins.common]))
  · exact ver u r f (fun _ => rfl) (fun _ _ => rfl) (j.resolve_left (by simp [Ins.common]))
end PrivacyGame.Recursive
