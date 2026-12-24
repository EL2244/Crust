import InBand.RecursiveBuildFailure
import InBand.RecursiveServedShape
/-! Naming payments; showing all that a seen version or a Build shows -/
namespace PrivacyGame.Recursive
open PrunedLedger Hide
set_option synthInstance.maxSize 4000
variable {U N : Nat} {P : Params} {S : PrunedLedger.Scheme Nat} {R : Pubr} {rs : List Nat} {ω : K Tag Nat → Nat} {n : T → T}
  {C : Pub (sig U)} {A : Aux} {W : List (Loc U × Nat)} {σ : Hid (Hon U) (Id U)}
local notation "G" => sig U
local notation "ET" => envT S rs
local notation "tt" => tm P (envT S rs)
variable {t : Bool → Bool} {κ : Bool → Ans (sig U) × Hon U × Aux → Play Tag}
theorem perm_sl {l c : List Nat} (p : l.Perm (List.range c.length)) (d : c.Nodup) :
    (perm (l.map (c.getD · 0))).map (l.getD · 0) = perm c := by
  have len : l.length = c.length := by simpa using p.length_eq
  obtain ⟨τ, k, e⟩ := permOf (n := c.length) (f := (l.getD · 0)) (by rw [← len, map_getD, len]; exact p)
  have : l.map (c.getD · 0) = relabel τ c := by
    conv_lhs => rw [← map_getD l, len, List.map_map]
    exact List.map_congr_left fun i m => by simp only [Function.comp, e i (List.mem_range.1 m)]
  rw [this, ← perm_relabel k d]
  exact List.map_congr_left fun i m => (e i (by simpa using (perm_perm _).subset m)).symm
theorem sim_name {𝓑 u} {p : Pay G} {K : Bool → Hon U → Play Tag} (ok : ∀ l ∈ W, l.1.Ok C.toHist)
    (nw : C.pays.lookup u = none) (w : ∀ d, (C.K d).pays.lookup u = some (p d) ∧ Shape P R (p d) ∧ (p d).slots.length = p.n)
    (rel : Sim N ω tt (C.toHist.sh ++ [(p.n, fun _ => 0)]) 𝓑 K (Inv P R ET { C with pays := C.pays ++ [(u, p)] } A W)) :
    Sim N ω tt C.toHist.sh 𝓑 (fun s h => nameT s (t s) ET [(u, p)] h (K s)) (Inv P R ET C A W) := by
  let en := fun h : Hon U => planOf p u h.pend
  have he : ∀ σ, Inv P R ET C A W σ → σ.h.pend.lookup u = some (en σ.h) := fun σ I => by
    obtain ⟨e, g⟩ := Option.isSome_iff_exists.1 (I.link.has _ _ (w σ.s).1 (w σ.s).2.1); simp [en, planOf, g]
  have no : ∀ σ, Inv P R ET C A W σ → ∀ e, σ.h.Has e → e.z ≠ (en σ.h).z := fun σ I e ⟨u', m⟩ g => by
    obtain ⟨e0, a, b⟩ := I.link.src _ m
    cases I.link.zi _ a _ (look_mem (he σ I)) (b.symm.trans g)
    exact look_none.1 nw (I.link.keys ▸ List.mem_map.2 ⟨_, m, rfl⟩)
  have sec : ∀ σ, Inv P R ET C A W σ → ∀ D n r i, (r = 0 ∨ r = 7 ∧ i = 0) → Hid.Fix ω tt { σ with D := D } n →
      (∀ e e', (σ.h.Has e ∨ e = en σ.h) → (σ.h.Has e' ∨ e' = en σ.h) →
        Same n (e.co ET 7 0) (e'.co ET 7 0) → e = e') →
      (∀ y ∈ D, y ∈ σ.D ∨ ∃ r' i', y.1 = .co (en σ.h) r' i' ∧ (r' = 0 ∨ r' = 7 ∧ i' = 0) ∧ (r', i') ≠ (r, i)) →
      Hide.Sec n (tt (.co (en σ.h) r i)) := fun σ I D n r i hr F inj g => by
    have X : Ctx P S rs ω (fun e => σ.h.Has e ∨ e = en σ.h) D σ.ans n := by
      refine ⟨F, fun y m => ?_, inj⟩
      · rcases g y m with m | ⟨r', i', e, t, -⟩
        · exact (I.wf y m).mono fun _ => .inl
        · rw [e]; exact ⟨.inr rfl, by omega⟩
    refine X.fresh ⟨.inr rfl, by omega⟩ (X.closed (by simp [Id.tag])) fun ⟨z, u⟩ m q => ?_
    obtain rfl := q.eq (.inl (by simp [Id.tag]))
    rcases g _ m with m | ⟨r', i', e, -, t⟩
    · exact no σ I _ (I.wf _ m).1 rfl
    · cases e; exact t rfl
  let e1 := fun s h mask (c : List Nat) => ({ en h with dec := decT mask ((sl (p s)).map (c.getD · 0)) } : Entry U T)
  let co := fun s (e : Entry U T) j => Id.co e 0 ((sl (p s)).idxOf j)
  simp only [nameT]
  refine SimOf.got (a := fun _ h => en h) he (Sim.bind (Sim.dec ?_))
  refine Sim.new (x := fun s h => .co (en h) 7 0)
    (J := fun v σ' => ∃ σ, Inv P R ET C A W σ ∧ σ' = σ.add (.co (en σ.h) 7 0) v) (fun σ n I F => ?_)
    fun mask => Sim.plan (x := fun s h => co s (en h)) (p := K)
      (upd := fun s h c => { h with plans := h.plans ++ [(u, e1 s h mask c)] })
      (I' := fun σ' => ∃ σ c, Inv P R ET C A W σ ∧ c.length = p.n ∧ σ' = ⟨σ.s, σ.π ++ [c],
        { σ.h with plans := σ.h.plans ++ [(u, e1 σ.s σ.h mask c)] }, ext (co σ.s (en σ.h)) c ++
          (.co (en σ.h) 7 0, mask) :: σ.D, σ.ans⟩) ?_ ?_ (rel.move ?_)
  · have X := I.ctx F
    have nw : ∀ e, σ.h.Has e → ¬ Same n (e.co ET 7 0) ((en σ.h).co ET 7 0) := fun e ⟨u', m⟩ s => by
      obtain ⟨e0, a, b⟩ := I.link.src _ m
      obtain ⟨-, i, -, c⟩ := I.link.z _ a; obtain ⟨-, j, -, d⟩ := I.link.z _ (look_mem (he σ I))
      have s : n e.z = n (en σ.h).z := (List.cons.inj (List.cons.inj s.2).2).1
      refine no σ I e ⟨_, m⟩ ?_
      rw [show e.z = _ from b.trans c, show (en σ.h).z = _ from d] at s ⊢; rwa [X.atom, X.atom] at s
    refine ⟨sec σ I σ.D n 7 0 (by simp) F ?_ fun _ => .inl, fun v => ⟨σ, I, rfl⟩⟩
    rintro e e' (m | rfl) (m' | rfl) s
    exacts [X.inj e e' m m' s, absurd s (nw e m), absurd s.symm' (nw e' m'), rfl]
  · rintro _ c n ⟨σ, I, rfl⟩ lt F
    refine sec σ I _ n 0 _ (.inl rfl) F (mask_inj F ?_) fun y m => ?_
    · rintro e (m | rfl)
      · exact (I.msk e m).imp fun _ g => List.mem_append_right _ (.tail _ g)
      · exact ⟨mask, List.mem_append_right _ (.head _)⟩
    rcases List.mem_append.1 m with m | m
    · obtain ⟨i, lt', e⟩ := mem_ext m
      refine .inr ⟨0, _, e, .inl rfl, fun g => ?_⟩
      have := (List.idxOf_inj ((sl_perm _).symm.subset (List.mem_range.2 (by
        rw [(w _).2.2]; exact lt'.trans lt)))).1 (Prod.mk.inj g).2
      omega
    · rcases List.mem_cons.1 m with rfl | m
      · exact .inr ⟨7, 0, rfl, by simp, by simp⟩
      · exact .inl m
  · rintro _ c ⟨σ, I, rfl⟩ lc; exact ⟨σ, c, I, lc, rfl⟩
  · rintro _ n ⟨σ, c, I, lc, rfl⟩ F
    have nd : c.Nodup := by
      have := (List.nodup_cons.1 F.nodup).2
      simp only [Hid.L, ext, List.map_append, List.map_reverse, List.map_map, Function.comp_def] at this
      simpa using (List.nodup_append.1 this).1
    generalize hg : e1 σ.s σ.h mask c = e
    refine ⟨_, ext (co σ.s e) c ++ (.co e 7 0, mask) :: σ.D, ?_, by
      simp only [Hid.L, ext, List.map_append, List.map_reverse, List.map_map, List.map_cons, ← hg]; rfl, fun _ _ g => g⟩
    have s1 : σ.D ⊆ ext (co σ.s e) c ++ (.co e 7 0, mask) :: σ.D := fun _ m => List.mem_append_right _ (.tail _ m)
    have gr : Grow C.pays (C.pays ++ [(u, p)]) σ.h { σ.h with plans := σ.h.plans ++ [(u, e)] } := ⟨look_app, look_app, id⟩
    have l := I.link
    have sy : ∀ z ∈ W, z.1.sym σ.s (σ.π ++ [c]) = z.1.sym σ.s σ.π := fun z m => sym_app (ok z m) l.lenπ c
    have hs : Hon.Has { σ.h with plans := σ.h.plans ++ [(u, e)] } e := ⟨u, by simp⟩
    refine ⟨⟨by simp [l.keys], by simp [l.lenπ], fun u' p' e' a b => ?_,
      List.forall_mem_append.2 ⟨l.src, List.forall_mem_singleton.2 ⟨_, look_mem (he σ I), hg ▸ rfl⟩⟩, l.has,
      fun u p e a b => let g := l.pend u p e a b; ⟨g.1, g.2, g.3⟩, l.z, l.zi, l.eb⟩,
      fun y m => (I.nts y m).mono gr (fun _ => id) s1, I.dom, fun w i a e => s1 (I.adr w i a e),
      List.forall_mem_append.2 ⟨fun z m => ?_, List.forall_mem_cons.2 ⟨.inl (.inr (.inl ⟨e, hs, .inl rfl⟩)),
        fun z m => (I.src z m).imp (.imp_right (.imp_left fun ⟨e, ⟨u, a⟩, b⟩ => ⟨e, ⟨u, List.mem_append_left _ a⟩, b⟩))
          fun ⟨x, a, b⟩ => ⟨x, a, sy _ a ▸ b.mono gr⟩⟩⟩,
      fun x m => (I.val x m).imp fun _ g => ⟨sy _ m ▸ g.1.mono gr, s1 g.2⟩,
      fun e' ⟨u', m⟩ => (List.mem_append.1 m).elim (fun m => (I.msk e' ⟨_, m⟩).imp fun _ g => s1 g) fun m => by
        cases List.mem_singleton.1 m; exact ⟨mask, List.mem_append_right _ (.head _)⟩, I.box, I.chain,
      I.x.mono gr id id (fun _ => id) (fun _ => id) fun y m => by
        rcases List.mem_append.1 (List.append_assoc .. ▸ m) with m | m
        exacts [⟨y, m, rfl, rfl⟩, by
          cases List.mem_singleton.1 m; exact ⟨_, List.mem_append_left _ (look_mem (he σ I)), rfl, hg ▸ rfl⟩]⟩
    · rcases look_cases a with a | ⟨-, a⟩
      · obtain ⟨e0, b0⟩ := l.ex a; cases b.symm.trans (look_app b0)
        obtain ⟨g, o⟩ := l.ent u' p' _ a b0
        have := l.lenπ ▸ (List.getElem?_eq_some_iff.1 (look_idx a)).1
        refine ⟨⟨g.1, g.2, g.3⟩, o.trans ?_⟩
        rw [List.map_append, List.idxOf_append_of_mem (a := u') (List.mem_map.2 ⟨_, look_mem a, rfl⟩)]
        simp [List.getD, List.getElem?_append_left this]
      · obtain ⟨rfl, rfl⟩ := look_one a
        cases b.symm.trans (look_new (look_none.2 (l.keys ▸ look_none.1 nw)))
        have g := l.pend _ _ _ (w σ.s).1 (he σ I)
        subst hg
        refine ⟨⟨g.1, g.2, g.3⟩, ?_⟩
        have := order_eq (H := Tm.h) (K := (ET).K (en σ.h).a) (q := (en σ.h).q) (z := (en σ.h).z)
          (dec := decT mask ((sl (p' σ.s)).map (c.getD · 0))) (c := (sl (p' σ.s)).map (c.getD · 0))
          (by rw [List.length_map, (sl_perm _).length_eq, List.length_range, g.len])
          fun i _ => (decT_coin ..).trans (by rw [if_neg (by omega)]; simp)
        rw [List.map_append, List.idxOf_append_of_notMem (look_none.1 nw),
          show (σ.π ++ [c]).getD _ [] = c by simp [← l.lenπ],
          ← perm_sl (l := sl (p' σ.s)) (by rw [lc, ← (w σ.s).2.2]; exact sl_perm _) nd, ← this, List.map_map]; rfl
    · obtain ⟨i, -, g⟩ := mem_ext m; exact .inl (.inr (.inl ⟨e, hs, .inr ⟨_, g⟩⟩))
theorem sim_names {𝓑} {K : Bool → Hon U → Play Tag} : ∀ (l : List (Nat × Pay G)) {C : Pub G}, (∀ l ∈ W, l.1.Ok C.toHist) →
    (l.map (·.1)).Nodup → (∀ x ∈ l, C.pays.lookup x.1 = none ∧
      ∀ d, (C.K d).pays.lookup x.1 = some (x.2 d) ∧ Shape P R (x.2 d) ∧ (x.2 d).slots.length = x.2.n) →
    Sim N ω tt (Hist.sh { C.toHist with pays := C.pays ++ l }) 𝓑 K (Inv P R ET { C with pays := C.pays ++ l } A W) →
    Sim N ω tt C.toHist.sh 𝓑 (fun s h => nameT s (t s) ET l h (K s)) (Inv P R ET C A W)
  | [], _, _, _, _, h => by simp only [List.append_nil] at h; exact h
  | x :: l, C, ok, nd, w, h => by
    have := sim_names l (C := { C with pays := C.pays ++ [x] })
      (fun z m => (ok z m).mono (H' := ⟨_, _, _⟩) ⟨List.prefix_append .., fun _ => id, fun _ => id⟩) (List.nodup_cons.1 nd).2
      (fun z m => ⟨look_none.2 (by
        simpa using ⟨by simpa using look_none.1 (w z (.tail _ m)).1, fun e => (List.nodup_cons.1 nd).1
          (List.mem_map.2 ⟨z, m, e⟩)⟩), (w z (.tail _ m)).2⟩) (by simpa using h)
    refine (sim_name (t := t) ok (w x (.head _)).1 (w x (.head _)).2 (by simpa [Hist.sh] using this)).mono
      fun σ _ I _ => ⟨I, fun _ _ g => ?_⟩
    simp only [nameT] at g ⊢
    cases e : σ.h.pend.lookup x.1 <;> rw [e] at g <;> exact g
theorem sim_reveal {C0 : Pub G} {q β ℓ vs out tst} (k : PubOk P C A W) (hH : C.toHist = C0.toHist) (hL : C.L = C0.L)
    (hK : ∀ d, (C.K d).pays = (C0.pre d q).pays) (j : J (C0.add P.E q) β)
    (pc : ∀ y ∈ C0.vers false q, ∃ p ∈ (C0.add P.E q).pays.lookup y.u, ∀ d, Shape P R (p d))
    (hv : ∀ y ∈ vs, y ∈ (C0.add P.E q).forms ∧ y.u ∈ (C0.vers false q).map (·.u) ∧ ∀ d, ∃ z ∈ (C.K d).vers, z.u = y.u ∧ z.f = y.f)
    (ht : ∀ W' ys σ n, Ext W W' → PubOk P { C with toHist := C0.add P.E q } A W' → List.Forall₂ (Shown P (C0.add P.E q) W') vs ys →
      Inv P R ET { C with toHist := C0.add P.E q } A W' σ → σ.Fix ω tt n → tst ys = true)
    (ih : ∀ x os A' W', PubOk P { C with toHist := C0.add P.E q } A' W' → SimAt N ω P S rs { C with toHist := C0.add P.E q }
      (fun s h => κ s (.sent [] x os false, h, A')) (Inv P R ET { C with toHist := C0.add P.E q } A' W')) :
    SimAt N ω P S rs C (fun s h => revealT P R s (t s) ET C0 q ℓ vs out tst h A (κ s)) (Inv P R ET C A W) := by
  have le : C.toHist.Le (C0.add P.E q) := hH ▸ C0.le_add _ q
  have nw : ∀ x ∈ C0.news q, C.pays.lookup x.1 = none ∧
      ∀ d, (C.K d).pays.lookup x.1 = some (x.2 d) ∧ Shape P R (x.2 d) ∧ (x.2 d).slots.length = Pay.n x.2 := fun x m => by
    obtain ⟨a, b, c⟩ := mem_news m
    obtain ⟨y, a, e⟩ := List.mem_map.1 a
    obtain ⟨p, f, g⟩ := pc y a; cases (news_look m).symm.trans (e ▸ f)
    exact ⟨hH ▸ b, fun d => ⟨hK d ▸ c d, g d, by cases d; exacts [rfl, (j.1.perm (look_mem f)).1]⟩⟩
  have k2 : PubOk P { C with toHist := C0.add P.E q } A W :=
    ⟨adm_ex j, fun u p a => (look_cases a).elim (fun a => k.pays u p (hH ▸ a)) fun a =>
      ⟨((nw _ (look_mem a.2)).2 false).2.1.1, fun d => let g := (nw _ (look_mem a.2)).2 d; ⟨g.2.2, g.1⟩⟩, k.bk, k.vr, k.dom,
      fun u m => (k.spent u m).imp fun _ g => ⟨le.look g.1, g.2⟩, k.gn, fun r m => (k.ups r m).mono le fun _ => id,
      fun l m => (k.ok l m).mono le, k.rc, k.ek⟩
  have at' : ∀ u ∈ (C0.vers false q).map (·.u), ∃ i p, (C0.add P.E q).At i u p := fun u m => by
    obtain ⟨y, a, rfl⟩ := List.mem_map.1 m; obtain ⟨p, f, -⟩ := pc y a; exact ⟨_, p, f, rfl⟩
  have hc : ∀ s, ∀ y ∈ C0.vers false q, ∀ p ∈ (C0.add P.E q).pays.lookup y.u, Shape P R (p s) := fun s y a p f => by
    obtain ⟨p', f', g⟩ := pc y a; cases f.symm.trans f'; exact g s
  simp only [revealT, if_pos (hc _), ← hL]
  refine Sim.shrink (𝓑' := Adm (C0.add P.E q)) (Sim.bind (sim_names _ k.ok (news_nodup ..) nw ?_)) fun τ a => a.mono le
  rw [hH]
  refine Sim.weak (Sim.bind (simEach (C := { C with toHist := C0.add P.E q }) (J := fun _ _ _ => True) (R := R)
    (Q := fun W y (b : Form × Box) => Shown P (C0.add P.E q) W y b.1 ∧ ∃ an tx, b.2 = boxOf P b.1 an tx)
    Ext.rfl' Ext.trans' (fun _ _ _ _ s g => ⟨g.1.mono le_rfl' s.1, g.2⟩) vs (fun y m W K k' ih => ?_) k2
    fun ys W1 s1 q1 k1 => Sim.detB (a := ()) (fun σ n I F => by
      rw [ht W1 _ σ n s1 k1 (List.forall₂_map_right_iff.2 (q1.imp fun _ _ => And.left)) I.1 F]; exact .pure rfl) (Sim.bind
      (simEach (Q := fun _ _ _ => True) (Le := (· ⊆ ·)) (fun _ _ => id) (fun _ _ _ => List.Subset.trans) (fun _ _ _ _ _ => id) _
        (fun u m W K k' ih => ?_) k1 fun os W2 s2 _ k3 => ?_))))
    fun σ _ I _ => ⟨⟨I.1, I.2, I.3, I.4, I.5, I.6, I.7, I.8, I.9, I.10⟩, trivial⟩
  · obtain ⟨i, p, a⟩ := at' _ (hv y m).2.1
    refine sim_show k' a (hv y m).1 (fun d => ?_) ih
    obtain ⟨z, b, c, e⟩ := (hv y m).2.2 d
    obtain ⟨p', f, g⟩ := k.vr d z b
    cases f.symm.trans (c ▸ ((k2.pays _ p a.1).2 d).2); exact e ▸ g
  · obtain ⟨i, p, a⟩ := at' _ m; exact sim_open k' a fun b W' s _ => ih b W' s trivial
  have q2 := List.forall₂_iff_zip.1 q1
  refine (ih _ _ ⟨A.gv, A.ups ++ vs.zip (ys.map (·.1)), ⟨ys.flatMap (·.2.v) ++ A.B.v, ys.flatMap (·.2.s) ++ A.B.s⟩, A.enc⟩ W2
    ⟨k3.1, k3.2, k3.3, k3.4, k3.5, k3.6, k3.7, List.forall_mem_append.2 ⟨k3.8, fun r m => ?_⟩,
    k3.9, k3.10, k3.11⟩).weak fun σ _ ⟨I, _⟩ _ => ⟨I.1, I.2, I.3, I.4, I.5, I.6, I.7, List.forall_mem_append.2 ⟨fun x m => ?_,
      fun x m => (I.box x m).imp_left fun ⟨r, b, c⟩ => ⟨r, List.mem_append_left _ b, c⟩⟩, I.9, List.forall_mem_append.2
      ⟨fun x m => ?_, fun x m => (I.x.sb x m).imp_left fun ⟨r, b, c⟩ => ⟨r, List.mem_append_left _ b, c⟩⟩, I.x.en, I.x.pk, I.x.lnd⟩
  · rw [List.zip_map_right] at m; obtain ⟨z, m', rfl⟩ := List.mem_map.1 m
    exact (q2.2 m').1.mono le_rfl' s2
  all_goals
    obtain ⟨b, m, c⟩ := List.mem_flatMap.1 m
    obtain ⟨y, m⟩ := zip_ex q2.1 m
    have m' : (y, b) ∈ vs.zip ys := by rw [← List.zip_swap]; exact List.mem_map_of_mem m
    obtain ⟨-, an, tx, e⟩ := q2.2 m'
    rw [e] at c
  swap; exact .inl ⟨(y, b.1), List.mem_append_right _ (List.zip_map_right ▸ List.mem_map_of_mem m'), tx, c⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 c
    exact .inl ⟨(y, b.1), List.mem_append_right _ (List.zip_map_right ▸ List.mem_map_of_mem m'), j, List.mem_range.1 hj, rfl⟩
end PrivacyGame.Recursive
