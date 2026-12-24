import Game.ChangeInvariant
/-! What the invariant gives off Bad; showing one node; calls to H -/
namespace PrivacyGame.PrimeChange
open PrunedLedger Hide
set_option linter.unusedSectionVars false
variable [Dial]
set_option synthInstance.maxSize 4000
variable {U N : Nat} {P : Par} {ω : K Tag Nat → Nat} {n : T → T}
  {C : Pub (sig U)} {A : Aux} {W : List (Loc U × Nat)} {σ : Hid (Hon U) (Id U)}
local notation "G" => sig U
theorem ctx (F : σ.Fix ω tm n) : Ctx ω σ.D σ.ans n := F
theorem Inv.psiD (I : Inv P C A W σ) {t i c} (m : (.co t 1 i, c) ∈ σ.D) : ∃ k p y q a v u j e i', t = e.t ∧ i = i' + 1 ∧
    (.rc k p y q a v, c) ∈ W ∧ (Pos.opn k p y q false).label σ.s σ.π = (.out u j, 0) ∧
    OutAt C.pays σ.s σ.h u e i' (j, false, .inl a, v) ∧ q < e.c.length ∧ e.ψ i' = tm (e.rk (e.act q)) := by
  rcases I.src _ m with ⟨_, _, g, -⟩ | ⟨l, w, g⟩
  · cases g
  generalize hx : Id.co t 1 i = x at g; generalize ha : l.sym _ _ = a at g
  cases g <;> try (cases hx; done)
  rename_i o b
  cases hx
  cases l <;> simp only [Loc.sym, reduceCtorEq, Sym.rc.injEq] at ha
  obtain ⟨g, rfl, rfl, rfl⟩ := ha; exact ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, w, g, o, b.1, b.2.2⟩
theorem Inv.sec0 (I : Inv P C A W σ) (t v) : (.co t 1 0, v) ∉ σ.D := fun m => by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, -, g, -⟩ := I.psiD m; cases g
theorem Inv.sec1 (I : Inv P C A W σ) {u e i j a} (o : OutAt C.pays σ.s σ.h u e i (j, true, a)) (v) :
    (.co e.t 1 (i + 1), v) ∉ σ.D := fun m => by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, c, g, -, -, o', -⟩ := I.psiD m; cases g
  cases I.link.idx o.1 o'.1 c; cases (o.fn o').2.2 rfl
theorem Inv.word (I : Inv P C A W σ) (F : σ.Fix ω tm n) {y d} (m : y ∈ σ.h.notes) (e : n y.2.N.rcm = .w d) :
    ∃ g, y.1 = .given g ∧ y.2.k ≠ 0 := by
  have := I.nts y m
  obtain ⟨g | u | ⟨u, j⟩, y⟩ := y
  · exact ⟨g, rfl, this.choose_spec.2.2.2⟩
  · obtain ⟨_, a, b⟩ := this; exact absurd (isW_iff.2 ⟨_, b ▸ e⟩) ((ctx F).co (I.sec0 _))
  · obtain ⟨_, _, _, a, b⟩ := this; exact absurd (isW_iff.2 ⟨_, b ▸ e⟩) ((ctx F).co (I.sec1 a))
theorem Inv.key_inj (I : Inv P C A W σ) (k : PubOk C A W) (F : σ.Fix ω tm n) {y y'} (m : y ∈ σ.h.notes)
    (m' : y' ∈ σ.h.notes) (a : y.2.a = y'.2.a) (b : y.2.k = y'.2.k) (c : n y.2.N.rcm = n y'.2.N.rcm ∧ n y.2.id = n y'.2.id) : y.1 = y'.1 := by
  obtain ⟨c, c'⟩ := c
  have s := I.nts y m; have s' := I.nts y' m'; have X := ctx F
  have w := fun d => I.word (d := d) F m; have w' := fun d => I.word (d := d) F m'
  obtain ⟨g | u | ⟨u, j⟩, y⟩ := y <;> obtain ⟨g' | u' | ⟨u', j'⟩, y'⟩ := y' <;> simp only [Kind] at *
  · obtain ⟨x, s1, s2, s3, -⟩ := s; obtain ⟨x', t1, t2, t3, -⟩ := s'
    have := X.val s3 (a ▸ b ▸ t3)
    simp only [s2, t2, Note.map, X.w, Tm.w.injEq] at c c'
    cases List.inj_on_of_nodup_map k.gn s1 t1 (by simp only [this, c, c']); rfl
  · obtain ⟨x, -, ⟨s2, -⟩, -⟩ := s; simpa using w' x.1.N.rcm (by rw [← c, s2]; exact X.w _)
  · obtain ⟨x, -, ⟨s2, -⟩, -⟩ := s; simpa using w' x.1.N.rcm (by rw [← c, s2]; exact X.w _)
  · obtain ⟨x, -, ⟨s2, -⟩, -⟩ := s'; simpa using w x.1.N.rcm (by rw [c, s2]; exact X.w _)
  · obtain ⟨e, s1, s2⟩ := s; obtain ⟨e', t1, t2⟩ := s'
    rw [I.link.idx s1 t1 (X.co_eq (s2 ▸ t2 ▸ c)).1]
  · obtain ⟨e, s1, s2⟩ := s; obtain ⟨e', _, _, t1, t2⟩ := s'
    cases (X.co_eq (s2 ▸ t2 ▸ c)).2.2
  · obtain ⟨x, -, ⟨s2, -⟩, -⟩ := s'; simpa using w x.1.N.rcm (by rw [c, s2]; exact X.w _)
  · obtain ⟨e, s1, s2⟩ := s'; obtain ⟨e', _, _, t1, t2⟩ := s
    cases (X.co_eq (s2 ▸ t2 ▸ c.symm)).2.2
  · obtain ⟨e, _, _, s1, s2⟩ := s; obtain ⟨e', _, _, t1, t2⟩ := s'
    obtain ⟨g, -, g'⟩ := X.co_eq (s2 ▸ t2 ▸ c)
    cases g'; cases I.link.idx s1.1 t1.1 g; cases (s1.fn t1).2.2 rfl; rfl
theorem Inv.inj (I : Inv P C A W σ) (k : PubOk C A W) (F : σ.Fix ω tm n) {a x a' x'}
    (i : Int C.pays σ.s σ.h a x) (j : Int C.pays σ.s σ.h a' x') (q : Eqv n x x') : a = a' := by
  have X := ctx F
  cases i with
  | @nf x y f a => cases j with
    | @nf x' y' f' a' =>
      obtain ⟨q1, q2, q3, rfl⟩ := q
      cases x <;> cases x' <;> try (first | (cases a; done) | (cases a'; done))
      · cases I.key_inj k F (look_mem a) (look_mem a') q1 q2 q3; rfl
      · cases a'; exact absurd q2 (I.word F (look_mem a) (q3.1.trans (X.w _))).choose_spec.2
      · cases a; exact absurd q2.symm (I.word F (look_mem a') (q3.1.symm.trans (X.w _))).choose_spec.2
      · cases a; cases a'; simp only [X.w, Tm.w.injEq] at q1 q3; rw [q1, q3.1]
    | _ => exact q.elim
  | cm a => cases j with
    | cm b => obtain ⟨-, g, e, -⟩ := q; cases e; cases I.link.idx a.1 b.1 g; cases (a.fn b).2.2 rfl; rfl
    | _ => first | exact q.elim | simp [Eqv, NT.nf] at q
  | pad a => cases j with
    | pad b => obtain ⟨-, g, e, -⟩ := q; cases e; cases I.link.idx a.1 b.1 g; cases (a.fn b).2.2 rfl; rfl
    | _ => first | exact q.elim | simp [Eqv, NT.nf] at q
  | rc a c => cases j with
    | rc b c' =>
      obtain ⟨g, -, e⟩ := q; cases e; cases I.link.idx a.1 b.1 g; cases (a.fn b).2.2 rfl; cases (a.fn b).1
      rw [act_inj c.1 c'.1 (c.2.1.trans c'.2.1.symm)]
    | _ => exact q.elim
  | A a l => cases j with
    | A b l' => obtain ⟨g, e⟩ := q; cases I.link.idx a b g; cases a.symm.trans b; rw [act_inj l l' e]
    | X b => cases I.link.idx a b q.1; cases a.symm.trans b; exact absurd q.2 (I.link.lt a l)
    | _ => first | exact q.elim | simp [Eqv, NT.nf] at q
  | chg a l => cases j with
    | chg b l' => obtain ⟨g, rfl, e⟩ := q; cases I.link.idx a b g; rfl
    | _ => first | exact q.elim | simp [Eqv, NT.nf] at q
  | X a => cases j with
    | X b => rw [I.link.idx a b q.1]
    | A b l => cases I.link.idx a b q.1; cases a.symm.trans b; exact absurd q.2.symm (I.link.lt a l)
    | _ => first | exact q.elim | simp [Eqv, NT.nf] at q
  | xc a => cases j with
    | xc b => rw [I.link.idx a b q.2.1]
    | _ => first | exact q.elim | simp [Eqv, NT.nf] at q
  | xp a => cases j with
    | xp b => rw [I.link.idx a b q.2.1]
    | _ => first | exact q.elim | simp [Eqv, NT.nf] at q
  | fw a => cases j with
    | fw b => rw [I.link.idx a b q]
    | _ => first | exact q.elim | simp [Eqv, NT.nf] at q
/-- only the cm and the pad of an opened output are open -/
theorem Inv.opened (I : Inv P C A W σ) {a x} (i : Int C.pays σ.s σ.h a x) (o : ¬ Cl σ.D x) :
    ∃ k p y q b v c t i, ∃ z : TE U, ∃ g : Bool, (.rc k p y q b v, c) ∈ W ∧ a = (Loc.pos (.opn k p y q g)).sym σ.s σ.π ∧
      x = .nt g t i (.w b, v) (cond g (tm (z.rk (z.act q))) z.tx) ∧ (.co t 1 i, c) ∈ σ.D ∧
      σ.h.plans.lookup y = some z ∧ q < z.c.length ∧ (g = false → z.sg.isSome) := by
  have key : ∀ (g : Bool) {u e i j o}, OutAt C.pays σ.s σ.h u e i (j, o) → (g = false → e.sg.isSome) → ¬ (∀ v, (.co e.t 1 (i + 1), v) ∉ σ.D) →
      ∃ k p y q b v c t i', ∃ z : TE U, ∃ g' : Bool, (.rc k p y q b v, c) ∈ W ∧
      Sym.lab (.out u j, g.toNat) = (Loc.pos (.opn k p y q g')).sym σ.s σ.π ∧
      Id.nt (U := U) g e.t (i + 1) (e.out i) (e.χ g i) = .nt g' t i' (.w b, v) (cond g' (tm (z.rk (z.act q))) z.tx) ∧ (.co t 1 i', c) ∈ σ.D ∧
      σ.h.plans.lookup y = some z ∧ q < z.c.length ∧ (g' = false → z.sg.isSome) := fun g u e i j o a sg b => by
    obtain ⟨c, m⟩ : ∃ c, (.co e.t 1 (i + 1), c) ∈ σ.D := by simpa using b
    obtain ⟨k, p, y, q, a', v', u', j', e', i', r1, r2, w, l, g', g1, g2⟩ := I.psiD m
    cases r2; cases I.link.idx a.1 g'.1 r1; obtain ⟨rfl, -, d⟩ := a.fn g'; cases d rfl
    refine ⟨k, p, y, q, _, _, c, _, _, e, g, w, ?_, by rw [I.link.out a, ← g2]; cases g <;> rfl, m,
      by rw [(Thing.out.inj (Prod.mk.inj l).1).1]; exact ⟨a.1, g1, sg⟩⟩
    simp only [Loc.sym, Pos.label, Prod.mk.injEq] at l ⊢; rw [l.1]
    split; rfl; simp_all
  cases i with
  | cm a sg => exact key false a (fun _ => sg) o
  | xc | xp => exact absurd (I.sec0 _) o
  | pad a => exact key true a nofun o
  | _ => exact absurd trivial o
theorem Inv.hear (I : Inv P C A W σ) (v) : Inv P C A W (σ.hear v) :=
  ⟨I.link, I.nts, I.dom, I.adr, I.src, I.val, fun o m x m' => (I.box o m x m').imp_right fun g _ a => .tail _ (g a),
    fun v b => (I.chain v b).imp_left (.tail _), I.sg⟩
theorem Inv.cons (I : Inv P C A W σ) {l x v D} (i : Int C.pays σ.s σ.h (l.sym σ.s σ.π) x) (m : (x, v) ∈ D)
    (d : σ.D ⊆ D) (d' : D ⊆ (x, v) :: σ.D) : Inv P C A ((l, v) :: W) { σ with D := D } :=
  ⟨I.link, fun y a => (I.nts y a).mono .rfl (fun _ => id) d, I.dom, fun w j a e => d (I.adr w j a e),
    fun z a => (List.mem_cons.1 (d' a)).elim (fun e => .inr ⟨l, by simp [e], e ▸ i⟩)
      fun a => (I.src z a).imp_right fun ⟨l, b, c⟩ => ⟨l, .tail _ b, c⟩,
    List.forall_mem_cons.2 ⟨⟨x, i, m⟩, fun l a => (I.val l a).imp fun _ b => ⟨b.1, d b.2⟩⟩, I.box,
    fun v b => (I.chain v b).imp_right fun ⟨i, p, y, κ, c, e⟩ => ⟨i, p, y, κ, c, .tail _ e⟩, I.sg⟩
abbrev SimAt (N ω) (C : Pub G) := Sim (η := Hon U) N ω (tm (U := U)) C.toHist.sh (Adm C.toHist)
variable (P C A W) in
abbrev InvJ (J : Bool → List (List Nat) → Hon U → Prop) (σ : Hid (Hon U) (Id U)) : Prop := Inv P C A W σ ∧ J σ.s σ.π σ.h
variable {J : Bool → List (List Nat) → Hon U → Prop}
theorem show1 (k : PubOk C A W) {l : Loc U} (o : l.Ok C.toHist) {x : Bool → Hon U → Id U} {K : Bool → Hon U → Nat → Play Tag}
    (hx : ∀ s π h, Link P C.pays s h (C.K s) C.t π → J s π h → Int C.pays s h (l.sym s π) (x s h))
    (h : ∀ v, SimAt N ω C (fun s h => K s h v) (InvJ P C A ((l, v) :: W) J)) :
    SimAt N ω C (fun s h => shw (tm (x s h)) (K s h)) (InvJ P C A W J) := by
  refine Sim.obs (fun s π => W.find? fun z => z.1.sym s π = l.sym s π) (fun τ a π f => ?_) fun v => ?_
  · have := fun l m => (k.ok l m).1; clear hx h k
    induction W with
    | nil => rfl
    | cons z W ih =>
      simp only [List.find?_cons, Matched.sym a f (this z (.head _)) o, ih fun l m => this l (.tail _ m)]
  cases v with
  | some z =>
    have : ∀ σ, InvJ P C A W J σ → (W.find? fun z => z.1.sym σ.s σ.π = l.sym σ.s σ.π) = some z →
        (x σ.s σ.h, z.2) ∈ σ.D := fun σ i e => by
      obtain ⟨y, a, b⟩ := i.1.val z (List.mem_of_find?_eq_some e)
      have := List.find?_some e
      rw [of_decide_eq_true this] at a
      rwa [(hx _ _ _ i.1.link i.2).fn a]
    exact Sim.det (fun σ n i F => DetOf.shw ((ctx F).hit (this σ i.1 i.2))) ((h z.2).weak fun σ n i _ =>
      ⟨i.1.1.cons (hx _ _ _ i.1.1.link i.1.2) (this σ i.1 i.2) (fun _ a => a) fun _ a => .tail _ a, i.1.2⟩)
  | none =>
    refine Sim.new (fun σ n ⟨⟨I, j⟩, e⟩ F => ?_) h
    have i := hx _ _ _ I.link j
    have no : ∀ z ∈ W, z.1.sym σ.s σ.π ≠ l.sym σ.s σ.π := by simpa using List.find?_eq_none.1 e
    refine ⟨(ctx F).fresh (by_contra fun o => ?_) fun z m q => ?_,
      fun v => ⟨I.cons i (.head _) (fun _ a => .tail _ a) fun _ a => a, j⟩⟩
    · obtain ⟨_, p, y, q, b, v, c, -, -, -, g, w, e, -⟩ := I.opened i o
      obtain ⟨m, w, -⟩ := (k.ok _ w).2.1 g; exact no _ w e.symm
    · rcases I.src z m with ⟨w, j, c, -⟩ | ⟨l', w, i'⟩
      · rw [c] at q; generalize x σ.s σ.h = y at i q; generalize l.sym _ _ = a at i
        cases i <;> exact q
      · exact no _ w (I.inj k F i i' q).symm
theorem PubOk.more (k : PubOk C A W) {W'} (s : W ⊆ W') (g : ∀ l ∈ W', l ∈ W ∨ l.1.Ok C.toHist ∧ RcOk A.ow W l.1) : PubOk C A W' :=
  ⟨k.adm, k.pays, k.bk, k.vr, k.dom, k.spent, k.gn, fun r m => (k.ups r m).mono le_rfl' s,
    fun l m => ((g l m).elim (k.ok l) id).imp_right (·.mono s)⟩
theorem showAll {κ} {l : κ → Loc U} {x : Bool → Hon U → κ → Id U} : ∀ (ks : List κ) {W} {K : Bool → Hon U → List Nat → Play Tag},
    PubOk C A W → (∀ a ∈ ks, (l a).Ok C.toHist ∧ RcOk A.ow W (l a) ∧
      ∀ s π h, Link P C.pays s h (C.K s) C.t π → J s π h → Int C.pays s h ((l a).sym s π) (x s h a)) →
    (∀ vs W', vs.length = ks.length → W ⊆ W' → (∀ z ∈ ks.zip vs, (l z.1, z.2) ∈ W') → PubOk C A W' →
      SimAt N ω C (fun s h => K s h vs) (InvJ P C A W' J)) →
    SimAt N ω C (fun s h => each (fun a => shw (tm (x s h a))) ks (K s h)) (InvJ P C A W J)
  | [], W, _, k, _, h => h [] W rfl (fun _ a => a) nofun k
  | a :: ks, W, K, k, g, h =>
    show1 k (g a (.head _)).1 (g a (.head _)).2.2 fun v => showAll ks (K := fun s h vs => K s h (v :: vs))
      (k.more (fun _ => .tail _) (List.forall_mem_cons.2 ⟨.inr ⟨(g a (.head _)).1, (g a (.head _)).2.1⟩, fun _ => .inl⟩))
      (fun b m => (g b (.tail _ m)).imp_right (.imp_left (·.mono fun _ => .tail _))) fun vs W' e s z k' =>
      h (v :: vs) W' (by simp [e]) (fun _ m => s (.tail _ m)) (List.forall_mem_cons.2 ⟨s (.head _), z⟩) k'
theorem Inv.tx (I : Inv P C A W σ) {u e} (a : σ.h.plans.lookup u = some e) (b : e.sg.isSome) : A.sg.lookup u = some (e.sg.getD 0) := by
  rw [← I.sg, a, Option.bind_some]; cases c : e.sg; rw [c] at b; cases b; rfl
theorem Inv.seal (I : Inv P C A W σ) {l} (g : ∀ u ∈ l.map (·.1), (σ.h.plans.lookup u).isSome) :
    Inv P C { A with sg := A.sg ++ l } W { σ with h := σ.h.seal l } := by
  have k : ∀ {u e}, σ.h.plans.lookup u = some e → (σ.h.seal l).plans.lookup u = some (e.seal (l.lookup u)) := fun a => by rw [seal_look, a]; rfl
  have o : ∀ {u e i x}, OutAt C.pays σ.s σ.h u e i x → OutAt C.pays σ.s (σ.h.seal l) u (e.seal (l.lookup u)) i x := fun a => ⟨k a.1, a.2⟩
  have it : ∀ {a x}, Int C.pays σ.s σ.h a x → Int C.pays σ.s (σ.h.seal l) a x := fun i => by
    cases i with
    | @nf x _ _ a => exact .nf (by cases x <;> exact a)
    | cm a c => exact .cm (seal_some c _ ▸ o a) c
    | chg a c => exact .chg (seal_some c _ ▸ k a) c
    | xc a c => exact .xc (seal_some c _ ▸ k a) c
    | pad a => exact (Int.pad (o a) :)
    | rc b c => exact (Int.rc (o b) (by exact c) :)
    | X a => exact (Int.X (k a) :)
    | xp a => exact (Int.xp (k a) :)
    | A a b => exact (Int.A (k a) (by exact b) :)
    | fw a => exact (Int.fw (k a) :)
  have j := I.link
  refine ⟨⟨by simpa [Hon.seal, Function.comp_def] using j.1, j.2, fun u p e a b => ?_, List.forall_mem_map.2 j.4, j.5,
    fun u p e a b => let g := j.6 u p e a b; ⟨g.1, g.2, g.3⟩, j.7, j.8⟩, fun y m => ?_, I.dom, I.adr,
    fun z m => (I.src z m).imp_right fun ⟨x, a, b⟩ => ⟨x, a, it b⟩, fun z m => (I.val z m).imp fun _ => .imp_left it, I.box, I.chain,
    fun u => ?_⟩
  · obtain ⟨e, c⟩ := j.ex a; cases b.symm.trans (k c); exact (j.3 u p e a c).imp_left fun g => ⟨g.1, g.2, g.3⟩
  · have := I.nts y m
    obtain ⟨_ | _ | _, y⟩ := y
    exacts [this, let ⟨_, a, b⟩ := this; ⟨_, k a, b⟩, let ⟨e, i, x, a, b⟩ := this; ⟨_, i, x, o a, b⟩]
  · simp only [seal_look, List.lookup_append, ← I.sg]
    cases c : σ.h.plans.lookup u; swap; rfl
    exact (look_none.2 fun m => by simpa [c] using g u m).symm
/-- H answers alike on both sides -/
theorem ask_det (k : PubOk C A W) (t) (a : List Nat) : ∃ v, ∀ σ n,
    Inv P C A W σ → σ.Fix ω tm n → n (.h t (a.map .w)) = .w v := by
  have args : ∀ {σ : Hid (Hon U) (Id U)} {n t i ψ r b v z}, σ.Fix ω tm n → (.co t 1 i, ψ) ∈ σ.D → n z = .w r →
      [coin .h (zT t) 1 i, .w b, ((v : Nat) : T), z].map n = [ψ, b, v, r].map .w := fun F a b => by
    simp only [List.map_cons, List.map_nil, cast_w, (ctx F).w]
    rw [← (ctx F).hit a, ← b]; rfl
  by_cases c : ∃ i p y q b v ψ r m, ∃ g : Bool, (.rc i p y q b v, ψ) ∈ W ∧ (cond g ((.A y q, r) ∈ W) (A.sg.lookup y = some r)) ∧
      (.pos (.opn i p y q g), m) ∈ W ∧ t = tagOf g ∧ a = [ψ, b, v, r]
  · obtain ⟨i, p, y, q, b, v, ψ, r, m, g, w1, w2, w3, rfl, rfl⟩ := c
    refine ⟨m, fun σ n I F => ?_⟩
    have X := ctx F
    obtain ⟨x1, i1, d1⟩ := I.val _ w1; obtain ⟨x3, i3, d3⟩ := I.val _ w3
    simp only [Loc.sym, Pos.label] at i1 i3
    cases ho : ((p σ.s).opn (slotAt σ.π i q)).isSome <;> rw [ho] at i1 i3 <;> cases i1
    rename_i e j o c
    have es : g = false → e.sg = some r := fun c => by subst c; have := I.sg y; rwa [o.1, show _ = some r from w2] at this
    have d2 : n (e.χ g j) = .w r := by
      cases g
      · simp only [TE.χ, TE.tx, es rfl]; exact X.w _
      · obtain ⟨x2, i2, d2⟩ := I.val _ w2; cases i2.fn (.A o.1 c.1); exact (congrArg n c.2.2).trans (X.hit d2)
    obtain rfl : x3 = .nt g e.t (j + 1) (e.out j) (e.χ g j) := by cases g; exacts [i3.fn (.cm o (by rw [es rfl]; rfl)), i3.fn (.pad o)]
    rw [← X.hit d3, I.link.out o]
    exact X.F.congr (x := .h _ _) (y := .h _ _) ⟨rfl, (X.F.ws _).trans (args F d1 d2).symm⟩
  refine ⟨ω (.call t a), fun σ n I F => ?_⟩
  have X := ctx F
  refine X.F.opn _ _ a (miss fun z mz t s => c ?_) (X.F.ws a)
  have op : ¬ Cl σ.D z.1 := fun o => X.closed o (s.opened (by
    rw [opened_map, X.F.ws]; intro y m; obtain ⟨v, _, rfl⟩ := List.mem_map.1 m; trivial))
  rcases I.src z mz with ⟨w, k, e, -⟩ | ⟨l, -, i⟩
  · rw [e] at op; exact absurd trivial op
  obtain ⟨_, p, y, q, b, v, c, e, j, z', g, w, -, f, d, i'⟩ := I.opened i op
  obtain ⟨m, w3, -⟩ := (k.ok _ w).2.1 g
  obtain ⟨r, w2, d2⟩ : ∃ r, cond g ((.A y q, r) ∈ W) (A.sg.lookup y = some r) ∧
      n (cond g (tm (z'.rk (z'.act q))) z'.tx) = .w r := by
    cases g
    · exact ⟨_, I.tx i'.1 (i'.2.2 rfl), X.w _⟩
    · obtain ⟨r, w2⟩ := (k.ok _ w).2.2; obtain ⟨x2, i2, d2⟩ := I.val _ w2; cases i2.fn (.A i'.1 i'.2.1); exact ⟨r, w2, X.hit d2⟩
  rw [f] at s
  exact ⟨_, p, y, q, b, v, c, r, m, g, w, w2, w3, s.1, List.map_injective_iff.2 (fun _ _ => Tm.w.inj)
    (((X.F.ws _).symm.trans s.2).trans (args F d d2))⟩
theorem asks (k : PubOk C A W) : ∀ (D : List Call) (l : List Nat) {K : Bool → Hon U → List Nat → Play Tag},
    (∀ vs, SimAt N ω C (fun s h => K s h vs) fun σ => Inv P C A W σ ∧ vs ++ l ⊆ σ.ans) →
    SimAt N ω C (fun s h => each (fun c : Call => (Play.ask c.1 c.2 : M Nat)) D (K s h))
      fun σ => Inv P C A W σ ∧ l ⊆ σ.ans
  | [], _, _, h => h []
  | c :: D, l, K, h => by
    obtain ⟨v, g⟩ := ask_det (P := P) (ω := ω) k c.1 c.2
    exact Sim.ask (fun σ n i F => ⟨g σ n i.1 F, i.1.hear v, List.cons_subset_cons v i.2⟩)
      (asks k D (v :: l) (K := fun s h vs => K s h (v :: vs)) fun vs => (h (v :: vs)).weak
        fun σ n i _ => ⟨i.1, fun _ m => i.2 (List.perm_middle.symm.subset m)⟩)
theorem simEach {α β} {f : Bool → Hon U → α → M β} {Q : List (Loc U × Nat) → α → β → Prop}
    (mono : ∀ W W' a b, W ⊆ W' → Q W a b → Q W' a b) : ∀ (l : List α) {W} {K : Bool → Hon U → List β → Play Tag},
    (∀ a ∈ l, ∀ W (K : Bool → Hon U → β → Play Tag), PubOk C A W → (∀ b W', W ⊆ W' → Q W' a b → PubOk C A W' →
      SimAt N ω C (fun s h => K s h b) (InvJ P C A W' J)) →
      SimAt N ω C (fun s h => f s h a (K s h)) (InvJ P C A W J)) → PubOk C A W →
    (∀ bs W', W ⊆ W' → List.Forall₂ (Q W') l bs → PubOk C A W' →
      SimAt N ω C (fun s h => K s h bs) (InvJ P C A W' J)) →
    SimAt N ω C (fun s h => each (f s h) l (K s h)) (InvJ P C A W J)
  | [], W, _, _, k, h => h [] W (fun _ => id) .nil k
  | a :: l, W, K, g, k, h => g a (.head _) W (fun s h b => each (f s h) l fun bs => K s h (b :: bs)) k
      fun b _ s q k' => simEach mono l (fun a m => g a (.tail _ m)) k' fun bs W2 s' q' k2 =>
        h (b :: bs) W2 (List.Subset.trans s s') (.cons (mono _ _ _ _ s' q) q') k2
end PrivacyGame.PrimeChange
