import InBand.RecursiveInvariant
import PrunedLedger.PairedGame
/-! What the invariant gives off Bad; showing one node; calls to H -/
namespace PrivacyGame.Recursive
open PrunedLedger Hide
set_option synthInstance.maxSize 4000
variable {U N : Nat} {P : Params} {S : PrunedLedger.Scheme Nat} {R : Pubr} {rs : List Nat} {ω : K Tag Nat → Nat} {n : T → T}
  {C : Pub (sig U)} {A : Aux} {W : List (Loc U × Nat)} {σ : Hid (Hon U) (Id U)}
local notation "G" => sig U
local notation "ET" => envT S rs
local notation "tt" => tm P (envT S rs)
theorem Inv.wf (I : Inv P R ET C A W σ) : ∀ y ∈ σ.D, y.1.Wf σ.h.Has := fun y m => by
  rcases I.src y m with (⟨a, e⟩ | ⟨e, g, c | ⟨i, c⟩⟩ | ⟨w, k, e, -⟩) | ⟨l, -, i⟩
  · rw [e]; trivial
  · rw [c]; exact ⟨g, by simp⟩
  · rw [c]; exact ⟨g, by simp⟩
  · rw [e]; trivial
  · exact i.wf
theorem Inv.ctx (I : Inv P R ET C A W σ) (F : σ.Fix ω tt n) : Ctx P S rs ω σ.h.Has σ.D σ.ans n :=
  mkCtx I.msk I.wf F
theorem Int.rc_inv {ps s h a} {e : Entry U T} {i} (t : Int ps s h a (rcId e i)) :
    ∃ u j i' b v, i = some i' ∧ a = .rc (.out u j, 0) b v ∧ OutAt ps s h u e i' (j, false, .inl b, v) := by
  generalize hx : rcId e i = x at t
  cases t <;> try (cases i <;> simp [rcId, NT.nf] at hx; done)
  obtain ⟨rfl, rfl⟩ := rc_inj hx; exact ⟨_, _, _, _, _, rfl, rfl, ‹_›⟩
theorem Inv.rcD (I : Inv P R ET C A W σ) {e i c} (m : (rcId e i, c) ∈ σ.D) : ∃ k p y q a v u j i', i = some i' ∧
    (.rcm k p y q a v, c) ∈ W ∧ (Pos.opn k p y q false).label σ.s σ.π = (.out u j, 0) ∧
    OutAt C.pays σ.s σ.h u e i' (j, false, .inl a, v) := by
  rcases I.src _ m with g | ⟨l, w, t⟩
  · cases i <;> simp [Coin, rcId] at g
  · obtain ⟨u, j, i', b, v, rfl, g, o⟩ := t.rc_inv
    cases l <;> simp only [Loc.sym, reduceCtorEq, Sym.rc.injEq] at g
    obtain ⟨g, rfl, rfl⟩ := g; exact ⟨_, _, _, _, _, _, u, j, i', rfl, w, g, o⟩
theorem Inv.rcSec (I : Inv P R ET C A W σ) (F : σ.Fix ω tt n) {e i} (m : σ.h.Has e)
    (no : ∀ c, (rcId e i, c) ∉ σ.D) : Hide.Sec n (tt (rcId e i)) := by
  have w := rc_wf («G» := σ.h.Has) (i := i) m
  refine (I.ctx F).fresh w.1 ((I.ctx F).closed (by simp [w.2])) fun ⟨z, v⟩ mz g => ?_
  obtain rfl := g.eq (.inl (by simp [w.2])); exact no v mz
theorem Inv.sec0 (I : Inv P R ET C A W σ) (F : σ.Fix ω tt n) {e} (m : σ.h.Has e) : Hide.Sec n (tt (rcId e none)) :=
  I.rcSec F m fun c m => by obtain ⟨_, _, _, _, _, _, _, _, _, g, -⟩ := I.rcD m; cases g
theorem Inv.sec1 (I : Inv P R ET C A W σ) (F : σ.Fix ω tt n) {u e i j a}
    (o : OutAt C.pays σ.s σ.h u e i (j, true, a)) : Hide.Sec n (tt (rcId e (some i))) :=
  I.rcSec F (has_of o.1) fun c m => by
    obtain ⟨_, _, _, _, _, _, _, _, _, g, -, -, o'⟩ := I.rcD m; cases g
    cases I.link.idx o.1 o'.1; cases (o.fn o').2.2 rfl
theorem Inv.rc_eq (I : Inv P R ET C A W σ) (F : σ.Fix ω tt n) {e e' i i'} (m : σ.h.Has e) (m' : σ.h.Has e')
    (g : n (tt (rcId e i)) = n (tt (rcId e' i'))) : e = e' ∧ i = i' := by
  have w := rc_wf («G» := σ.h.Has) (i := i) m
  have w' := rc_wf («G» := σ.h.Has) (i := i') m'
  exact rc_inj (((I.ctx F).eqv0 w.1 w'.1 (by simp [w.2]) (by simp [w'.2]) g).eq (.inl (by simp [w.2])))
theorem Inv.word (I : Inv P R ET C A W σ) (F : σ.Fix ω tt n) {y d} (m : y ∈ σ.h.notes) (e : n y.2.N.rcm = .w d) :
    ∃ g, y.1 = .given g ∧ y.2.k ≠ 0 := by
  have := I.nts y m
  obtain ⟨g | u | ⟨u, j⟩, y⟩ := y
  · exact ⟨g, rfl, this.choose_spec.2.2.2⟩
  · obtain ⟨_, a, b⟩ := this; exact absurd (isW_iff.2 ⟨_, b ▸ e⟩) (I.sec0 F (has_of a))
  · obtain ⟨_, _, _, a, b⟩ := this; exact absurd (isW_iff.2 ⟨_, b ▸ e⟩) (I.sec1 F a)
theorem Inv.key_inj (I : Inv P R ET C A W σ) (k : PubOk P C A W) (F : σ.Fix ω tt n) {y y'} (m : y ∈ σ.h.notes)
    (m' : y' ∈ σ.h.notes) (a : y.2.a = y'.2.a) (b : y.2.k = y'.2.k) (c : n y.2.N.rcm = n y'.2.N.rcm)
    (d : n y.2.N.ψ = n y'.2.N.ψ) : y.1 = y'.1 := by
  have s := I.nts y m; have s' := I.nts y' m'; have X := I.ctx F
  have w := fun d => I.word (d := d) F m; have w' := fun d => I.word (d := d) F m'
  obtain ⟨g | u | ⟨u, j⟩, y⟩ := y <;> obtain ⟨g' | u' | ⟨u', j'⟩, y'⟩ := y' <;> simp only [Kind] at *
  · obtain ⟨x, s1, s2, s3, -⟩ := s; obtain ⟨x', t1, t2, t3, -⟩ := s'
    have := X.val s3 (a ▸ b ▸ t3)
    simp only [s2, t2, Note.map, X.w, Tm.w.injEq] at c d
    cases List.inj_on_of_nodup_map k.gn s1 t1 (by simp only [this, c, d]); rfl
  · obtain ⟨x, -, s2, -⟩ := s; simpa using w' x.rcm (by rw [← c, s2]; exact X.w _)
  · obtain ⟨x, -, s2, -⟩ := s; simpa using w' x.rcm (by rw [← c, s2]; exact X.w _)
  · obtain ⟨x, -, s2, -⟩ := s'; simpa using w x.rcm (by rw [c, s2]; exact X.w _)
  · obtain ⟨e, s1, s2⟩ := s; obtain ⟨e', t1, t2⟩ := s'
    obtain ⟨rfl, -⟩ := I.rc_eq F (has_of s1) (has_of t1) (s2 ▸ t2 ▸ c)
    rw [I.link.idx s1 t1]
  · obtain ⟨e, s1, s2⟩ := s; obtain ⟨e', _, _, t1, t2⟩ := s'
    cases (I.rc_eq F (has_of s1) (has_of t1.1) (s2 ▸ t2 ▸ c)).2
  · obtain ⟨x, -, s2, -⟩ := s'; simpa using w x.rcm (by rw [c, s2]; exact X.w _)
  · obtain ⟨e, s1, s2⟩ := s'; obtain ⟨e', _, _, t1, t2⟩ := s
    cases (I.rc_eq F (has_of t1.1) (has_of s1) (s2 ▸ t2 ▸ c)).2
  · obtain ⟨e, _, _, s1, s2⟩ := s; obtain ⟨e', _, _, t1, t2⟩ := s'
    obtain ⟨rfl, g⟩ := I.rc_eq F (has_of s1.1) (has_of t1.1) (s2 ▸ t2 ▸ c)
    cases g; cases I.link.idx s1.1 t1.1; cases (s1.fn t1).2.2 rfl; rfl
theorem eqv_nf {x y : NT U} {f g} (q : Eqv n (x.nf f) (y.nf g)) :
    x.a = y.a ∧ x.k = y.k ∧ n x.N.rcm = n y.N.rcm ∧ n x.N.ψ = n y.N.ψ ∧ f = g := by
  rcases q with e | ⟨_, _, _, _, _, _, _, a, b, c, d⟩
  · simp only [NT.nf, Id.nf.injEq] at e; simp [e]
  · cases a; simp only [NT.nf, Id.nf.injEq] at b; simp [b, c, d]
theorem Inv.inj (I : Inv P R ET C A W σ) (k : PubOk P C A W) (F : σ.Fix ω tt n) {a x a' x'}
    (i : Int C.pays σ.s σ.h a x) (j : Int C.pays σ.s σ.h a' x') (q : Eqv n x x') : a = a' := by
  have X := I.ctx F
  by_cases t : x.tag = .nf
  · have t' := q.tag ▸ t
    cases i <;> try cases t
    cases j <;> try cases t'
    rename_i x y f a x' y' f' a'
    obtain ⟨q1, q2, q3, q4, rfl⟩ := eqv_nf q
    cases x <;> cases x' <;> try (first | (cases a; done) | (cases a'; done))
    · cases I.key_inj k F (look_mem a) (look_mem a') q1 q2 q3 q4; rfl
    · cases a'; exact absurd q2 (I.word F (look_mem a) (q3.trans (X.w _))).choose_spec.2
    · cases a; exact absurd q2.symm (I.word F (look_mem a') (q3.symm.trans (X.w _))).choose_spec.2
    · cases a; cases a'; simp only [X.w, Tm.w.injEq] at q1 q3; rw [q1, q3]
  have e := q.eq (.inl t)
  cases i <;> cases j <;> simp only [rcId, NT.nf, reduceCtorEq, Id.cm.injEq, Id.pad.injEq, Id.A.injEq, Id.co.injEq, Id.r.injEq,
    Option.some.injEq, false_and, and_false, true_and] at e
  · exact absurd rfl t
  · rename_i a _ _ _ _ _ _ _ _ b _; obtain ⟨rfl, rfl, -⟩ := e; cases I.link.idx a.1 b.1; cases (a.fn b).2.2 rfl; rfl
  · rename_i a _ _ _ _ _ b; obtain ⟨rfl, rfl⟩ := e; cases I.link.idx a.1 b.1; cases (a.fn b).2.2 rfl; rfl
  · rename_i a _ _ _ _ _ _ b; obtain ⟨rfl, e⟩ := e; cases I.link.idx a.1 b.1; cases (a.fn b).2.2 (by omega); rfl
  · rename_i a _ _ _ b; obtain ⟨rfl, rfl⟩ := e; cases I.link.idx a b; rfl
  · rename_i a _ _ _ _ b _; obtain ⟨rfl, -, e⟩ := e; cases I.link.idx a b; congr 1; omega
  · obtain ⟨rfl, rfl, rfl⟩ := seed_inj e; rfl
/-- only the cm of an opened output is open -/
theorem Inv.opened (I : Inv P R ET C A W σ) (F : σ.Fix ω tt n) {a x} (i : Int C.pays σ.s σ.h a x)
    (o : Opened n (tt x)) : ∃ k p y q b v c e i, (.rcm k p y q b v, c) ∈ W ∧ a = (Loc.pos (.opn k p y q false)).sym σ.s σ.π ∧
      x = .cm e (some i) (.w (pkOf b)) v ∧ (rcId e (some i), c) ∈ σ.D ∧
      Int C.pays σ.s σ.h ((Loc.pos (.opn k p y q true)).sym σ.s σ.π) (.pad e i) := by
  have X := I.ctx F
  cases i <;> try exact absurd o (X.closed Tag.noConfusion)
  · rename_i u e i j b a v g d
    obtain ⟨c, m⟩ : ∃ c, (rcId e (some i), c) ∈ σ.D := by
      by_contra h; exact X.cm_closed (I.rcSec F (has_of g.1) fun c m => h ⟨c, m⟩) o
    obtain ⟨k, p, y, q, a', v', u', j', i', r, w, l, g'⟩ := I.rcD m
    cases r; cases I.link.idx g.1 g'.1; cases (g.fn g').2.2 rfl
    obtain ⟨_, d', f⟩ := I.link.out g; cases f _ rfl; cases d.symm.trans d'
    refine ⟨k, p, y, q, _, _, c, e, i, w, by rw [Loc.sym, l], rfl, m, ?_⟩
    simp only [Loc.sym, Pos.label, Prod.mk.injEq] at l ⊢; rw [l.1]
    split; exact .pad g; simp_all
  · exact absurd o (X.cm_closed (I.sec0 F (has_of ‹_›)))
theorem Inv.hear (I : Inv P R ET C A W σ) (v) : Inv P R ET C A W (σ.hear v) :=
  have t : ∀ {w}, w ∈ 0 :: σ.ans → w ∈ 0 :: v :: σ.ans := fun a => by simp at a ⊢; tauto
  ⟨I.link, I.nts, I.dom, I.adr, I.src, I.val, I.msk, fun x m => (I.box x m).imp_right fun g w a => t (g w a),
    fun Y a v b => (I.chain Y a v b).imp_left t, I.x.mono .rfl id id (fun _ => id) fun _ => .tail _⟩
theorem Inv.cons (I : Inv P R ET C A W σ) {l x v D} (i : Int C.pays σ.s σ.h (l.sym σ.s σ.π) x) (m : (x, v) ∈ D)
    (d : σ.D ⊆ D) (d' : D ⊆ (x, v) :: σ.D) : Inv P R ET C A ((l, v) :: W) { σ with D := D } :=
  ⟨I.link, fun y a => (I.nts y a).mono .rfl (fun _ => id) d, I.dom, fun w j a e => d (I.adr w j a e),
    fun z a => (List.mem_cons.1 (d' a)).elim (fun e => .inr ⟨l, by simp [e], e ▸ i⟩)
      fun a => (I.src z a).imp_right fun ⟨l, b, c⟩ => ⟨l, .tail _ b, c⟩,
    List.forall_mem_cons.2 ⟨⟨x, i, m⟩, fun l a => (I.val l a).imp fun _ b => ⟨b.1, d b.2⟩⟩,
    fun e a => (I.msk e a).imp fun _ b => d b, I.box,
    fun Y a v b => (I.chain Y a v b).imp_right fun ⟨i, p, y, κ, c, e⟩ => ⟨i, p, y, κ, c, .tail _ e⟩, I.x⟩
abbrev SimAt (N ω P S rs) (C : Pub G) := Sim (η := Hon U) N ω (tm (U := U) P (envT S rs)) C.toHist.sh (Adm C.toHist)
variable (P S R rs C A W) in
abbrev InvJ (J : Bool → List (List Nat) → Hon U → Prop) (σ : Hid (Hon U) (Id U)) : Prop :=
  Inv P R (envT S rs) C A W σ ∧ J σ.s σ.π σ.h
variable {J : Bool → List (List Nat) → Hon U → Prop}
theorem show1 (k : PubOk P C A W) {l : Loc U} (o : l.Ok C.toHist) (tw : ∀ z ∈ W, Two z.1 l) {x : Bool → Hon U → Id U} {K : Bool → Hon U → Nat → Play Tag}
    (hx : ∀ s π h, Link P R ET C.pays s h (C.K s) C.t π → J s π h → Int C.pays s h (l.sym s π) (x s h))
    (h : ∀ v, SimAt N ω P S rs C (fun s h => K s h v) (InvJ P S R rs C A ((l, v) :: W) J)) :
    SimAt N ω P S rs C (fun s h => shw (tt (x s h)) (K s h)) (InvJ P S R rs C A W J) := by
  refine Sim.obs (fun s π => W.find? fun z => z.1.sym s π = l.sym s π) (fun τ a π f => ?_) fun v => ?_
  · have := k.ok; clear hx h k
    induction W with
    | nil => rfl
    | cons z W ih =>
      simp only [List.find?_cons, Matched.sym a f (this z (.head _)) o (tw z (.head _)),
        ih (fun l m => tw l (.tail _ m)) fun l m => this l (.tail _ m)]
  cases v with
  | some z =>
    have : ∀ σ, InvJ P S R rs C A W J σ → (W.find? fun z => z.1.sym σ.s σ.π = l.sym σ.s σ.π) = some z →
        (x σ.s σ.h, z.2) ∈ σ.D := fun σ i e => by
      obtain ⟨y, a, b⟩ := i.1.val z (List.mem_of_find?_eq_some e)
      have := List.find?_some e
      rw [of_decide_eq_true this] at a
      rwa [(hx _ _ _ i.1.link i.2).fn a]
    exact Sim.det (fun σ n i F => DetOf.shw ((i.1.1.ctx F).hit (this σ i.1 i.2))) ((h z.2).weak fun σ n i _ =>
      ⟨i.1.1.cons (hx _ _ _ i.1.1.link i.1.2) (this σ i.1 i.2) (fun _ a => a) fun _ a => .tail _ a, i.1.2⟩)
  | none =>
    refine Sim.new (fun σ n ⟨⟨I, j⟩, e⟩ F => ?_) h
    have i := hx _ _ _ I.link j
    have no : ∀ z ∈ W, z.1.sym σ.s σ.π ≠ l.sym σ.s σ.π := by simpa using List.find?_eq_none.1 e
    refine ⟨(I.ctx F).fresh (i.wf) (fun o => ?_) fun z m q => ?_,
      fun v => ⟨I.cons i (.head _) (fun _ a => .tail _ a) fun _ a => a, j⟩⟩
    · obtain ⟨_, p, y, q, b, v, c, -, -, w, g, -⟩ := I.opened F i o
      obtain ⟨m, w⟩ := k.rc _ _ _ _ _ _ _ w false; exact no _ w g.symm
    · rcases I.src z m with c | ⟨l', w, i'⟩
      · refine i.coin (q.eq (.inr ?_) ▸ c)
        rcases c with ⟨a, e⟩ | ⟨e, g, e | ⟨i, e⟩⟩ | ⟨w, k, e, -⟩ <;> rw [e] <;> exact Tag.noConfusion
      · exact no _ w (I.inj k F i i' q).symm
def RcOk (W : List (Loc U × Nat)) : Loc U → Prop
  | .rcm i p y q .. => ∀ b, ∃ m, (.pos (.opn i p y q b), m) ∈ W | .ek .. => False | _ => True
theorem RcOk.two {l l' : Loc U} (r : RcOk W l) : Two l' l := by cases l' <;> cases l <;> first | trivial | exact r.elim
theorem showAll {κ} {l : κ → Loc U} {x : Bool → Hon U → κ → Id U} : ∀ (ks : List κ) {W} {K : Bool → Hon U → List Nat → Play Tag}, PubOk P C A W →
    (∀ a ∈ ks, (l a).Ok C.toHist ∧ RcOk W (l a) ∧
      ∀ s π h, Link P R ET C.pays s h (C.K s) C.t π → J s π h → Int C.pays s h ((l a).sym s π) (x s h a)) →
    (∀ vs W', vs.length = ks.length → (W ⊆ W' ∧ ∀ z ∈ W', z ∈ W ∨ ∃ a, z.1 = l a) → (∀ z ∈ ks.zip vs, (l z.1, z.2) ∈ W') → PubOk P C A W' →
      SimAt N ω P S rs C (fun s h => K s h vs) (InvJ P S R rs C A W' J)) →
    SimAt N ω P S rs C (fun s h => each (fun a => shw (tt (x s h a))) ks (K s h)) (InvJ P S R rs C A W J)
  | [], W, _, k, _, h => h [] W rfl ⟨fun _ a => a, fun _ => .inl⟩ nofun k
  | a :: ks, W, K, k, g, h => by
    have up : ∀ v l', RcOk W l' → RcOk ((l a, v) :: W) l' := fun v l' r => by
      cases l' <;> first | trivial | exact fun b => (r b).imp fun _ => .tail _
    refine show1 k (g a (.head _)).1 (fun _ _ => (g a (.head _)).2.1.two) (g a (.head _)).2.2 fun v => showAll ks (K := fun s h vs => K s h (v :: vs))
      ⟨k.adm, k.pays, k.bk, k.vr, k.dom, k.spent, k.gn, fun r m => (k.ups r m).mono le_rfl' fun _ => .tail _,
        List.forall_mem_cons.2 ⟨(g a (.head _)).1, k.ok⟩, fun i p y q b u c m => up v (.rcm i p y q b u) ?_,
        fun w j u m => k.ek w j u ((List.mem_cons.1 m).resolve_left fun e =>
          (show RcOk W (.ek w j) from (Prod.mk.inj e).1 ▸ (g a (.head _)).2.1))⟩
      (fun b m => (g b (.tail _ m)).imp_right (.imp_left (up v _))) fun vs W' e s z k' =>
      h (v :: vs) W' (by simp [e]) ⟨fun _ m => s.1 (.tail _ m), fun y m => (s.2 y m).elim (fun m => (List.mem_cons.1 m).symm.imp_right
        fun e => ⟨a, congrArg Prod.fst e⟩) .inr⟩ (List.forall_mem_cons.2 ⟨s.1 (.head _), z⟩) k'
    rcases List.mem_cons.1 m with m | m
    · exact (Prod.mk.inj m).1 ▸ (g a (.head _)).2.1
    · exact k.rc _ _ _ _ _ _ _ m
/-- H answers alike on both sides -/
theorem ask_det (k : PubOk P C A W) (t) (a : List Nat) : ∃ v, ∀ σ n,
    Inv P R ET C A W σ → σ.Fix ω tt n → n (.h t (a.map .w)) = .w v := by
  by_cases ht : t = .cm
  swap; exact ⟨_, fun σ n i F => (i.ctx F).pub ht ((i.ctx F).F.ws a)⟩
  subst ht
  by_cases c : ∃ i p y q b v c ψ m, (.rcm i p y q b v, c) ∈ W ∧ (.pos (.opn i p y q true), ψ) ∈ W ∧
      (.pos (.opn i p y q false), m) ∈ W ∧ a = [ω (.call .own [c, pkOf b]), ψ, v]
  · obtain ⟨i, p, y, q, b, v, c, ψ, m, w1, w2, w3, rfl⟩ := c
    refine ⟨m, fun σ n I F => ?_⟩
    have X := I.ctx F
    obtain ⟨x1, i1, d1⟩ := I.val _ w1; obtain ⟨x2, i2, d2⟩ := I.val _ w2; obtain ⟨x3, i3, d3⟩ := I.val _ w3
    simp only [Loc.sym, Pos.label] at i1 i2 i3
    cases ho : ((p σ.s).opn (slotAt σ.π i q)).isSome <;> rw [ho] at i1 i2 i3 <;> cases i1
    rename_i g
    obtain ⟨_, d', f⟩ := I.link.out g; cases f _ rfl
    cases i2.fn (.pad g); cases i3.fn (.cm g d')
    rw [← X.hit d3]
    exact X.F.congr (x := .h .cm _) (y := .h .cm _) ⟨rfl, (X.F.ws _).trans (X.cm_args (X.hit d1) (X.w _) (X.hit d2)).symm⟩
  refine ⟨ω (.call .cm a), fun σ n I F => ?_⟩
  have X := I.ctx F
  refine X.F.opn _ _ a (X.miss fun z mz t s => c ?_) (X.F.ws a)
  have op : Opened n (tt z.1) := s.opened (by
    rw [opened_map, X.F.ws]; intro y m; obtain ⟨v, _, rfl⟩ := List.mem_map.1 m; trivial)
  rcases I.src z mz with (⟨a, e⟩ | ⟨e, g, e | ⟨i, e⟩⟩ | ⟨w, k, e, -⟩) | ⟨l, -, i⟩ <;> try (rw [e] at t; cases t)
  obtain ⟨_, p, y, q, b, v, c, e, j, w, -, g, d, i'⟩ := I.opened F i op
  obtain ⟨m, w3⟩ := k.rc _ _ _ _ _ _ _ w false; obtain ⟨ψ, w2⟩ := k.rc _ _ _ _ _ _ _ w true
  obtain ⟨x2, i2, d2⟩ := I.val _ w2; cases i2.fn i'
  rw [g] at s
  exact ⟨_, p, y, q, b, v, c, ψ, m, w, w2, w3, List.map_injective_iff.2 (fun _ _ => Tm.w.inj)
    (((X.F.ws _).symm.trans s.2).trans (X.cm_args (X.hit d) (X.w _) (X.hit d2)))⟩
theorem asks (k : PubOk P C A W) : ∀ (D : List Call) (l : List Nat) {K : Bool → Hon U → List Nat → Play Tag},
    (∀ vs, SimAt N ω P S rs C (fun s h => K s h vs) fun σ => Inv P R ET C A W σ ∧ vs ++ l ⊆ σ.ans) →
    SimAt N ω P S rs C (fun s h => each (fun c : Call => (Play.ask c.1 c.2 : M Nat)) D (K s h))
      fun σ => Inv P R ET C A W σ ∧ l ⊆ σ.ans
  | [], _, _, h => h []
  | c :: D, l, K, h => by
    obtain ⟨v, g⟩ := ask_det (S := S) (rs := rs) (ω := ω) (R := R) k c.1 c.2
    exact Sim.ask (fun σ n i F => ⟨g σ n i.1 F, i.1.hear v, List.cons_subset_cons v i.2⟩)
      (asks k D (v :: l) (K := fun s h vs => K s h (v :: vs)) fun vs => (h (v :: vs)).weak
        fun σ n i _ => ⟨i.1, fun _ m => i.2 (List.perm_middle.symm.subset m)⟩)
/-- W' shows more, but no new rcm -/
def Ext (W W' : List (Loc U × Nat)) : Prop := W ⊆ W' ∧ ∀ i p u q a v c, (.rcm i p u q a v, c) ∈ W' → (.rcm i p u q a v, c) ∈ W
theorem Ext.rfl' (W : List (Loc U × Nat)) : Ext W W := ⟨fun _ => id, fun _ _ _ _ _ _ _ => id⟩
theorem Ext.trans' (W W' W2 : List (Loc U × Nat)) (a : Ext W W') (b : Ext W' W2) : Ext W W2 :=
  ⟨List.Subset.trans a.1 b.1, fun _ _ _ _ _ _ _ m => a.2 _ _ _ _ _ _ _ (b.2 _ _ _ _ _ _ _ m)⟩
theorem simEach {α β} {f : Bool → Hon U → α → M β} {Q : List (Loc U × Nat) → α → β → Prop}
    {Le : List (Loc U × Nat) → List (Loc U × Nat) → Prop} (rf : ∀ W, Le W W) (tr : ∀ W W' W2, Le W W' → Le W' W2 → Le W W2)
    (mono : ∀ W W' a b, Le W W' → Q W a b → Q W' a b) : ∀ (l : List α) {W} {K : Bool → Hon U → List β → Play Tag},
    (∀ a ∈ l, ∀ W (K : Bool → Hon U → β → Play Tag), PubOk P C A W → (∀ b W', Le W W' → Q W' a b → PubOk P C A W' →
      SimAt N ω P S rs C (fun s h => K s h b) (InvJ P S R rs C A W' J)) →
      SimAt N ω P S rs C (fun s h => f s h a (K s h)) (InvJ P S R rs C A W J)) → PubOk P C A W →
    (∀ bs W', Le W W' → List.Forall₂ (Q W') l bs → PubOk P C A W' →
      SimAt N ω P S rs C (fun s h => K s h bs) (InvJ P S R rs C A W' J)) →
    SimAt N ω P S rs C (fun s h => each (f s h) l (K s h)) (InvJ P S R rs C A W J)
  | [], W, _, _, k, h => h [] W (rf W) .nil k
  | a :: l, W, K, g, k, h => g a (.head _) W (fun s h b => each (f s h) l fun bs => K s h (b :: bs)) k
      fun b _ s q k' => simEach rf tr mono l (fun a m => g a (.tail _ m)) k' fun bs W2 s' q' k2 =>
        h (b :: bs) W2 (tr _ _ _ s s') (.cons (mono _ _ _ _ s' q) q') k2
end PrivacyGame.Recursive
