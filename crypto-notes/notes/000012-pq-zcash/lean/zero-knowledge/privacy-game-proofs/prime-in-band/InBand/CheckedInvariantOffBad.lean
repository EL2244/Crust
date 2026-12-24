import InBand.CheckedInvariant
/-! What the invariant gives off Bad; showing one node; calls to H -/
namespace PrivacyGame.PrimeChecked
open PrunedLedger Hide
set_option linter.unusedSectionVars false
variable [Dial]
set_option synthInstance.maxSize 4000
variable {U N : Nat} {P : Par} {ω : K Tag Nat → Nat} {n : T → T}
  {C : Pub (sig U)} {A : Aux} {W : List (Loc U × Nat)} {σ : Hid (Hon U) (Id U)}
local notation "G" => sig U
theorem ctx (F : σ.Fix ω tm n) : Ctx ω σ.D σ.ans n := F
theorem Inv.psiD (I : Inv P C A W σ) {t i c} (m : (.co t 1 i, c) ∈ σ.D) : ∃ k p y q a v u j e i', t = e.t ∧ i = i' + 1 ∧
    (.rc k p y q ((a, v), (e.ek i').2) true, c) ∈ W ∧ (Pos.opn k p y q false).label σ.s σ.π = (.out u j, 0) ∧
    OutAt C.pays σ.s σ.h u e i' (j, false, .inl a, v) ∧ q < e.c.length ∧ e.act q = e.ins.length + i' ∧ e.ψ i' = tm (e.rk (e.act q)) := by
  rcases I.src _ m with ⟨_, _, g | g, -⟩ | ⟨l, w, g⟩ <;> try (cases g; done)
  generalize hx : Id.co t 1 i = x at g; generalize ha : l.sym _ _ = a at g
  cases g <;> try (cases hx; done)
  rename_i b _ z o c'; subst z
  cases b <;> cases hx
  cases l <;> simp only [Loc.sym, reduceCtorEq, Sym.rc.injEq] at ha
  obtain ⟨g, rfl, rfl, rfl⟩ := ha; exact ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, w, g, o, c'⟩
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
  · obtain ⟨_, a, _, b⟩ := this; exact absurd (isW_iff.2 ⟨_, b ▸ e⟩) ((ctx F).rc (I.sec0 _))
  · obtain ⟨_, _, _, a, b, -⟩ := this; rw [show y.N = _ from b] at e; exact absurd (isW_iff.2 ⟨_, e⟩) ((ctx F).rc (I.sec1 a))
theorem Inv.key_inj (I : Inv P C A W σ) (k : PubOk C A W) (F : σ.Fix ω tm n) {y y'} (m : y ∈ σ.h.notes)
    (m' : y' ∈ σ.h.notes) (a : y.2.a = y'.2.a) (b : y.2.k = y'.2.k) (c : n y.2.N.rcm = n y'.2.N.rcm ∧ n y.2.id = n y'.2.id) : y.1 = y'.1 := by
  obtain ⟨c, c'⟩ := c
  have s := I.nts y m; have s' := I.nts y' m'; have X := ctx F
  have w := fun d => I.word (d := d) F m; have w' := fun d => I.word (d := d) F m'
  obtain ⟨g | u | ⟨u, j⟩, y⟩ := y <;> obtain ⟨g' | u' | ⟨u', j'⟩, y'⟩ := y' <;> simp only [Kind] at *
  · obtain ⟨x, ⟨_, s1, s4⟩, s2, s3, -⟩ := s; obtain ⟨x', ⟨_, t1, t4⟩, t2, t3, -⟩ := s'
    cases X.val s4 (a ▸ b ▸ t4)
    have := X.val s3 (a ▸ b ▸ t3)
    simp only [s2, t2, Note.map, X.w, Tm.w.injEq] at c c'
    cases List.inj_on_of_nodup_map k.gn s1 t1 (by simp only [this, c, c']); rfl
  · obtain ⟨x, -, ⟨s2, -⟩, -⟩ := s; simpa using w' x.1.rcm (by rw [← c, s2]; exact X.w _)
  · obtain ⟨x, -, ⟨s2, -⟩, -⟩ := s; simpa using w' x.1.rcm (by rw [← c, s2]; exact X.w _)
  · obtain ⟨x, -, ⟨s2, -⟩, -⟩ := s'; simpa using w x.1.rcm (by rw [c, s2]; exact X.w _)
  · obtain ⟨e, s1, _, s2⟩ := s; obtain ⟨e', t1, _, t2⟩ := s'
    rw [I.link.idx s1 t1 (X.rc_eq (I.sec0 _) (s2 ▸ t2 ▸ c)).1]
  · obtain ⟨e, s1, _, s2⟩ := s; obtain ⟨e', _, _, t1, t2, -⟩ := s'
    rw [s2, t2] at c; cases (X.rc_eq (I.sec0 _) c).2.2
  · obtain ⟨x, -, ⟨s2, -⟩, -⟩ := s'; simpa using w x.1.rcm (by rw [c, s2]; exact X.w _)
  · obtain ⟨e, s1, _, s2⟩ := s'; obtain ⟨e', _, _, t1, t2, -⟩ := s
    rw [s2, t2] at c; cases (X.rc_eq (I.sec0 _) c.symm).2.2
  · obtain ⟨e, _, _, s1, s2, -⟩ := s; obtain ⟨e', _, _, t1, t2, -⟩ := s'
    rw [s2, t2] at c; obtain ⟨g, -, g'⟩ := X.rc_eq (I.sec1 s1) c
    cases g'; cases I.link.idx s1.1 t1.1 g; cases (s1.fn t1).2.2 rfl; rfl
theorem Inv.inj (I : Inv P C A W σ) (k : PubOk C A W) (F : σ.Fix ω tm n) {a x a' x'}
    (i : Int C.pays σ.s σ.h a x) (j : Int C.pays σ.s σ.h a' x') (q : Eqv n x x') : a = a' := by
  have X := ctx F
  have r0 : ∀ b, rl b ≠ 3 := by rintro (_ | _) <;> decide
  have r3 : ∀ b i, rl b ≠ i + 4 := by rintro (_ | _) <;> simp [rl]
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
  | @rc _ _ _ _ _ _ _ c _ z a d => cases j with
    | @rc _ _ _ _ _ _ _ c' _ z' b d' =>
      obtain ⟨g, r, e⟩ := q; cases e; cases I.link.idx a.1 b.1 g; cases (a.fn b).2.2 rfl; cases (a.fn b).1; subst z z'
      cases act_inj d.1 d'.1 (d.2.1.trans d'.2.1.symm)
      cases c <;> cases c' <;> cases r <;> rfl
    | _ => first | exact q.elim | simp [Eqv, NT.nf, r0, r3] at q
  | cel a => cases j with
    | cel b => obtain ⟨g, e⟩ := q; cases e; cases I.link.idx a.1 b.1 g; cases (a.fn b).2.2 rfl; rfl
    | sea _ b => obtain ⟨g, e⟩ := q; cases e; cases I.link.idx a.1 b.1 g; cases (a.fn b).2.2 rfl
    | _ => first | exact q.elim | simp [Eqv, NT.nf] at q
  | sea c a => cases j with
    | cel b => obtain ⟨g, e⟩ := q; cases e; cases I.link.idx a.1 b.1 g; cases (a.fn b).2.2 rfl
    | sea d b => obtain ⟨g, e⟩ := q; cases e; cases I.link.idx a.1 b.1 g; rw [(c.fn d).2 rfl]
    | _ => first | exact q.elim | simp [Eqv, NT.nf] at q
  | fil c _ a => cases j with
    | fil d _ b => obtain ⟨g, e, -⟩ := q; cases I.link.idx a b g; rw [(c.fn d).2 (Nat.add_right_cancel e)]
    | _ => first | exact q.elim | simp [Eqv, NT.nf, (r3 _ _).symm] at q
  | zp c _ a l => cases j with
    | zp d _ b l' => cases I.link.idx' a b (Prod.mk.inj q.1).1; cases a.symm.trans b; rw [(c.fn d).2 (Nat.add_right_cancel (l.trans l'.symm))]
    | _ => first | exact q.elim | simp [Eqv, NT.nf, (r0 _).symm] at q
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
theorem Inv.sg (I : Inv P C A W σ) {u e} (a : σ.h.plans.lookup u = some e) (b : e.sg.isSome) : A.sg.lookup u = some (e.sg.getD 0) := by
  rw [← I.ex.2.2, a, Option.bind_some]; cases c : e.sg; rw [c] at b; cases b; rfl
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
    | X a => exact (Int.X (k a) :)
    | xp a => exact (Int.xp (k a) :)
    | pad a => exact (Int.pad (o a) :)
    | rc a b c => exact (Int.rc (by exact a) (o b) (by exact c) :)
    | cel a => exact (Int.cel (o a) :)
    | sea a b => exact (Int.sea a (o b) :)
    | fil a b c d => exact (Int.fil a b (k c) (by exact d) :)
    | zp a b c d => exact (Int.zp a b (k c) (by exact d) :)
    | A a b => exact (Int.A (k a) (by exact b) :)
    | fw a => exact (Int.fw (k a) :)
  have j := I.link
  refine ⟨⟨by simpa [Hon.seal, Function.comp_def] using j.1, j.2, fun u p e a b => ?_, List.forall_mem_map.2 j.4, j.5,
    fun u p e a b => let g := j.6 u p e a b; ⟨g.1, g.2, g.3⟩, j.7, j.8⟩, fun y m => ?_, I.dom, I.adr,
    fun z m => (I.src z m).imp_right fun ⟨x, a, b⟩ => ⟨x, a, it b⟩, fun z m => (I.val z m).imp fun _ => .imp_left it, I.box, I.chain,
    fun x m => let ⟨_, p, a, b⟩ := I.ex.1 x m; ⟨_, p, k a, b⟩, I.ex.2.1, fun u => ?_⟩
  · obtain ⟨e, c⟩ := j.ex a; cases b.symm.trans (k c); exact (j.3 u p e a c).imp_left fun g => ⟨g.1, g.2, g.3⟩
  · have := I.nts y m
    obtain ⟨_ | _ | _, y⟩ := y
    exacts [this, let ⟨_, a, b⟩ := this; ⟨_, k a, b⟩, let ⟨e, i, x, a, b⟩ := this; ⟨e, i, x, seal_some b.2 _ ▸ o a, b⟩]
  · simp only [seal_look, List.lookup_append, ← I.ex.2.2]
    cases c : σ.h.plans.lookup u; swap; rfl
    exact (look_none.2 fun m => by simpa [c] using g u m).symm
/-- only the cm, the pad and the cell of an opened output are open -/
theorem Inv.opened (I : Inv P C A W σ) {a x} (i : Int C.pays σ.s σ.h a x) (o : ¬ Cl σ.D x) :
    ∃ k p y q b c t i z, (.rc k p y q b true, c) ∈ W ∧ (.co t 1 i, c) ∈ σ.D ∧
      ((∀ g, Int C.pays σ.s σ.h ((Loc.rc k p y q b g).sym σ.s σ.π) (.co t (rl g) i)) ∧ Int C.pays σ.s σ.h (.A y q) z) ∧
      ((∃ g : Bool, a = (Loc.pos (.opn k p y q g)).sym σ.s σ.π ∧ ∃ τ, (g = false → A.sg.lookup y = some τ) ∧
        x = .nt g t i (.w b.1.1.1, b.1.2) (cond g (tm z) (.w τ)) b.2) ∨
        a = (Loc.cel k p y q).sym σ.s σ.π ∧ x = .ce t i (.w b.1.1.1, b.1.2) (.w b.1.1.2, b.2) (tm z)) := by
  have key : ∀ {u e i j o}, OutAt C.pays σ.s σ.h u e i (j, o) → ¬ (∀ v, (.co e.t 1 (i + 1), v) ∉ σ.D) →
      ∃ k p y q b c, (.rc k p y q b true, c) ∈ W ∧ (.co e.t 1 (i + 1), c) ∈ σ.D ∧
      ((∀ g, Int C.pays σ.s σ.h ((Loc.rc k p y q b g).sym σ.s σ.π) (.co e.t (rl g) (i + 1))) ∧ Int C.pays σ.s σ.h (.A y q) (e.rk (e.act q))) ∧
      (e.out i = (.w b.1.1.1, b.1.2) ∧ e.ψ i = tm (e.rk (e.act q)) ∧ y = u) ∧
      e.ek i = (.w b.1.1.2, b.2) ∧ ∀ g, (.out u j, g.toNat) = (Pos.opn k p y q g).label σ.s σ.π := fun {u e i j o} a b => by
    obtain ⟨c, m⟩ : ∃ c, (.co e.t 1 (i + 1), c) ∈ σ.D := by simpa using b
    obtain ⟨k, p, y, q, a', v', u', j', e', i', r1, r2, w, l, g', g1, g2⟩ := I.psiD m
    cases r2; cases I.link.idx a.1 g'.1 r1; obtain ⟨rfl, -, d⟩ := a.fn g'; cases d rfl
    refine ⟨k, p, y, q, _, c, w, m, ⟨fun _ => by rw [Loc.sym, l]; exact .rc rfl a ⟨g1, g2⟩,
      by rw [(Thing.out.inj (Prod.mk.inj l).1).1]; exact .A a.1 g1⟩, ⟨I.link.out a, g2.2, (Thing.out.inj (Prod.mk.inj l).1).1⟩, by rw [← (I.link.ek a).1], fun g => ?_⟩
    simp only [Pos.label, Prod.mk.injEq] at l ⊢; rw [l.1]
    split; exact ⟨rfl, rfl⟩; simp_all
  cases i with
  | cm a sg => exact let ⟨k, p, y, q, b, c, d, e, f, g, g', l⟩ := key a o
      ⟨k, p, y, q, b, c, _, _, _, d, e, f, .inl ⟨false, congrArg _ (l false), _, fun _ => g.2.2 ▸ I.sg a.1 sg, by rw [g.1, g']; rfl⟩⟩
  | pad a => exact let ⟨k, p, y, q, b, c, d, e, f, g, g', l⟩ := key a o
      ⟨k, p, y, q, b, c, _, _, _, d, e, f, .inl ⟨true, congrArg _ (l true), 0, nofun, by rw [g.1, g.2.1, g']; rfl⟩⟩
  | cel a => exact let ⟨k, p, y, q, b, c, d, e, f, g, g', l⟩ := key a o
      ⟨k, p, y, q, b, c, _, _, _, d, e, f, .inr ⟨congrArg _ (l false), by rw [g.1, g.2.1, g']⟩⟩
  | xc | xp => exact absurd (I.sec0 _) o
  | sea _ a => exact absurd (I.sec1 a) o
  | _ => exact absurd trivial o
/-- an open node was shown -/
theorem Inv.shown (I : Inv P C A W σ) (k : PubOk C A W) {a x} (i : Int C.pays σ.s σ.h a x) (o : ¬ Cl σ.D x) :
    ∃ z ∈ W, z.1.sym σ.s σ.π = a := by
  obtain ⟨_, p, y, q, b, c, -, -, -, w, -, -, ⟨g, e, -⟩ | ⟨e, -⟩⟩ := I.opened i o
  · obtain ⟨m, w, -⟩ := (k.ok _ w).2.1 g; exact ⟨_, w, e.symm⟩
  · obtain ⟨m, w⟩ := (k.ok _ w).2.2.2; exact ⟨_, w, e.symm⟩
theorem Inv.eqv (I : Inv P C A W σ) (k : PubOk C A W) (F : σ.Fix ω tm n) {a x a' x'}
    (i : Int C.pays σ.s σ.h a x) (j : Int C.pays σ.s σ.h a' x') (q : n (tm x) = n (tm x')) : a = a' := by
  have X := ctx F
  have d : ∀ {a x}, Int C.pays σ.s σ.h a x → ¬ Cl σ.D x → ∃ v, (x, v) ∈ σ.D := fun i o => by
    obtain ⟨z, m, rfl⟩ := I.shown k i o; obtain ⟨y, b, c⟩ := I.val z m; exact ⟨_, i.fn b ▸ c⟩
  have one : ∀ {x x' v}, Cl σ.D x → (x', v) ∈ σ.D → n (tm x) = n (tm x') → Eqv n x x' := fun c m q =>
    let ⟨_, _, m', e⟩ := X.entry c (q.trans (X.hit m)); X.uniq m' m ▸ e
  by_cases c : Cl σ.D x <;> by_cases c' : Cl σ.D x'
  · exact I.inj k F i j (X.eqv c c' q)
  · exact I.inj k F i j (one c (d j c').choose_spec q)
  · exact (I.inj k F j i (one c' (d i c).choose_spec q.symm)).symm
  · obtain ⟨v, m⟩ := d i c; obtain ⟨v', m'⟩ := d j c'
    cases (X.hit m).symm.trans (q.trans (X.hit m')); cases X.uniq m m'; exact I.inj k F i j (.rfl' _)
theorem Inv.hear (I : Inv P C A W σ) (v) : Inv P C A W (σ.hear v) :=
  ⟨I.link, I.nts, I.dom, I.adr, I.src, I.val, fun o m x m' => (I.box o m x m').imp_right fun g _ a => .tail _ (g a),
    fun v b => (I.chain v b).imp_left (.tail _), I.ex.1, fun x m o => .tail _ (I.ex.2.1 x m o), I.ex.2.2⟩
theorem Inv.cons (I : Inv P C A W σ) {l x v D} (i : Int C.pays σ.s σ.h (l.sym σ.s σ.π) x) (m : (x, v) ∈ D)
    (d : σ.D ⊆ D) (d' : D ⊆ (x, v) :: σ.D) : Inv P C A ((l, v) :: W) { σ with D := D } :=
  ⟨I.link, fun y a => (I.nts y a).mono .rfl (fun _ => id) d, I.dom, fun w j a e => (I.adr w j a e).imp (@d _) (@d _),
    fun z a => (List.mem_cons.1 (d' a)).elim (fun e => .inr ⟨l, by simp [e], e ▸ i⟩)
      fun a => (I.src z a).imp_right fun ⟨l, b, c⟩ => ⟨l, .tail _ b, c⟩,
    List.forall_mem_cons.2 ⟨⟨x, i, m⟩, fun l a => (I.val l a).imp fun _ b => ⟨b.1, d b.2⟩⟩, I.box,
    fun v b => (I.chain v b).imp_right fun ⟨i, p, y, κ, c, e⟩ => ⟨i, p, y, κ, c, .tail _ e⟩,
    fun x m => (I.ex.1 x m).mono .rfl d, I.ex.2⟩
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
    · obtain ⟨z, w, e⟩ := I.shown k i o; exact no _ w e
    · rcases I.src z m with ⟨w, j, c, -⟩ | ⟨l', w, i'⟩
      · generalize x σ.s σ.h = y at i q; generalize l.sym _ _ = a at i
        rcases c with c | c <;> rw [c] at q <;> cases i <;> exact q
      · exact no _ w (I.inj k F i i' q).symm
theorem PubOk.more (k : PubOk C A W) {W'} (s : W ⊆ W') (g : ∀ l ∈ W', l ∈ W ∨ l.1.Ok C.toHist ∧ RcOk A.ow W l.1) : PubOk C A W' :=
  ⟨k.adm, k.pays, k.bk, k.vr, k.dom, k.spent, k.gn, fun r m => (k.ups r m).mono le_rfl' s,
    fun l m => ((g l m).elim (k.ok l) id).imp_right (·.mono s), k.ex.mono s⟩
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
def Hit (D : List (Id U × Nat)) (y : T) (r : Nat) : Prop := ∃ z, y = tm z ∧ (z, r) ∈ D
theorem Hit.val {y r} (b : Hit σ.D y r) (F : σ.Fix ω tm n) : n y = .w r := let ⟨_, a, b⟩ := b; a ▸ (ctx F).hit b
theorem args {t i ψ r y} (F : σ.Fix ω tm n) (a : (.co t 1 i, ψ) ∈ σ.D) (b : n y = .w r) (c d x : Nat) :
    [.h .wf [coin .h (zT t) 1 i, .w d, .w x], .w c, .w d, y].map n = [ω (.call .wf [ψ, d, x]), c, d, r].map .w := by
  have : n (.h .wf [coin .h (zT t) 1 i, .w d, .w x]) = .w (ω (.call .wf [ψ, d, x])) := (ctx F).F.opn _ _ _
    (miss fun y _ t => by rcases y with ⟨_ | _ | _ | ⟨_ | _⟩ | _ | _ | _ | _ | _, _⟩ <;> cases t) (by
      simp only [List.map_cons, List.map_nil, (ctx F).w]; rw [← (ctx F).hit a]; rfl)
  simp only [List.map_cons, List.map_nil, (ctx F).w, this, b]
theorem args' {t i ψ c} (F : σ.Fix ω tm n) (a : (.co t 1 i, ψ) ∈ σ.D) (d : (.co t 2 i, c) ∈ σ.D) (l : List Nat) :
    (coin .h (zT t) 1 i :: coin .h (zT t) 2 i :: l.map .w).map n = (ψ :: c :: l).map .w := by
  simp only [List.map_cons, (ctx F).F.ws, (ctx F).w]
  rw [← (ctx F).hit a, ← (ctx F).hit d]; rfl
theorem Inv.both (I : Inv P C A W σ) {i p y q b ψ r c} (w1 : (.rc i p y q b true, ψ) ∈ W)
    (w2 : (.A y q, r) ∈ W ∧ (.rc i p y q b false, c) ∈ W) :
    ∃ e j, OutAt C.pays σ.s σ.h y e j (slotAt σ.π i q, false, .inl b.1.1, b.1.2) ∧ (.co e.t 1 (j + 1), ψ) ∈ σ.D ∧
      (Hit σ.D (e.ψ j) r ∧ (.co e.t 2 (j + 1), c) ∈ σ.D) ∧ e.ek j = (.w b.1.1.2, b.2) ∧ ((p σ.s).opn (slotAt σ.π i q)).isSome := by
  obtain ⟨x1, i1, d1⟩ := I.val _ w1; obtain ⟨x2, i2, d2⟩ := I.val _ w2.1; obtain ⟨x3, i3, d3⟩ := I.val _ w2.2
  simp only [Loc.sym, Pos.label] at i1 i2 i3
  cases ho : ((p σ.s).opn (slotAt σ.π i q)).isSome <;> rw [ho] at i1 i3 <;> cases i1
  rename_i z o c
  cases i2.fn (.A o.1 c.1); cases i3.fn (.rc z o c)
  exact ⟨_, _, o, d1, ⟨⟨_, c.2.2, d2⟩, d3⟩, by rw [z, ← (I.link.ek o).1], rfl⟩
/-- H answers alike on both sides -/
theorem ask_det (k : PubOk C A W) (t) (a : List Nat) : ∃ v, ∀ σ n,
    Inv P C A W σ → σ.Fix ω tm n → n (.h t (a.map .w)) = .w v := by
  by_cases c : ∃ i p y q b ψ, ∃ r : Nat × Nat, ∃ m, (.rc i p y q b true, ψ) ∈ W ∧
      ((.A y q, r.1) ∈ W ∧ (.rc i p y q b false, r.2) ∈ W) ∧
      ((∃ g : Bool, (.pos (.opn i p y q g), m) ∈ W ∧ t = tagOf g ∧ ∃ τ, (g = false → A.sg.lookup y = some τ) ∧ a = [ω (.call .wf [ψ, b.1.2, b.2]), b.1.1.1, b.1.2, cond g r.1 τ]) ∨
        (.cel i p y q, m) ∈ W ∧ t = .cell ∧ a = [ψ, r.2, b.1.1.1, b.1.2, b.1.1.2, b.2])
  · obtain ⟨i, p, y, q, b, ψ, r, m, w1, w2, w3⟩ := c
    refine ⟨m, fun σ n I F => ?_⟩
    have X := ctx F
    obtain ⟨e, j, o, d1, d2, ek, ho⟩ := I.both w1 w2
    rcases w3 with ⟨g, w3, rfl, τ, sg, rfl⟩ | ⟨w3, rfl, rfl⟩ <;> obtain ⟨x3, i3, d3⟩ := I.val _ w3 <;>
      simp only [Loc.sym, Pos.label, ho, if_true] at i3
    · have es : g = false → e.sg = some τ := fun c => by have := I.ex.2.2 y; rwa [o.1, sg c] at this
      obtain rfl : x3 = .nt g e.t (j + 1) (e.out j) (e.χ g j) (e.ek j).2 := by cases g; exacts [i3.fn (.cm o (by rw [es rfl]; rfl)), i3.fn (.pad o)]
      rw [← X.hit d3, I.link.out o, ek]
      exact X.F.congr (x := .h _ _) (y := .h _ _) ⟨rfl, (X.F.ws _).trans (args F d1 (by cases g; exacts [by simp only [TE.χ, TE.tx, es rfl]; exact X.w _, d2.1.val F]) _ _ _).symm⟩
    · cases i3.fn (.cel o)
      rw [← X.hit d3, I.link.out o, ek]
      exact X.F.congr (x := .h _ _) (y := .h _ _) ⟨rfl, (X.F.ws _).trans (args' F d1 d2.2 [_, _, _, _]).symm⟩
  refine ⟨ω (.call t a), fun σ n I F => ?_⟩
  have X := ctx F
  refine X.F.opn _ _ a (miss fun z mz t s => c ?_) (X.F.ws a)
  have op : ¬ Cl σ.D z.1 := fun o => X.closed o (s.opened (by
    rw [opened_map, X.F.ws]; intro y m; obtain ⟨v, _, rfl⟩ := List.mem_map.1 m; trivial))
  rcases I.src z mz with ⟨w, k, e, -⟩ | ⟨l, -, i⟩
  · rcases e with e | e <;> rw [e] at op <;> exact absurd trivial op
  obtain ⟨_, p, y, q, b, c, e, j, _, w, d, i', f⟩ := I.opened i op
  obtain ⟨r, w2⟩ := (k.ok _ w).2.2.1
  obtain ⟨x2, i2, d2⟩ := I.val _ w2.1; cases i2.fn i'.2
  obtain ⟨x3, i3, d3⟩ := I.val _ w2.2; cases i3.fn (i'.1 _)
  have inj := fun {l l' : List Nat} => @List.map_injective_iff.2 (fun _ _ => Tm.w.inj (τ := Tag)) l l'
  rcases f with ⟨g, -, τ, sg, f⟩ | ⟨-, f⟩ <;> rw [f] at s
  · obtain ⟨m, w3, -⟩ := (k.ok _ w).2.1 g
    exact ⟨_, p, y, q, b, c, r, m, w, w2, .inl ⟨g, w3, s.1, τ, sg, inj (((X.F.ws _).symm.trans s.2).trans (args F d (by cases g; exacts [X.w _, X.hit d2]) _ _ _))⟩⟩
  · obtain ⟨m, w3⟩ := (k.ok _ w).2.2.2
    exact ⟨_, p, y, q, b, c, r, m, w, w2, .inr ⟨w3, s.1, inj (((X.F.ws _).symm.trans s.2).trans (args' F d d3 [_, _, _, _]))⟩⟩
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
end PrivacyGame.PrimeChecked
