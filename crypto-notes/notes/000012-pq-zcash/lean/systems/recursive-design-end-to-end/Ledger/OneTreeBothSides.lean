import PrunedLedger.HidingBound
import Ledger.TermCode
/-! One tree for both sides, for the play that reads rcm* first -/
namespace PrunedLedger
open Hide Classical
section
variable {U : Nat} (P : Params) (S : Scheme Nat) (rs : List Nat) (ω : K Tag Nat → Nat) (N : Nat)
def Step' (m : Pair U) : Prop := ∀ (R : Rec U) B pl cm sh o (K : Bool → Reply → Hon U T → Box → Play Tag),
  RecOk P R sh o → (∀ t, ∀ a ∈ R.names t m, (R.note t a).isSome) →
  R.verdict P false cm m = R.verdict P true cm m → R.Fair P B cm m →
  (∀ r B' sh' o' pl', RecOk P (R.after m r) sh' o' → Sim N ω (tm P (envT S rs)) sh' o'
    (fun s h => K s r h B') (Inv P (envT S rs) ω (R.after m r) B' pl')) →
  Sim N ω (tm P (envT S rs)) sh o
    (fun s h => moveT' P S rs h B (m.move s) fun r => K s r.1 r.2.1 r.2.2) (Pre P S rs ω R B pl cm m)
end
variable {U : Nat} {P : Params} {E : Env U T} {S : Scheme Nat} {rs : List Nat} {ω : K Tag Nat → Nat} {N : Nat}
  {R R' : Rec U} {sh o : Sh} {B : Box} {pl} {σ : Hid (Hon U T) (Id U)}
local notation "ET" => envT S rs
local notation "tt" => tm P (envT S rs)
theorem midC {D n} (i : Inv P ET ω R B pl { σ with D := D }) (s1 : D ⊆ σ.D)
    (s3 : ∀ y ∈ σ.D, y ∈ D ∨ y.1.Wf (· ∈ σ.h.plans)) (F : σ.Fix ω tt n) : Ctx P S rs ω (· ∈ σ.h.plans) σ.D σ.ans n :=
  mkCtx (fun e m => (i.know.msk e m).imp fun _ g => s1 g) (fun y g => (s3 y g).elim (i.wf y) id) F
def rcI (p : Nat) (i : Option (Bool → Nat)) (s : Bool) (h : Hon U T) : Id U :=
  (h.plans[p]?.map fun e => rcId e (i.map (· s))).getD (.r 0)
theorem show_pk' (hP : P.Ok) (k : RecOk P R sh o) (y : Bool → Payee U) (f : Bool → Sy U) (fit : (R.pk false (y false)).Fit (R.pk true (y true)))
    (f1 : ∀ s a k, f s = .pk a k → y s = .addr a k) (f2 : ∀ s a k, R.pk s (y s) = .pk a k → f s = .pk a k)
    (J : Bool → List (List Nat) → Prop) {xs} (hx : ∀ s π h, Link P ET R s π h → ∀ y ∈ xs s h, y.1.Wf (· ∈ h.plans) ∧ y.1.tag ≠ .pk) {o'} {K : Bool → Hon U T → Nat → Play Tag}
    (h : ∀ a, (∀ s, (R.addPk f a).pk s (y s) = .w a) →
      Sim N ω tt sh o' (fun s h => K s h a) (Mid (fun σ => Inv P ET ω (R.addPk f a) B pl σ ∧ J σ.s σ.π) xs)) :
    Sim N ω tt sh o' (fun s h => .shw ((y s).get ET) (K s h)) (Mid (fun σ => Inv P ET ω R B pl σ ∧ J σ.s σ.π) xs) := by
  have c : (∃ a, ∀ s, R.pk s (y s) = .w a) ∨ ∀ s, ∃ a k, R.pk s (y s) = .pk a k := by
    cases e0 : R.pk false (y false) <;> cases e1 : R.pk true (y true) <;> simp [e0, e1, Sy.Fit] at fit ⊢
    exact fit.symm
  rcases c with ⟨a, c⟩ | c
  · refine Sim.old (v := a) (fun σ n ⟨D, i, s1, _, s3⟩ F => (midC i.1 s1 (fun y g => (s3 y g).imp_right fun g => (hx _ _ _ i.1.link y g).1) F).kn
      ((i.1.know.pk_w (c _)).imp_right fun ⟨a, k, q, m⟩ => ⟨a, k, q, s1 m⟩)) ((h a fun s => pk_keep (c s)).weak
      fun σ n ⟨D, ⟨i, j⟩, s⟩ F => ⟨D, ⟨⟨i.link.same rfl, i.wf, ⟨fun a k v m => let ⟨x, m, e⟩ := i.know.pkS a k v m; ⟨x, List.mem_append_left _ m, e⟩,
        fun x m a' k' e => ?_, i.know.rcS, i.know.rcC, i.know.msk⟩, i.src, i.rel, i.box, i.plc⟩, j⟩, s⟩)
    rcases List.mem_append.1 m with m | m
    · exact i.know.pkC x m _ _ e
    · cases List.mem_singleton.1 m
      have := c σ.s; rw [f1 _ _ _ e] at this
      simp only [Rec.pk] at this; split at this
      · rename_i x hx
        have g := i.know.pkC x (List.mem_of_find?_eq_some hx) _ _ (by simpa using List.find?_some hx)
        rwa [Sy.w.inj this] at g
      · cases this
  · choose a κ c using c
    have ya := fun s => f1 _ _ _ (f2 _ _ _ (c s))
    refine Sim.new' (fun s _ => .pk (a s) (κ s)) (fun σ n ⟨D, ⟨i, j⟩, s1, s2, s3⟩ F => ⟨by rw [ya]; rfl, ?_, fun v => ?_⟩) fun v => h v fun s => ?_
    · have C := midC i s1 (fun y g => (s3 y g).imp_right fun g => (hx _ _ _ i.link y g).1) F
      refine C.fresh trivial (C.closed (by simp [Id.tag])) fun ⟨z, u⟩ g q => ?_
      obtain rfl := q.eq (.inl (by simp [Id.tag]))
      obtain ⟨x, m, e⟩ := i.know.pkS _ _ _ ((s3 _ g).resolve_right fun g => (hx _ _ _ i.link _ g).2 rfl)
      have := c σ.s; rw [ya] at this
      simp only [Rec.pk] at this; split at this
      · cases this
      · rename_i hn; exact List.find?_eq_none.1 hn x m (by simpa using e)
    · refine ⟨(.pk (a σ.s) (κ σ.s), v) :: D, ⟨⟨i.link.same rfl, List.forall_mem_cons.2 ⟨trivial, i.wf⟩, ⟨fun a' k' u m => ?_, fun x m a' k' e => ?_,
        fun p e l u m d => i.know.rcS p e l u m ((List.mem_cons.1 d).resolve_left fun q =>
          rc_ne (by simp [Id.tag]) (congrArg Prod.fst q)),
        fun op m e g => (i.know.rcC op m e g).imp (.tail _) (.tail _), fun e m => (i.know.msk e m).imp fun _ => .tail _⟩,
        List.forall_mem_cons.2 ⟨.inl (by simp [Id.tag]), i.src⟩, fun r m e g k ok => (i.rel r m e g k ok).grow (fun _ => .tail _)
          (List.forall_mem_cons.2 ⟨.inr (by simp [Id.tag]), fun _ => .inl⟩), i.box, i.plc⟩, j⟩, List.cons_subset_cons _ s1,
        fun _ g => .tail _ (s2 g), List.forall_mem_cons.2 ⟨.inl (.head _), fun y g => (s3 y g).imp_left (.tail _)⟩⟩
      · rcases List.mem_cons.1 m with m | m
        · cases m; exact ⟨(f, v), by simp [Rec.addPk], f2 _ _ _ (c _)⟩
        · obtain ⟨x, m, e⟩ := i.know.pkS _ _ _ m; exact ⟨x, List.mem_append_left _ m, e⟩
      · rcases List.mem_append.1 m with m | m
        · exact .tail _ (i.know.pkC x m _ _ e)
        · cases List.mem_singleton.1 m
          cases (f2 _ _ _ (c σ.s)).symm.trans e; exact .head _
    · have := c s; rw [ya] at this ⊢
      simp only [Rec.pk, Rec.addPk, List.find?_append] at this ⊢
      cases e : R.pks.find? (·.1 s = .pk (a s) (κ s)) <;> simp only [e] at this ⊢
      · simp [f2 _ _ _ (c s)]
      · cases this

theorem rc_first (hP : P.Ok) (k : RecOk P R sh o) {p : Nat} {i : Option (Bool → Nat)} {fee x} (hx : R.plans[p]? = some x)
    {y : Bool → Payee U} {v v0} (src : ∀ s, (x s).2.1.src (i.map (· s)) = some (y s, v))
    (fair : ∀ o ∈ R.opened, o.p = p → (o.i.map (· false) = i.map (· false) ↔ o.i.map (· true) = i.map (· true)))
    {o'} {K : Bool → Hon U T → Nat → Play Tag}
    (h : ∀ c, Sim N ω tt sh o' (fun s h => K s h c) (Mid (fun σ => Inv P ET ω R B pl σ ∧
      ∀ j, i = some j → (perm (σ.π.getD p [])).idxOf ((x σ.s).2.1.ins.length + j σ.s) = v0) fun s h => [(rcI p i s h, c)])) :
    Sim N ω tt sh o' (fun s h => .shw ((nameOf p (i.map (· s)) fee).get P ET h).rcm (K s h)) fun σ => Inv P ET ω R B pl σ ∧
      ∀ j, i = some j → (perm (σ.π.getD p [])).idxOf ((x σ.s).2.1.ins.length + j σ.s) = v0 := by
  let I := fun σ : Hid (Hon U T) (Id U) => Inv P ET ω R B pl σ ∧
      ∀ j, i = some j → (perm (σ.π.getD p [])).idxOf ((x σ.s).2.1.ins.length + j σ.s) = v0
  let ps := fun s (h : Hon U T) => (h.plans[p]?.map fun e => psId P e (i.map (· s))).getD (.r 0)
  let rc := fun s (h : Hon U T) => (h.plans[p]?.map fun e => rcId e (i.map (· s))).getD (.r 0)
  have both : ∀ op ∈ R.opened, op.p = p → ∀ s t, op.at s = i.map (· s) → op.at t = i.map (· t) := fun op m e s t g => by
    cases s <;> cases t; exacts [g, (fair op m e).1 g, (fair op m e).2 g, g]
  have ent : ∀ {s π h}, Link P ET R s π h → ∃ e, h.plans[p]? = some e ∧ ps s h = psId P e (i.map (· s)) ∧
      rc s h = rcId e (i.map (· s)) ∧ ((nameOf p (i.map (· s)) fee).get P ET h).ψ = tt (ps s h) ∧
      ((nameOf p (i.map (· s)) fee).get P ET h).rcm = tt (rc s h) ∧ e.q.ins.length = (x s).2.1.ins.length ∧
      (e.ord ET).map (·.2) = perm (π.getD p []) ∧ e.q.n = (x false).2.1.n ∧
      ∀ j, i = some j → ∃ z, e.q.outs[j s]? = some z := fun {s π h} l => by
    obtain ⟨e, m⟩ := l.ex hx
    have := l.made hP k (fee := fee) hx m (src s)
    obtain ⟨_, q, _, g⟩ := l.ent p x e hx m
    refine ⟨e, m, by simp only [ps, m]; rfl, by simp only [rc, m]; rfl, by simp only [ps, m, this.2.2]; rfl,
      by simp only [rc, m, this.2.2]; rfl, by simp [q, Ask.get], g,
      by rw [q, get_n, (k.shape x (List.mem_of_getElem? hx) s).2.1], ?_⟩
    rintro j rfl; exact ⟨_, this.2.1⟩
  by_cases op : ∃ op ∈ R.opened, op.p = p ∧ op.at false = i.map (· false)
  · obtain ⟨op, mo, rfl, g⟩ := op
    have mem : ∀ σ, I σ → (rc σ.s σ.h, op.rcm) ∈ σ.D ∧ (ps σ.s σ.h, op.ψ) ∈ σ.D := fun σ i => by
      obtain ⟨e, m, e1, e2, -⟩ := ent i.1.link
      rw [e1, e2, ← both op mo rfl _ _ g]; exact i.1.know.rcC op mo e m
    refine Sim.old (v := op.rcm) (fun σ n i F => ?_) ((h _).weak fun σ n i F =>
      ⟨σ.D, i, fun _ g => g, List.cons_subset.2 ⟨(mem σ i).1, List.nil_subset _⟩, fun _ => .inl⟩)
    obtain ⟨e, m, -, -, -, e1, -⟩ := ent i.1.link; rw [e1]; exact (i.1.rd hP k F).C.hit (mem σ i).1
  have no : ∀ s, ∀ z ∈ R.opened, z.p = p → z.at s ≠ i.map (· s) := fun s z m a g => op ⟨z, m, a, both z m a _ _ g⟩
  refine Sim.new' rc (fun σ n i' F => ?_) h
  obtain ⟨e, m, -, e2, -, e3, -⟩ := ent i'.1.link
  have w := rc_wf (G := (· ∈ σ.h.plans)) (i := i.map (· σ.s)) (List.mem_of_getElem? m)
  have C := (i'.1.rd hP k F).C
  refine ⟨e3, ?_, fun c => ⟨σ.D, i', fun _ => .tail _, List.cons_subset.2 ⟨.head _, List.nil_subset _⟩,
    List.forall_mem_cons.2 ⟨.inr (.head _), fun _ => .inl⟩⟩⟩
  rw [e2]
  refine C.fresh w.1 (C.closed (by simp [w.2])) fun ⟨z, u⟩ g q => ?_
  obtain rfl := q.eq (.inl (by simp [w.2]))
  obtain ⟨z, a, b, c⟩ := i'.1.know.rcS _ _ _ _ m g; exact no _ z a b c
theorem opn_rest' (hP : P.Ok) (k : RecOk P R sh o) {p : Nat} {i : Option (Bool → Nat)} {fee x} (hx : R.plans[p]? = some x)
    {y : Bool → Payee U} {v v0} (src : ∀ s, (x s).2.1.src (i.map (· s)) = some (y s, v))
    (fair : ∀ o ∈ R.opened, o.p = p → (o.i.map (· false) = i.map (· false) ↔ o.i.map (· true) = i.map (· true)))
    {o' c} {K : Bool → Hon U T → Nat → Nat → Play Tag}
    (h : ∀ b c, Sim N ω tt sh o' (fun s h => K s h b c) (Inv P ET ω { R with opened := R.opened ++ [⟨p, i, b, c⟩] } B
      fun p' j => if p' = p ∧ some j = i.map (· false) then v0 else pl p' j)) :
    Sim N ω tt sh o' (fun s h => .shw ((nameOf p (i.map (· s)) fee).get P ET h).ψ fun b =>
      .shw ((nameOf p (i.map (· s)) fee).get P ET h).rcm (K s h b)) (Mid (fun σ => Inv P ET ω R B pl σ ∧
      ∀ j, i = some j → (perm (σ.π.getD p [])).idxOf ((x σ.s).2.1.ins.length + j σ.s) = v0) fun s h => [(rcI p i s h, c)]) := by
  let I := fun σ : Hid (Hon U T) (Id U) => Inv P ET ω R B pl σ ∧
      ∀ j, i = some j → (perm (σ.π.getD p [])).idxOf ((x σ.s).2.1.ins.length + j σ.s) = v0
  let ps := fun s (h : Hon U T) => (h.plans[p]?.map fun e => psId P e (i.map (· s))).getD (.r 0)
  let rc := fun s (h : Hon U T) => (h.plans[p]?.map fun e => rcId e (i.map (· s))).getD (.r 0)
  have both : ∀ op ∈ R.opened, op.p = p → ∀ s t, op.at s = i.map (· s) → op.at t = i.map (· t) := fun op m e s t g => by
    cases s <;> cases t; exacts [g, (fair op m e).1 g, (fair op m e).2 g, g]
  have ent : ∀ {s π h}, Link P ET R s π h → ∃ e, h.plans[p]? = some e ∧ ps s h = psId P e (i.map (· s)) ∧
      rc s h = rcId e (i.map (· s)) ∧ ((nameOf p (i.map (· s)) fee).get P ET h).ψ = tt (ps s h) ∧
      ((nameOf p (i.map (· s)) fee).get P ET h).rcm = tt (rc s h) ∧ e.q.ins.length = (x s).2.1.ins.length ∧
      (e.ord ET).map (·.2) = perm (π.getD p []) ∧ e.q.n = (x false).2.1.n ∧
      ∀ j, i = some j → ∃ z, e.q.outs[j s]? = some z := fun {s π h} l => by
    obtain ⟨e, m⟩ := l.ex hx
    have := l.made hP k (fee := fee) hx m (src s)
    obtain ⟨_, q, _, g⟩ := l.ent p x e hx m
    refine ⟨e, m, by simp only [ps, m]; rfl, by simp only [rc, m]; rfl, by simp only [ps, m, this.2.2]; rfl,
      by simp only [rc, m, this.2.2]; rfl, by simp [q, Ask.get], g,
      by rw [q, get_n, (k.shape x (List.mem_of_getElem? hx) s).2.1], ?_⟩
    rintro j rfl; exact ⟨_, this.2.1⟩
  have fin : ∀ b c σ, Mid I (fun s h => [(rc s h, c), (ps s h, b)]) σ →
      Inv P ET ω { R with opened := R.opened ++ [⟨p, i, b, c⟩] } B
        (fun p' j => if p' = p ∧ some j = i.map (· false) then v0 else pl p' j) σ := by
    rintro b c σ ⟨D, ⟨I, J⟩, s1, s2, s3⟩
    obtain ⟨e, m, e1, e2, -, -, e3, e4, -⟩ := ent I.link
    dsimp only at m e1 e2 e3 e4 J s2 s3
    rw [e1, e2] at s2 s3
    have w := rc_wf (G := (· ∈ σ.h.plans)) (i := i.map (· σ.s)) (List.mem_of_getElem? m)
    have pt := ps_tag (P := P) e (i.map (· σ.s))
    have s3 : ∀ y ∈ σ.D, y ∈ D ∨ y.1 = rcId e (i.map (· σ.s)) ∨ y.1 = psId P e (i.map (· σ.s)) := fun y g =>
      (s3 y g).imp_right fun g => by simp at g; rcases g with rfl | rfl <;> simp
    refine ⟨I.link.same rfl, fun y g => ?_, ⟨fun a κ u g => ?_, fun x m a κ e => s1 (I.know.pkC x m a κ e), fun p' e' l u m' g => ?_,
      fun op g e' m' => ?_, fun e m => (I.know.msk e m).imp fun _ g => s1 g⟩, fun y g => ?_, fun r m e g κ ok => (I.rel r m e g κ ok).grow s1 fun y g => ?_, I.box, fun op g j hj e' m' => ?_⟩
    · rcases s3 y g with g | g | g
      · exact I.wf y g
      · exact g ▸ w.1
      · rw [g]; cases i <;> exact List.mem_of_getElem? m
    · rcases s3 _ g with g | g | g
      · exact I.know.pkS _ _ _ g
      · exact absurd g.symm (rc_ne (by simp [Id.tag]))
      · rw [← g] at pt; simp [Id.tag] at pt
    · rcases s3 _ g with g | g | g
      · obtain ⟨op, a, g⟩ := I.know.rcS _ _ _ _ m' g; exact ⟨op, List.mem_append_left _ a, g⟩
      · obtain ⟨rfl, rfl⟩ := rc_inj g
        exact ⟨_, List.mem_append_right _ (.head _), I.link.idx m m', rfl⟩
      · exact absurd g (rc_ne (by rcases pt with t | t <;> simp [t]))
    · rcases List.mem_append.1 g with g | g
      · exact (I.know.rcC op g e' m').imp (s1 ·) (s1 ·)
      · cases List.mem_singleton.1 g; cases m.symm.trans m'; exact ⟨s2 (.head _), s2 (.tail _ (.head _))⟩
    · rcases s3 y g with g | g | g
      · exact (I.src y g).imp_right (.imp_right (.imp_right fun ⟨op, a, g⟩ => ⟨op, List.mem_append_left _ a, g⟩))
      · exact .inl (by simp [g, w.2])
      · exact .inr (.inr (.inr ⟨_, List.mem_append_right _ (.head _), e, m, g⟩))
    · exact (s3 y g).imp_right fun g => by
        rcases g with g | g; simp [g, w.2]; rcases pt with t | t <;> simp [g, t]
    · have hit : op.p = p → op.at σ.s = i.map (· σ.s) → ((e'.ord ET).map (·.2)).idxOf (e'.q.ins.length + j σ.s) = v0 := fun a b => by
        rw [a] at m'; cases m.symm.trans m'
        cases i with
        | none => simp [Opd.at, hj] at b
        | some j' => simp [Opd.at, hj] at b; rw [e3, e4, b]; exact J j' rfl
      rcases List.mem_append.1 g with g | g
      · split
        · rename_i q; exact hit q.1 (both op g q.1 false _ (by rw [← q.2, Opd.at, hj]; rfl))
        · exact I.plc op g j hj e' m'
      · cases List.mem_singleton.1 g
        rw [if_pos ⟨rfl, by rw [show i = some j from hj]; rfl⟩]; exact hit rfl rfl
  have ctx : ∀ b (σ : Hid (Hon U T) (Id U)) n D, I { σ with D := D } → D ⊆ σ.D → (∀ y ∈ σ.D, y ∈ D ∨ y ∈ [(rc σ.s σ.h, c), (ps σ.s σ.h, b)]) →
      σ.Fix ω tt n → Ctx P S rs ω (· ∈ σ.h.plans) σ.D σ.ans n := fun b σ n D i' s1 s3 F => by
    obtain ⟨e, m, e1, e2, -⟩ := ent i'.1.link
    dsimp only at m e1 e2
    refine midC i'.1 s1 (fun y g => (s3 y g).imp_right fun g => ?_) F
    simp only [List.mem_cons, List.not_mem_nil, or_false] at g
    rcases g with rfl | rfl
    · rw [e2]; exact (rc_wf (List.mem_of_getElem? m)).1
    · rw [e1]; cases i <;> exact List.mem_of_getElem? m
  have two : ∀ b, Sim N ω tt sh o' (fun s h => .shw ((nameOf p (i.map (· s)) fee).get P ET h).rcm (K s h b))
      (Mid I fun s h => [(rc s h, c), (ps s h, b)]) := fun b =>
    Sim.old (v := c) (fun σ n ⟨D, i', s1, s2, s3⟩ F => by
      obtain ⟨e, m, -, -, -, e1, -⟩ := ent i'.1.link
      exact e1 ▸ (ctx b σ n D i' s1 s3 F).hit (s2 (.head _))) ((h b c).weak fun σ _ g _ => fin b c σ g)
  have old : ∀ b, (∀ σ, I σ → (ps σ.s σ.h, b) ∈ σ.D) → Sim N ω tt sh o' (fun s h =>
      .shw ((nameOf p (i.map (· s)) fee).get P ET h).ψ fun b => .shw ((nameOf p (i.map (· s)) fee).get P ET h).rcm (K s h b))
      (Mid I fun s h => [(rc s h, c)]) := fun b mem =>
    Sim.old (v := b) (fun σ n ⟨D, i', s1, s2, s3⟩ F => by
      obtain ⟨e, m, -, -, e1, -⟩ := ent i'.1.link
      exact e1 ▸ (ctx b σ n D i' s1 (fun y g => (s3 y g).imp_right fun g => List.mem_cons.2 (.inl (List.mem_singleton.1 g))) F).hit
        (s1 (mem _ i'))) ((two b).weak fun σ _ ⟨D, i', s1, s2, s3⟩ _ => ⟨D, i', s1,
      List.cons_subset.2 ⟨s2 (.head _), List.cons_subset.2 ⟨s1 (mem _ i'), List.nil_subset _⟩⟩,
      fun y g => (s3 y g).imp_right fun g => List.mem_cons.2 (.inl (List.mem_singleton.1 g))⟩)
  by_cases op : ∃ op ∈ R.opened, op.p = p ∧ op.at false = i.map (· false)
  · obtain ⟨op, mo, rfl, g⟩ := op
    have mem : ∀ σ, I σ → (rc σ.s σ.h, op.rcm) ∈ σ.D ∧ (ps σ.s σ.h, op.ψ) ∈ σ.D := fun σ i => by
      obtain ⟨e, m, e1, e2, -⟩ := ent i.1.link
      rw [e1, e2, ← both op mo rfl _ _ g]; exact i.1.know.rcC op mo e m
    exact old _ fun σ i => (mem σ i).2
  have no : ∀ s, ∀ z ∈ R.opened, z.p = p → z.at s ≠ i.map (· s) := fun s z m a g => op ⟨z, m, a, both z m a _ _ g⟩
  by_cases rl : ∃ r ∈ R.rels, r.1 = p
  · obtain ⟨r, hr, rfl⟩ := rl
    let κ : Key := if i.isSome then .tg v0 true else .A (((x false).2.1.n + P.C - 1) / P.C - 1)
    have mem : ∀ σ, I σ → (ps σ.s σ.h, word r.2 κ) ∈ σ.D := fun σ i' => by
      obtain ⟨e, m, e1, -, -, -, e3, e4, e5, e6⟩ := ent i'.1.link
      have c0 := i'.1.link.c_pos hP k m
      rw [e1]
      cases i with
      | none =>
        have := (i'.1.rel r hr e m (.A (e.q.c P - 1)) (show _ < e.q.c P by omega)).mem (.inl (by simp [rid, Id.tag]))
        simp only [κ, ← e5]; exact this
      | some j =>
        obtain ⟨z, hz⟩ := e6 j rfl
        obtain ⟨pl', g⟩ := ord_out (E := ET) hz
        have q := ord_idx g
        rw [e4, e3, i'.2 j rfl] at q; subst q
        have := (i'.1.rel r hr e m (.tg v0 true) (ord_lt g)).mem (.inl (by simp [rid_out g, Id.tag]))
        rw [rid_out g] at this; exact this
    exact old _ mem
  · refine Sim.new' ps (fun σ n ⟨D, i', s1, s2, s3⟩ F => ?_) two
    obtain ⟨e, m, e1, e2, e3, -⟩ := ent i'.1.link
    dsimp only at m e1 e2 e3
    have pt := ps_tag (P := P) e (i.map (· σ.s))
    have C := ctx 0 σ n D i' s1 (fun y g => (s3 y g).imp_right fun g => List.mem_cons.2 (.inl (List.mem_singleton.1 g))) F
    refine ⟨e3, ?_, fun b => ⟨D, i', fun _ g => .tail _ (s1 g), List.cons_subset.2 ⟨.tail _ (s2 (.head _)), List.cons_subset.2 ⟨.head _, List.nil_subset _⟩⟩,
      List.forall_mem_cons.2 ⟨.inr (.tail _ (.head _)), fun y g => (s3 y g).imp_right fun g => List.mem_cons.2 (.inl (List.mem_singleton.1 g))⟩⟩⟩
    rw [e1]
    refine C.fresh (by cases i <;> exact List.mem_of_getElem? m) (C.closed (by rcases pt with t | t <;> simp [t])) fun ⟨z, u⟩ g q => ?_
    obtain rfl := q.eq (.inl (by rcases pt with t | t <;> simp [t]))
    have g := (s3 _ g).resolve_right fun g => rc_ne (by rcases pt with t | t <;> simp [t])
      (e2.symm.trans (congrArg Prod.fst (List.mem_singleton.1 g)).symm)
    rcases i'.1.src _ g with g | ⟨l, _, g⟩ | ⟨r, hr, e', m', κ, _, g⟩ | ⟨z, a, e', m', g⟩
    · rcases pt with t | t <;> simp [t] at g
    · dsimp only at g; rw [g] at pt; simp [nid, Id.tag] at pt
    · obtain rfl := rid_ps g; exact rl ⟨r, hr, i'.1.link.idx m' m⟩
    · obtain ⟨rfl, g2⟩ := ps_inj g; exact no _ z a (i'.1.link.idx m' m) g2.symm

theorem step_chg (hP : P.Ok) (p i fee) (hi : i = none) : Step' P S rs ω N (.opn (U := U) p i fee) := by
  intro R B pl cm sh o K k nm _ fair h
  obtain ⟨⟨a, ha, b, hb, hv, fit⟩, fair, hf⟩ := fair
  have vx : ∀ s, (R.note s (nameOf p (i.map (· s)) fee)).isSome := fun s => nm s _ (.head _)
  obtain ⟨x, hx⟩ : ∃ x, R.plans[p]? = some x := by
    have := vx false; cases hx : R.plans[p]? <;> cases i <;> simp [nameOf, Rec.note, hx] at this ⊢
  have : ∀ s, ∃ y v, (x s).2.1.src (i.map (· s)) = some (y, v) ∧ R.note s (nameOf p (i.map (· s)) fee) =
      some (R.made s p (i.map (· s)) y (if i.isSome then v else v - fee)) := fun s => by
    have := vx s
    cases i with
    | none => exact ⟨_, _, rfl, by simp [nameOf, Rec.note, hx]⟩
    | some j =>
      simp [nameOf, Rec.note, hx] at this
      exact ⟨_, _, List.getElem?_eq_getElem this, by simp [nameOf, Rec.note, hx, this]⟩
  choose y v src nt using this
  have mp : ∀ s p i y u, (R.made s p i y u).pk = R.pk s y ∧ (R.made s p i y u).v = u := fun s p i y u => by
    unfold Rec.made; split <;> exact ⟨rfl, rfl⟩
  cases (nt false).symm.trans ha; cases (nt true).symm.trans hb
  simp only [mp] at hv fit
  have vv : ∀ s, v s = v false := by
    intro s; cases s; rfl
    cases i with
    | some => exact hv.symm
    | none =>
      have h0 := hf rfl x hx false; have h1 := hf rfl x hx true
      have e0 := src false; have e1 := src true
      simp [Ask.src] at e0 e1 hv; omega
  simp only [vv] at src nt
  generalize v false = v0 at *
  have main : ∀ o' w, (∀ z ∈ o', z ∈ o ∨ z.1 = p ∧ ∃ j, i = some j ∧ ∀ s, z.2 s = (R.ins s p).length + j s) →
      Sim N ω tt sh o' (fun s h => .dec ((nameOf p (i.map (· s)) fee).get P ET h).rcm fun _ => moveT P S rs h B (.opn (nameOf p (i.map (· s)) fee)) fun r => K s r.1 r.2.1 r.2.2)
        fun σ => Inv P ET ω R B pl σ ∧
          ∀ j, i = some j → (perm (σ.π.getD p [])).idxOf ((x σ.s).2.1.ins.length + j σ.s) = w := fun o' w ho => by
    refine Sim.dec (rc_first hP k hx src fair fun c => ?_)
    refine Sim.mono (show_pk' (B := B) (pl := pl) hP k y (fun s => R.pk s (y s)) fit (fun s a κ e => ?_) (fun _ _ _ e => e)
      (fun s π => ∀ j, i = some j → (perm (π.getD p [])).idxOf ((x s).2.1.ins.length + j s) = w)
      (xs := fun s h => [(rcI p i s h, c)]) (fun s π h l z g => ?_)
      (K := fun s h a => .shw (.w (if i.isSome then v0 else v0 - fee)) fun u =>
        .shw ((nameOf p (i.map (· s)) fee).get P ET h).ψ fun b => .shw ((nameOf p (i.map (· s)) fee).get P ET h).rcm fun c =>
          K s (.words [a, u, b, c]) h B) fun a pa =>
      Sim.old (x := fun _ _ => .w _) (fun σ n _ F => F.w _) (opn_rest' hP (k.addPk _ a) hx src fair fun b c => ?_))
      fun σ n g F => ⟨g, fun b u t => ?_⟩
    · cases hy : y s with
      | word => rw [hy] at e; cases e
      | addr => rw [hy] at e; simp only [Rec.pk] at e; split at e <;> cases e; rfl
    · obtain ⟨e, m⟩ := l.ex hx
      have w := rc_wf (G := (· ∈ h.plans)) (i := i.map (· s)) (List.mem_of_getElem? m)
      rw [List.mem_singleton.1 g, show rcI p i s h = rcId e (i.map (· s)) by simp [rcI, m]]
      exact ⟨w.1, by simp [w.2]⟩
    · have e : R.after (.opn p i fee) (.words [a, if i.isSome then v0 else v0 - fee, b, c]) =
          { R.addPk (fun s => R.pk s (y s)) a with opened := R.opened ++ [⟨p, i, b, c⟩] } := by
        simp only [Rec.after, Rec.addPk, nt, Option.map_some, Option.getD_some, mp]
      have k1 := k.addPk (fun s => R.pk s (y s)) a
      have := h (.words [a, if i.isSome then v0 else v0 - fee, b, c]) B sh o'
        (fun p' j => if p' = p ∧ some j = i.map (· false) then w else pl p' j)
      rw [e] at this
      refine this ⟨fun x m s y hy => note_some (by rfl) (k.names x m s y hy), k.shape, fun op m => ?_, k.rel,
        fun l m s => note_some (by rfl) (k.lst l m s), k.sh, fun z m => ?_⟩
      · rcases List.mem_append.1 m with m | m
        · exact k1.opd op m
        · cases List.mem_singleton.1 m; exact ⟨x, hx, a, v0, fun s => ⟨y s, src s, pa s⟩⟩
      · rcases ho z m with m | ⟨g1, g2⟩
        · obtain ⟨op, m, g⟩ := k.o z m; exact ⟨op, List.mem_append_left _ m, g⟩
        · exact ⟨_, List.mem_append_right _ (.head _), g1.symm, g2⟩
    · obtain ⟨D, g, -⟩ := g
      obtain ⟨e, m⟩ := g.1.link.ex hx
      have := (g.1.link.made hP k (fee := fee) hx m (src σ.s)).2.2
      dsimp only at this
      have e1 : ((nameOf p (i.map (· σ.s)) fee).get P ET σ.h).pk = (y σ.s).get ET := by rw [this]
      have e2 : ((nameOf p (i.map (· σ.s)) fee).get P ET σ.h).v = if i.isSome then v0 else v0 - fee := by rw [this]; simp
      rw [← e1, ← e2] at t; exact t
  subst hi; exact (main o 0 fun _ => .inl).weak fun _ _ g _ => ⟨g.1, nofun⟩
theorem Step.up {m : Pair U} (st : Step P S rs ω N m) (ne : ∀ s p fee, m.move s ≠ .opn (.change p fee)) :
    Step' P S rs ω N m := fun R B pl cm sh o K a b c d e =>
  (st R B pl cm sh o K a b c d e).mono fun σ _ i F => ⟨i, fun _ _ => moveT'_ub F rs σ.h B (ne σ.s) _⟩
theorem steps' (hP : P.Ok) {ω} (rs) : ∀ m : Pair U, Step' P S rs ω N m
  | .address x => step_address hP x | .opn p (some i) fee => step_opn hP p (some i) fee
  | .opn p none fee => step_chg hP p none fee rfl | .list x f => step_list hP x f
  | .credit x => (step_credit hP x).up nofun | .plan x => step_plan hP x | .release p ch ℓ fee => (step_release hP p ch ℓ fee).up nofun
theorem cms' (hP : P.Ok) (k : RecOk P R sh o) : ∀ (l : List (Note Nat)) (ps : List (Note Nat × Nat))
    {K : Bool → (Note Nat → Nat) → Adv U},
    let J := fun (ps : List (Note Nat × Nat)) (σ : Hid (Hon U T) (Id U)) =>
      Inv P ET ω R B pl σ ∧ ∀ y ∈ ps, y.2 ∈ σ.ans ∧ ∀ σ n, Inv P ET ω R B pl σ → σ.Fix ω tt n → n (cmW y.1) = .w y.2
    (∀ cm, Sim N ω tt sh o (fun s h => gameT' P S rs (K s cm) h B) (J (l.map (fun x => (x, cm x)) ++ ps))) →
    Sim N ω tt sh o (fun s h => gameT' P S rs (askCm l (K s)) h B) (J ps)
  | [], _, _ => fun h => h _
  | x :: l, ps, K => by
    intro J h
    obtain ⟨κ, g⟩ := ask_det (S := S) (rs := rs) (ω := ω) (B := B) (pl := pl) hP k .own [x.rcm, x.pk]
    obtain ⟨v, g'⟩ := ask_det (S := S) (rs := rs) (ω := ω) (B := B) (pl := pl) hP k .cm [κ, x.ψ, x.v]
    refine Sim.ask (I' := J ps) (fun σ n i F => ⟨g σ n i.1 F, i.1.hear κ, fun y m => (i.2 y m).imp_left (.tail _)⟩)
      (Sim.ask (I' := J ((x, v) :: ps)) (fun σ n i F => ⟨g' σ n i.1 F, i.1.hear v, List.forall_mem_cons.2
        ⟨⟨.head _, fun σ n i F => ?_⟩, fun y m => (i.2 y m).imp_left (.tail _)⟩⟩)
      (cms' hP k l _ (K := fun s cm => K s fun y => if y = x then v else cm y) fun cm => (h _).weak
        fun σ n i _ => ⟨i.1, fun y m => i.2 y ?_⟩))
    · rw [← g' σ n i F]
      exact (i.rd hP k F).C.F.congr ⟨rfl, List.cons_eq_cons.2 ⟨(g σ n i F).trans ((i.rd hP k F).C.w _).symm, rfl⟩⟩
    · simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append, List.mem_map, if_true] at m ⊢
      rcases m with rfl | ⟨z, m, rfl⟩ | m
      · simp
      · by_cases e : z = x <;> simp [e, m]
      · simp [m]
/-- the walk halts with the bit that does not count, or all forms have the values of their terms -/
theorem walks_ub {n : T → T} (w : ∀ v, n (.w v) = .w v) {s L ans u} (u0 : 0 ≤ u) {h : Hon U T} {B} {K : Adv U} : ∀ l,
    ((∀ r ∈ l, ∃ e, h.plans[r.1]? = some e ∧ r.2.fee ≤ e.q.w ∧
      (e.terms P ET r.2.e r.2.fee).map n = (r.2.shows ++ [r.2.cms]).map .w) → UB N ω (!s) (gameT' P S rs K h B) L ans n u) →
    UB N ω (!s) (gameT' P S rs (walks (.out s) K l) h B) L ans n u
  | [], g => g nofun
  | r :: l, g => by
    have z : UB N ω (!s) (.ret s) L ans n u := by cases s <;> exact u0
    show UB N ω (!s) (walkT P ET h r.1 r.2 fun b => gameT' P S rs (match Reply.words [b.toNat] with
      | .words [1] => walks (.out s) K l | _ => .out s) h B) L ans n u
    unfold walkT
    rcases m : h.plans[r.1]? with _ | e
    · exact z
    dsimp only
    by_cases le : r.2.fee ≤ e.q.w
    swap; · rw [if_neg le]; exact z
    rw [if_pos le]
    refine Det.allEq w _ _ _ _ _ _ _ _ _ ?_
    by_cases c : (e.terms P ET r.2.e r.2.fee).map n = (r.2.shows ++ [r.2.cms]).map .w
    · rw [decide_eq_true c]
      exact walks_ub w u0 l fun a => g (List.forall_mem_cons.2 ⟨⟨e, m, le, c⟩, a⟩)
    · rw [decide_eq_false c]; exact z
theorem sem_all (hP : P.Ok) (k : RecOk P R sh o) {σ : Hid (Hon U T) (Id U)} (I : Inv P ET ω R B pl σ) {r : Nat × Form}
    {cm : Note Nat → Nat} (g : ∀ a ∈ R.makes σ.s r.1 r.2.fee, ∀ x, R.plain σ.s a = some x →
      cm x ∈ σ.ans ∧ ∀ n, σ.Fix ω tt n → n (cmW x) = .w (cm x))
    {n0 n e} (F0 : σ.Fix ω tt n0) (F : σ.Fix ω tt n) (m : σ.h.plans[r.1]? = some e) (le : r.2.fee ≤ e.q.w)
    (t : (e.terms P ET r.2.e r.2.fee).map n0 = (r.2.shows ++ [r.2.cms]).map .w) : Sem P ET σ n r := by
  have X0 := I.rd hP k F0; have X := I.rd hP k F
  have := I.link.c_pos hP k m
  rw [terms_eq hP e (by omega), words_eq] at t
  have ln : r.2.pairs.length = e.q.n := by
    have := congrArg List.length t; simp [tkeys, List.length_flatMap] at this; omega
  rw [ln, List.map_map, List.map_map] at t
  refine ⟨e, m, ln, le, fun κ ok na => ?_⟩
  have t0 : n0 (tt (rid ET e r.2.e r.2.fee κ)) = .w (word r.2 κ) := List.map_inj_left.1 t κ (mem_tkeys.2 ⟨ok, na⟩)
  have w : (rid ET e r.2.e r.2.fee κ).Wf (· ∈ σ.h.plans) := rid_wf (List.mem_of_getElem? m) ok
  generalize word r.2 κ = v at *
  have fin : ∀ z, (z, v) ∈ σ.D → Eqv n (rid ET e r.2.e r.2.fee κ) z → n (tt (rid ET e r.2.e r.2.fee κ)) = .w v ∧
      (v ∈ σ.ans ∨ ∃ z, (z, v) ∈ σ.D ∧ Eqv n (rid ET e r.2.e r.2.fee κ) z) := fun z d q =>
    ⟨(X.C.F.congr (X.C.of_eqv q)).trans (X.C.hit d), .inr ⟨z, d, q⟩⟩
  by_cases c : (rid ET e r.2.e r.2.fee κ).tag = .cm
  · obtain ⟨e', i, y, u, q⟩ : ∃ e' i y u, rid ET e r.2.e r.2.fee κ = .cm e' i y u := by
      revert c; cases rid ET e r.2.e r.2.fee κ <;> simp [Id.tag]
    obtain ⟨m1, m2⟩ := X.l.makes hP k m r.2.e r.2.fee
    obtain ⟨rfl, f1, f2, -⟩ := m2 κ ok _ _ _ _ q
    rcases X0.view (m1 _ f1).1 with ⟨x, -, a, b⟩ | ⟨_, _, _, _, _, -, -, -, b, -, d⟩
    · obtain ⟨t1, t2⟩ := g _ f1 x a
      have := (X0.C.cm_plain b).trans (t2 n0 F0)
      rw [f2, cm_tm, ← q, t0] at this; cases this
      rcases X.view (m1 _ f1).1 with ⟨x', -, a', b'⟩ | ⟨_, _, _, _, _, -, -, a', -⟩ <;> cases a.symm.trans a'
      have := (X.C.cm_plain b').trans (t2 n F)
      rw [f2, cm_tm, ← q] at this; exact ⟨this, .inl t1⟩
    · rw [← (Note.mk.inj (f2.symm.trans b)).2.2.2] at d
      obtain ⟨z, dz, qz⟩ := X0.C.entry w (q ▸ X0.C.cm_closed d) t0
      exact fin z dz (.inl (qz.eq (.inl (by simp [c]))))
  obtain ⟨z, dz, qz⟩ := X0.C.entry w (X0.C.closed c) t0
  by_cases c' : (rid ET e r.2.e r.2.fee κ).tag = .nf
  swap; exact fin z dz (.inl (qz.eq (.inl c')))
  obtain ⟨y, hy, b, q⟩ := X.l.rid_nf k m ok c'
  have tz : z.tag = .nf := qz.tag ▸ c'
  obtain ⟨y', f', vy, rfl⟩ : ∃ y' f', (R.note σ.s y'.2.2).isSome ∧ z = nid P ET σ.h y' f' := by
    rcases I.src _ dz with a | ⟨l, hl, a⟩ | ⟨r', -, e', m', κ', ok', a⟩ | ⟨op, -, e', -, a⟩
    · simp [tz] at a
    · exact ⟨_, _, k.lst l hl.1 _, a⟩
    · obtain ⟨y', hy', b', q'⟩ := X.l.rid_nf k m' ok' ((show z = _ from a) ▸ tz)
      exact ⟨_, _, ((X.l.ins k m').2 y' hy').2, a.trans q'⟩
    · rw [show z = _ from a] at tz; cases h : op.at σ.s <;> simp [h, psId, Id.tag] at tz
  have v0 := ((X.l.ins k m).2 y hy).2
  exact fin _ dz (q ▸ (X.nid v0 vy).2 ((X0.nid v0 vy).1 (q ▸ qz)))
theorem pending_names {m : Pair U} {r} (hr : r ∈ R.pending_form m) (t) : R.makes t r.1 r.2.fee ⊆ R.names t m := fun a ha => by
  have : a ∈ R.more t m := List.mem_append_right _ (List.mem_flatMap.2 ⟨r, hr, ha⟩)
  cases m with
  | credit => exact .tail _ this
  | release => exact List.mem_append_right _ (List.mem_append_right _ this)
  | _ => cases hr
theorem game' {ob : Bool} (hP : P.Ok) (st : ∀ m : Pair U, Step' P S rs ω N m) : ∀ (A : AdvBox U) {R B pl sh o}, RecOk P R sh o →
    Sim N ω tt sh o (fun s h => gameT' P S rs (side2 P ob s A R) h B) (Inv P ET ω R B pl)
  | .out b, _, _, _, _, _, _ => .ret _
  | .ask c A, _, _, _, _, _, k =>
    let ⟨v, g⟩ := ask_det hP k c.1 c.2
    .ask (fun σ n i F => ⟨g σ n i F, i.hear v⟩) (game' hP st (A v) k)
  | .look A, _, B, _, _, _, k => game' hP st (A B) k
  | .boxS x w D A, R, B, pl, _, _, k => by
    refine (asks (B := B) (pl := pl) hP k D [] fun vs => (game' hP st A (pl := pl) k).weak fun σ n i _ => ?_).weak
      fun σ n i _ => ⟨i, List.nil_subset _⟩
    unfold Box.addS; split
    · exact ⟨i.1.1, i.1.2, i.1.3, i.1.4, i.1.5, i.1.6, i.1.7⟩
    · exact i.1
  | .boxV x w D A, R, B, pl, _, _, k => by
    refine (asks (B := B) (pl := pl) hP k D [] fun vs => (game' hP st A (pl := pl) k).weak fun σ n i _ => ?_).weak
      fun σ n i _ => ⟨i, List.nil_subset _⟩
    unfold Box.addV; split
    swap; exact i.1
    rename_i hc
    refine ⟨i.1.1, i.1.2, i.1.3, i.1.4, i.1.5, List.forall_mem_cons.2 ⟨.inr fun y m => ?_, i.1.6⟩, i.1.7⟩
    obtain ⟨t, a, rfl⟩ := hc.elim (fun c => outs_val c.2 y m) fun c => (c y m).elim fun c e => ⟨c.1, c.2, e.2⟩
    exact List.cons_subset_cons 0 (by simpa using i.2) (look_mem D vs _)
  | .move m A, R, B, pl, _, _, k => by
    refine (cms' (B := B) (pl := pl) hP k _ [] fun cm => ?_).weak fun σ n i _ => ⟨i, by simp⟩
    split
    swap; exact .ret _
    rename_i c
    refine (st m R B pl cm _ _ (fun s r h B => gameT' P S rs (side2 P ob s (A r) (R.after m r)) h B) k c.1 c.2.1 c.2.2
      fun r B' _ _ _ k' => game' hP st (A r) k').walk fun σ n i F u u0 g => walks_ub F.w u0 _ fun wk => g ?_
    suffices pre : ∀ t, ∀ a ∈ R.names t m, ∀ x, R.plain t a = some x →
        cm x ∈ σ.ans ∧ ∀ n, σ.Fix ω tt n → n (cmW x) = .w (cm x) from ⟨i.1, pre, fun n' F' r hr =>
      let ⟨e, me, le, t⟩ := wk r hr; sem_all hP k i.1 (fun a ha => pre _ a (pending_names hr _ ha)) F F' me le t⟩
    intro t a ha x e
    have := i.2 (x, cm x) (List.mem_append_left _ (List.mem_map_of_mem (List.mem_flatMap.2
      ⟨t, by cases t <;> simp, List.mem_filterMap.2 ⟨a, ha, e⟩⟩)))
    exact ⟨this.1, fun n => this.2 σ n i.1⟩
/-- one tree bounds both sides, for every ω -/
theorem one_tree' (hP : P.Ok) (st : ∀ rs (m : Pair U), Step' P S rs ω N m) (A : AdvBox U) (tx ob) : ∃ t : Tr, t.WF [] [] ∧
    ∀ s n, Fix ω [] [] n → UB N ω (!s) (play' P S (A.side P tx ob s)) [] [] n (t.ev N s (!s) []) := by
  obtain ⟨t, w, h⟩ := start (U := U) (P := P) (S := S) (rs := []) (ω := ω) (N := N) (List.range U)
    (K := fun s rs => gameT' P S rs (A.side P tx ob s) ⟨[], [], []⟩ ⟨[], []⟩) List.nodup_range fun rs => by
      obtain ⟨t, w, h⟩ := game' (ob := ob) hP (st rs) A (R := .init tx) (B := ⟨[], []⟩) (pl := fun _ _ => 0)
        (sh := []) (o := []) ⟨nofun, nofun, nofun, nofun, nofun, rfl, nofun⟩
      refine ⟨t, w, fun σ n i F => ?_⟩
      have e : σ.L (tm P (envT S [])) = σ.L (tm P (envT S rs)) := List.map_congr_left fun y m => by
        obtain ⟨a, -, e⟩ := i.2.2 y m; rw [e]; rfl
      rw [Hid.Fix, e] at F; rw [e, ← i.2.1]
      have r := fun y m => (i.2.2 y m).choose_spec.2
      refine h σ n ⟨⟨by rw [i.2.1]; rfl, by rw [i.1]; rfl, by rw [i.2.1], nofun, by rw [i.2.1]; exact .nil⟩, fun y m => r y m ▸ trivial,
        ⟨fun _ _ _ m => (nomatch r _ m), nofun, fun _ _ _ _ m => by simp [i.2.1] at m, nofun, by rw [i.2.1]; nofun⟩,
        fun y m => .inl (r y m ▸ .head _), nofun, nofun, nofun⟩ F
  exact ⟨t, w, fun s n F => h ⟨s, [], ⟨[], [], []⟩, [], []⟩ n ⟨rfl, rfl, nofun⟩ F⟩
end PrunedLedger
