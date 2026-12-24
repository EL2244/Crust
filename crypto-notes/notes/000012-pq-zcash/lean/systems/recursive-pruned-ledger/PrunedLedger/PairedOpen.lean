import PrunedLedger.ShownNodeValues
import PrunedLedger.PairedStep
/-! Paired moves: Address, List and Open -/
namespace PrunedLedger
open Hide
section
variable {η ι : Type} {N : Nat} {ω : K Tag Nat → Nat} {tm : ι → T} {sh o : Sh} {I : Hid η ι → Prop}
theorem Sim.new' {y : Bool → η → T} (x : Bool → η → ι) {k : Bool → η → Nat → Play Tag} {J : Nat → Hid η ι → Prop}
    (g : ∀ σ n, I σ → σ.Fix ω tm n → y σ.s σ.h = tm (x σ.s σ.h) ∧ Sec n (tm (x σ.s σ.h)) ∧ ∀ v, J v (σ.add (x σ.s σ.h) v))
    (h : ∀ v, Sim N ω tm sh o (fun s h => k s h v) (J v)) : Sim N ω tm sh o (fun s h => .shw (y s h) (k s h)) I :=
  (Sim.new (fun σ n i F => (g σ n i F).2) h).mono fun σ n i F => ⟨i, fun _ _ u => by rw [(g σ n i F).1]; exact u⟩
end
variable {U : Nat} {P : Rows} {E : Env U T} {S : Setup} {rs : List Nat} {ω : K Tag Nat → Nat} {N : Nat}
  {R R' : Rec U} {sh o : Sh} {B : Box} {pl} {σ : Hid (Hon U T) (Id U)}
local notation "ET" => envT S rs
local notation "tt" => tm P (envT S rs)
theorem note_some (e : R'.plans = R.plans) {s N} (v : (R.note s N).isSome) : (R'.note s N).isSome := by
  cases N with
  | plain => rfl
  | change p fee => simpa [Rec.note, e] using v
  | out p i => simp only [Rec.note, e] at v ⊢; cases h : R.plans[p]? <;> simpa [h] using v
theorem Val.grow {D D' ans x v} (a : Val P E ω D ans x v) (s : D ⊆ D') (g : ∀ y ∈ D', y ∈ D ∨ y.1.tag ≠ .cm) :
    Val P E ω D' ans x v := by
  rcases a with a | ⟨b, no, e, i, y, u, a, b', c, rfl, h1, h2, h3, h4⟩
  · exact .inl (s a)
  · exact .inr ⟨b, fun u m => (g _ m).elim (no u) fun t => t rfl, e, i, y, u, a, b', c, rfl,
      h1.imp_right fun ⟨a', k, q, m⟩ => ⟨a', k, q, s m⟩, s h2, s h3, h4⟩
def Rec.addPk (R : Rec U) (f : Bool → Sy U) (a : Nat) : Rec U := { R with pks := R.pks ++ [(f, a)] }
theorem pk_keep {f a s y b} (h : R.pk s y = .w b) : (R.addPk f a).pk s y = .w b := by
  cases y with
  | word => exact h
  | addr c k =>
    simp only [Rec.pk, Rec.addPk, List.find?_append] at h ⊢
    cases e : R.pks.find? (·.1 s = .pk c k) <;> simp only [e] at h ⊢
    · cases h
    · exact h
theorem RecOk.addPk (k : RecOk P R sh o) (f a) : RecOk P (R.addPk f a) sh o :=
  ⟨fun x m s y hy => note_some (by rfl) (k.names x m s y hy), k.shape, fun op m =>
    let ⟨x, hx, a, v, g⟩ := k.opd op m; ⟨x, hx, a, v, fun s => let ⟨y, g1, g2⟩ := g s; ⟨y, g1, pk_keep g2⟩⟩,
    k.rel, fun l m s => note_some (by rfl) (k.lst l m s), k.sh, k.o⟩
theorem Link.same {s π h} (l : Link P E R s π h) (e : R'.plans = R.plans) : Link P E R' s π h :=
  ⟨e ▸ l.len, e ▸ l.lenπ, l.cor, e ▸ l.ent, l.nd⟩
theorem rc_ne {e : Entry U T} {i x} (t : Id.tag x ≠ .co) : rcId e i ≠ x := by rintro rfl; cases i <;> exact t rfl
theorem show_pk (hP : P.Ok) (k : RecOk P R sh o) (y : Bool → Payee U) (f : Bool → Sy U) (fit : (R.pk false (y false)).Fit (R.pk true (y true)))
    (f1 : ∀ s a k, f s = .pk a k → y s = .addr a k) (f2 : ∀ s a k, R.pk s (y s) = .pk a k → f s = .pk a k)
    (J : Bool → List (List Nat) → Prop) {o'} {K : Bool → Hon U T → Nat → Play Tag}
    (h : ∀ a, (∀ s, (R.addPk f a).pk s (y s) = .w a) →
      Sim N ω tt sh o' (fun s h => K s h a) fun σ => Inv P ET ω (R.addPk f a) B pl σ ∧ J σ.s σ.π) :
    Sim N ω tt sh o' (fun s h => .shw ((y s).get ET) (K s h)) fun σ => Inv P ET ω R B pl σ ∧ J σ.s σ.π := by
  have c : (∃ a, ∀ s, R.pk s (y s) = .w a) ∨ ∀ s, ∃ a k, R.pk s (y s) = .pk a k := by
    cases e0 : R.pk false (y false) <;> cases e1 : R.pk true (y true) <;> simp [e0, e1, Sy.Fit] at fit ⊢
    exact fit.symm
  rcases c with ⟨a, c⟩ | c
  · refine Sim.old (v := a) (fun σ n i F => (i.1.rd hP k F).C.kn (i.1.know.pk_w (c _))) ((h a fun s => pk_keep (c s)).weak
      fun σ n ⟨i, j⟩ F => ⟨⟨i.link.same rfl, i.wf, ⟨fun a k v m => let ⟨x, m, e⟩ := i.know.pkS a k v m; ⟨x, List.mem_append_left _ m, e⟩,
        fun x m a' k' e => ?_, i.know.rcS, i.know.rcC, i.know.msk, i.know.ots⟩, i.src, i.rel, i.box, i.plc⟩, j⟩)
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
    refine Sim.new' (fun s _ => .pk (a s) (κ s)) (fun σ n ⟨i, j⟩ F => ⟨by rw [ya]; rfl, ?_, fun v => ?_⟩) fun v => h v fun s => ?_
    · rcases i.know.pk (i.rd hP k F).C (y σ.s) with ⟨_, e, _⟩ | ⟨_, _, e, _, g⟩
      · rw [c] at e; cases e
      · rw [ya] at e; cases e; exact g
    · refine ⟨⟨i.link.same rfl, List.forall_mem_cons.2 ⟨trivial, i.wf⟩, ⟨fun a' k' u m => ?_, fun x m a' k' e => ?_,
        fun p e l u m d => i.know.rcS p e l u m ((List.mem_cons.1 d).resolve_left fun q =>
          rc_ne (by simp [Id.tag]) (congrArg Prod.fst q)),
        fun op m e g => (i.know.rcC op m e g).imp (.tail _) (.tail _), fun e m => (i.know.msk e m).imp fun _ => .tail _, i.know.ots' fun _ => .tail _⟩,
        List.forall_mem_cons.2 ⟨.inl (by simp [Id.tag]), i.src⟩, fun r m e g k ok => (i.rel r m e g k ok).grow (fun _ => .tail _)
          (List.forall_mem_cons.2 ⟨.inr (by simp [Id.tag]), fun _ => .inl⟩), i.box, i.plc⟩, j⟩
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

theorem step_address (hP : P.Ok) (x : Bool → Fin U × Nat) : Step P S rs ω N (.address x) := by
  intro R B pl cm sh o K k _ _ fair h
  refine (show_pk (B := B) (pl := pl) hP k (fun s => .addr (x s).1 (x s).2) (fun s => .pk (x s).1 (x s).2) fair
    (fun _ _ _ e => by cases e; rfl) (fun s a k e => ?_) (fun _ _ => True) (K := fun s h v => K s (.words [v]) h B)
    fun a _ => (h (.words [a]) B sh o pl (k.addPk _ a)).weak fun _ _ i _ => i.1).weak fun _ _ i _ => ⟨i.1, trivial⟩
  simp only [Rec.pk] at e; split at e <;> cases e; rfl

theorem ps_tag (e : Entry U T) (i) : (psId P e i).tag = .pad ∨ (psId P e i).tag = .cell := by cases i <;> simp [psId, Id.tag]
theorem step_list (hP : P.Ok) (x : Bool → Fin U × Nat × NoteName) (f) : Step P S rs ω N (.list x f) := by
  intro R B pl cm sh o K k nm _ fair h
  have vx : ∀ s, (R.note s (x s).2.2).isSome := fun s => nm s _ (.head _)
  have k' : RecOk P { R with lists := (x, f) :: R.lists } sh o :=
    ⟨k.names, k.shape, k.opd, k.rel, List.forall_mem_cons.2 ⟨vx, k.lst⟩, k.sh, k.o⟩
  refine Sim.old (v := f) (x := fun _ _ => .w f) (k := fun s h u => .shw (tt (nid P ET h (x s) f)) fun v => K s (.words [u, v]) h B)
    (fun σ n _ F => F.w f) (Sim.new (fun σ n ⟨i, _⟩ F => ⟨?_, fun v => ?_⟩) fun v => h (.words [f, v]) B sh o pl k')
  · have X := i.rd hP k F
    refine X.C.fresh trivial (X.C.closed (by simp [nid, Id.tag])) fun y m q => ?_
    have t : y.1.tag = .nf := by rcases q with q | ⟨_, _, _, _, _, _, _, -, q, -⟩; rw [← q]; rfl; rw [q]; rfl
    rcases i.src y m with g | ⟨l, hl, g⟩ | ⟨r, hr, e, me, κ, ok, g⟩ | ⟨op, _, e, _, g⟩
    · simp [t] at g
    · have := (X.nid (vx _) (k.lst l hl _)).1 (g ▸ q); exact (fair _).1 l hl this.2.symm this.1.symm
    · obtain ⟨z, hz, b, g'⟩ := X.l.rid_nf k me ok (g ▸ t)
      have := (X.nid (vx _) ((X.l.ins k me).2 z hz).2).1 (g' ▸ g ▸ q)
      exact (fair _).2 r hr (by simp) (by cases b <;> simp [this.2]) z hz this.1.symm
    · have := ps_tag (P := P) e (op.at σ.s); rw [← g, t] at this; simp at this
  · exact ⟨i.link.same rfl, List.forall_mem_cons.2 ⟨trivial, i.wf⟩,
      ⟨fun a' k' u m => i.know.pkS _ _ _ ((List.mem_cons.1 m).resolve_left (by simp [nid])),
        fun x m a' k' e => .tail _ (i.know.pkC x m _ _ e),
        fun p e l u m d => i.know.rcS p e l u m ((List.mem_cons.1 d).resolve_left fun q =>
          rc_ne (by simp [nid, Id.tag]) (congrArg Prod.fst q)),
        fun op m e g => (i.know.rcC op m e g).imp (.tail _) (.tail _), fun e m => (i.know.msk e m).imp fun _ => .tail _, i.know.ots' fun _ => .tail _⟩,
      List.forall_mem_cons.2 ⟨.inr (.inl ⟨_, .head _, rfl⟩), fun y m => (i.src y m).imp_right
        (.imp_left fun ⟨l, hl, g⟩ => ⟨l, .tail _ hl, g⟩)⟩,
      fun r m e g k ok => (i.rel r m e g k ok).grow (fun _ => .tail _)
        (List.forall_mem_cons.2 ⟨.inr (by simp [nid, Id.tag]), fun _ => .inl⟩), i.box, i.plc⟩

theorem ps_inj {e e' : Entry U T} {i i'} (c : psId P e i = psId P e' i') : e = e' ∧ i = i' := by
  cases i <;> cases i' <;> simp [psId] at c ⊢
  · exact c.1
  · exact c
theorem rid_ps {e e' : Entry U T} {i ep fee κ} (c : psId P e i = rid E e' ep fee κ) : e = e' := by
  cases κ with
  | A => cases i <;> cases c; rfl
  | cms => cases i <;> cases c
  | tg pl b => simp only [rid] at c; split at c <;> (try split at c) <;> cases i <;> cases c; rfl
/-- the state after pk, with ψ and rcm perhaps drawn -/
def Mid (I : Hid (Hon U T) (Id U) → Prop) (xs : Bool → Hon U T → List (Id U × Nat)) (σ : Hid (Hon U T) (Id U)) : Prop :=
  ∃ D, I { σ with D := D } ∧ D ⊆ σ.D ∧ xs σ.s σ.h ⊆ σ.D ∧ ∀ y ∈ σ.D, y ∈ D ∨ y ∈ xs σ.s σ.h
theorem opn_rest (hP : P.Ok) (k : RecOk P R sh o) {p : Nat} {i : Option (Bool → Nat)} {fee x} (hx : R.plans[p]? = some x)
    {y : Bool → Payee U} {v v0} (src : ∀ s, (x s).2.1.src (i.map (· s)) = some (y s, v))
    (fair : ∀ o ∈ R.opened, o.p = p → (o.i.map (· false) = i.map (· false) ↔ o.i.map (· true) = i.map (· true)))
    {o'} {K : Bool → Hon U T → Nat → Nat → Play Tag}
    (h : ∀ b c, Sim N ω tt sh o' (fun s h => K s h b c) (Inv P ET ω { R with opened := R.opened ++ [⟨p, i, b, c⟩] } B
      fun p' j => if p' = p ∧ some j = i.map (· false) then v0 else pl p' j)) :
    Sim N ω tt sh o' (fun s h => .shw ((nameOf p (i.map (· s)) fee).get P ET h).ψ fun b =>
      .shw ((nameOf p (i.map (· s)) fee).get P ET h).rcm (K s h b)) fun σ => Inv P ET ω R B pl σ ∧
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
      fun op g e' m' => ?_, fun e m => (I.know.msk e m).imp fun _ g => s1 g, I.know.ots' s1⟩, fun y g => ?_, fun r m e g κ ok => (I.rel r m e g κ ok).grow s1 fun y g => ?_, I.box, fun op g j hj e' m' => ?_⟩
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
  by_cases op : ∃ op ∈ R.opened, op.p = p ∧ op.at false = i.map (· false)
  · obtain ⟨op, mo, rfl, g⟩ := op
    have mem : ∀ σ, I σ → (rc σ.s σ.h, op.rcm) ∈ σ.D ∧ (ps σ.s σ.h, op.ψ) ∈ σ.D := fun σ i => by
      obtain ⟨e, m, e1, e2, -⟩ := ent i.1.link
      rw [e1, e2, ← both op mo rfl _ _ g]; exact i.1.know.rcC op mo e m
    refine Sim.old (v := op.ψ) (fun σ n i F => ?_) (Sim.old (v := op.rcm) (fun σ n i F => ?_) ((h _ _).weak fun σ n i F =>
      fin _ _ σ ⟨σ.D, i, fun _ g => g, by simpa using mem σ i, fun _ => .inl⟩))
    · obtain ⟨e, m, -, -, e1, -⟩ := ent i.1.link; rw [e1]; exact (i.1.rd hP k F).C.hit (mem σ i).2
    · obtain ⟨e, m, -, -, -, e1, -⟩ := ent i.1.link; rw [e1]; exact (i.1.rd hP k F).C.hit (mem σ i).1
  have no : ∀ s, ∀ z ∈ R.opened, z.p = p → z.at s ≠ i.map (· s) := fun s z m a g => op ⟨z, m, a, both z m a _ _ g⟩
  have two : ∀ b, Sim N ω tt sh o' (fun s h => .shw ((nameOf p (i.map (· s)) fee).get P ET h).rcm (K s h b))
      (Mid I fun s h => [(ps s h, b)]) := fun b => by
    refine Sim.new' rc (fun σ n ⟨D, i', s1, s2, s3⟩ F => ?_) fun c => (h b c).weak fun σ _ g _ => fin b c σ g
    obtain ⟨e, m, e1, e2, -, e3, -⟩ := ent i'.1.link
    dsimp only at m e1 e2 e3 s2 s3
    have pt := ps_tag (P := P) e (i.map (· σ.s))
    have w := rc_wf (G := (· ∈ σ.h.plans)) (i := i.map (· σ.s)) (List.mem_of_getElem? m)
    refine ⟨e3, ?_, fun c => ⟨D, i', fun _ g => .tail _ (s1 g), List.cons_subset_cons _ s2,
      List.forall_mem_cons.2 ⟨.inr (.head _), fun y g => (s3 y g).imp_right (.tail _)⟩⟩⟩
    have C := mkCtx (D := σ.D) (fun e m => (i'.1.know.msk e m).imp fun _ g => s1 g) (fun y g => (s3 y g).elim (i'.1.wf y) fun g => by
      rw [List.mem_singleton.1 g, e1]; cases i <;> exact List.mem_of_getElem? m) F
    rw [e2]
    refine C.fresh w.1 (C.closed (by simp [w.2])) fun ⟨z, u⟩ g q => ?_
    obtain rfl := q.eq (.inl (by simp [w.2]))
    rcases s3 _ g with g | g
    · obtain ⟨z, a, b, c⟩ := i'.1.know.rcS _ _ _ _ m g; exact no _ z a b c
    · rw [List.mem_singleton, e1] at g; exact rc_ne (by rcases pt with t | t <;> simp [t]) (congrArg Prod.fst g)
  by_cases rl : ∃ r ∈ R.rels, r.1 = p
  · obtain ⟨r, hr, rfl⟩ := rl
    let κ : Key := if i.isSome then .tg v0 true else .A (((x false).2.1.n + (P.of (x false).2.1.ext).C - 1) / (P.of (x false).2.1.ext).C - 1)
    have mem : ∀ σ, I σ → (ps σ.s σ.h, word r.2 κ) ∈ σ.D := fun σ i' => by
      obtain ⟨e, m, e1, -, -, -, e3, e4, e5, e6⟩ := ent i'.1.link
      have c0 := i'.1.link.c_pos hP k m
      rw [e1]
      cases i with
      | none =>
        have := (i'.1.rel r hr e m (.A (e.q.c (P.of e.q.ext) - 1)) (show _ < e.q.c (P.of e.q.ext) by omega)).mem (.inl (by simp [rid, Id.tag]))
        simp only [κ, ← e5, ← i'.1.link.ext k hx m]; exact this
      | some j =>
        obtain ⟨z, hz⟩ := e6 j rfl
        obtain ⟨pl', g⟩ := ord_out (E := ET) hz
        have q := ord_idx g
        rw [e4, e3, i'.2 j rfl] at q; subst q
        have := (i'.1.rel r hr e m (.tg v0 true) (ord_lt g)).mem (.inl (by simp [rid_out g, Id.tag]))
        rw [rid_out g] at this; exact this
    refine Sim.old (v := word r.2 κ) (fun σ n i F => ?_) ((two _).weak fun σ n i F =>
      ⟨σ.D, i, fun _ g => g, by simpa using mem σ i, fun _ => .inl⟩)
    obtain ⟨e, m, -, -, e1, -⟩ := ent i.1.link; rw [e1]; exact (i.1.rd hP k F).C.hit (mem σ i)
  · refine Sim.new' ps (fun σ n i' F => ?_) two
    obtain ⟨e, m, e1, -, e3, -⟩ := ent i'.1.link
    have pt := ps_tag (P := P) e (i.map (· σ.s))
    have C := (i'.1.rd hP k F).C
    refine ⟨e3, ?_, fun b => ⟨σ.D, i', fun _ => .tail _, by simp [Hid.add],
      List.forall_mem_cons.2 ⟨.inr (.head _), fun _ => .inl⟩⟩⟩
    rw [e1]
    refine C.fresh (by cases i <;> exact List.mem_of_getElem? m) (C.closed (by rcases pt with t | t <;> simp [t])) fun ⟨z, u⟩ g q => ?_
    obtain rfl := q.eq (.inl (by rcases pt with t | t <;> simp [t]))
    rcases i'.1.src _ g with g | ⟨l, _, g⟩ | ⟨r, hr, e', m', κ, _, g⟩ | ⟨z, a, e', m', g⟩
    · rcases pt with t | t <;> simp [t] at g
    · dsimp only at g; rw [g] at pt; simp [nid, Id.tag] at pt
    · obtain rfl := rid_ps g; exact rl ⟨r, hr, i'.1.link.idx m' m⟩
    · obtain ⟨rfl, g2⟩ := ps_inj g; exact no _ z a (i'.1.link.idx m' m) g2.symm

theorem step_opn (hP : P.Ok) (p i fee) : Step P S rs ω N (.opn (U := U) p i fee) := by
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
      Sim N ω tt sh o' (fun s h => moveT P S rs h B (.opn (nameOf p (i.map (· s)) fee)) fun r => K s r.1 r.2.1 r.2.2)
        fun σ => Inv P ET ω R B pl σ ∧
          ∀ j, i = some j → (perm (σ.π.getD p [])).idxOf ((x σ.s).2.1.ins.length + j σ.s) = w := fun o' w ho => by
    refine Sim.mono (show_pk (B := B) (pl := pl) hP k y (fun s => R.pk s (y s)) fit (fun s a κ e => ?_) (fun _ _ _ e => e)
      (fun s π => ∀ j, i = some j → (perm (π.getD p [])).idxOf ((x s).2.1.ins.length + j s) = w)
      (K := fun s h a => .shw (.w (if i.isSome then v0 else v0 - fee)) fun u =>
        .shw ((nameOf p (i.map (· s)) fee).get P ET h).ψ fun b => .shw ((nameOf p (i.map (· s)) fee).get P ET h).rcm fun c =>
          K s (.words [a, u, b, c]) h B) fun a pa =>
      Sim.old (x := fun _ _ => .w _) (fun σ n _ F => F.w _) (opn_rest hP (k.addPk _ a) hx src fair fun b c => ?_))
      fun σ n g F => ⟨g, fun b u t => ?_⟩
    · cases hy : y s with
      | word => rw [hy] at e; cases e
      | addr => rw [hy] at e; simp only [Rec.pk] at e; split at e <;> cases e; rfl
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
    · obtain ⟨e, m⟩ := g.1.link.ex hx
      have := (g.1.link.made hP k (fee := fee) hx m (src σ.s)).2.2
      have e1 : ((nameOf p (i.map (· σ.s)) fee).get P ET σ.h).pk = (y σ.s).get ET := by rw [this]
      have e2 : ((nameOf p (i.map (· σ.s)) fee).get P ET σ.h).v = if i.isSome then v0 else v0 - fee := by rw [this]; simp
      rw [← e1, ← e2] at t; exact t
  have il : ∀ s, (R.ins s p).length = (x s).2.1.ins.length := fun s => by simp [Rec.ins, hx]
  cases i with
  | none => exact (main o 0 fun _ => .inl).weak fun _ _ g _ => ⟨g.1, nofun⟩
  | some j =>
    refine Sim.place (q := p) (i := fun s => (x s).2.1.ins.length + j s) ⟨_, by rw [k.sh, List.getElem?_map, hx]; rfl, fun s => ⟨by simp, ?_⟩⟩
      (fun z m e => ?_) fun w => (main _ w fun z m => ?_).weak fun _ _ g _ => ⟨g.1.1, by rintro _ ⟨⟩; exact g.2⟩
    · have := (List.getElem?_eq_some_iff.1 (src s)).1
      have e := (k.shape x (List.mem_of_getElem? hx) s).2.1
      simp only [Ask.n] at e this ⊢; omega
    · obtain ⟨op, mo, g1, l, g2, g3⟩ := k.o z m
      have := fair op mo (g1.trans e)
      rw [g1, e] at g3
      simpa [g2, g3, il] using this
    · rcases List.mem_cons.1 m with rfl | m
      · exact .inr ⟨rfl, j, rfl, fun s => by rw [il]⟩
      · exact .inl m
end PrunedLedger
