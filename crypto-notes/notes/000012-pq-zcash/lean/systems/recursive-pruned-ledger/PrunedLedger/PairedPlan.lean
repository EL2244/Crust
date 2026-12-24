import PrunedLedger.PairedOpen
import PrunedLedger.PairedGame
import PrunedLedger.BaseSimulation
/-! The paired move Plan -/
namespace PrunedLedger
open Hide Classical
variable {U : Nat} {P : Rows} {E : Env U T} {S : Setup} {rs : List Nat} {ω : K Tag Nat → Nat} {N : Nat}
  {R : Rec U} {sh o : Sh} {B : Box} {pl} {σ : Hid (Hon U T) (Id U)} {n : T → T} {s π} {h : Hon U T} {D ans}
local notation "ET" => envT (U := U) S rs
local notation "tt" => tm P (envT S rs)
theorem Det.nodup' : ∀ l : List T, Det n (nodupT l) (decide (l.map n).Nodup)
  | [] => .pure (by simp)
  | x :: l => Det.bind (Det.bind (Det.each _ l fun a _ => .eqT x a) (.pure rfl)) ((Det.nodup' l).bind (.pure (by
      rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_map, List.any_eq_false, Function.comp_apply, id,
        decide_eq_true_eq, List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
      exact and_congr_left' (forall₂_congr fun _ _ => not_congr eq_comm))))
theorem nodup_congr {α β γ} {f : α → β} {g : α → γ} : ∀ l : List α, (∀ a ∈ l, ∀ b ∈ l, f a = f b ↔ g a = g b) →
    ((l.map f).Nodup ↔ (l.map g).Nodup)
  | [], _ => by simp
  | a :: l, h => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, nodup_congr l fun a m b m' => h a (.tail _ m) b (.tail _ m')]
    exact and_congr_left' (not_congr (exists_congr fun b => and_congr_right fun m => h b (.tail _ m) a (.head _)))
theorem Rd.value (X : Rd P S rs ω R sh o s π h D ans n) {a} (v : (R.note s a).isSome) : R.value s a = (a.get P ET h).v := by
  rcases X.view v with ⟨x, e, -, b⟩ | ⟨p, e, i, y, u, m, e', -, b, -, c⟩
  · simp only [Rec.value, e]; exact (congrArg Note.v b).symm
  · simp only [Rec.value, e', b]; rfl
theorem Rd.pkt (X : Rd P S rs ω R sh o s π h D ans n) {a} (v : (R.note s a).isSome) (y' : Payee U) :
    (R.note s a).map (·.pk) = some (R.pk s y') ↔ n (a.get P ET h).pk = n (y'.get ET) := by
  rcases X.view v with ⟨x, e, -, b⟩ | ⟨p, e, i, y, u, m, e', -, b, -, c⟩
  · have := X.W.pk_iff X.C (.word x.pk) y'
    rw [e, show n (a.get P ET h).pk = .w x.pk from congrArg Note.pk b, ← X.C.w]
    exact Option.some_inj.trans this
  · rw [e', b]; simpa using X.W.pk_iff X.C y y'
theorem Rd.cmt (X : Rd P S rs ω R sh o s π h D ans n) {cm : Note Nat → Nat} {a a'} (v : (R.note s a).isSome) (v' : (R.note s a').isSome)
    (c : ∀ x, R.plain s a = some x → cm x ∈ ans ∧ n (cmW x) = .w (cm x))
    (c' : ∀ x, R.plain s a' = some x → cm x ∈ ans ∧ n (cmW x) = .w (cm x)) :
    R.cmOf s cm a = R.cmOf s cm a' ↔ n (((a.get P ET h).tri .h).cm .h) = n (((a'.get P ET h).tri .h).cm .h) := by
  have pl : ∀ {M : Note T} {x : Note Nat}, M.map n = ⟨.w x.pk, x.v, .w x.ψ, .w x.rcm⟩ → n ((M.tri .h).cm .h) = n (cmW x) := fun {M x} b => by
    simp only [Note.map, Note.mk.injEq] at b
    refine X.C.F.congr ⟨rfl, ?_⟩
    have := X.C.cm_args (u := M.v) b.2.2.2 b.1 b.2.2.1
    exact this.trans (by rw [b.2.1]; exact (X.C.cm_args (X.C.w _) (X.C.w _) (X.C.w _)).symm)
  have sc : ∀ (e : Entry U T) i y u, ((Note.tri .h ⟨y, u, tt (psId P e i), tt (rcId e i)⟩).cm .h : T) = tt (.cm e i y u) := fun e i y u => by
    rw [← tm_rc, ← tm_ps]; rfl
  have ne : ∀ {e : Entry U T} {i y u w}, e ∈ h.plans → Src e i y u → Sec n (tt (rcId e i)) → w ∈ ans → n (tt (.cm e i y u)) ≠ .w w :=
    fun m sr g a q => by
      obtain ⟨z, d, t⟩ := X.C.entry (x := .cm _ _ _ _) ⟨m, sr⟩ (X.C.cm_closed g) q
      obtain rfl := t.eq (.inl (by simp [Id.tag]))
      exact X.C.not_ans d (X.C.cm_closed g) (.tail _ a)
  rcases X.view v with ⟨x, -, e, b⟩ | ⟨p, e, i, y, u, m, a1, a2, b, sr, g⟩ <;>
  rcases X.view v' with ⟨x', -, e', b'⟩ | ⟨p', e', i', y', u', m', a1', a2', b', sr', g'⟩
  · simp [Rec.cmOf, e, e', pl b, pl b', (c x e).2, (c' x' e').2]
  · simp only [Rec.cmOf, e, a2', pl b, (c x e).2, b', sc, reduceCtorEq, false_iff]
    exact (ne (List.mem_of_getElem? m') sr' g' (c x e).1).symm
  · simp only [Rec.cmOf, e', a2, pl b', (c' x' e').2, b, sc, reduceCtorEq, false_iff]
    exact ne (List.mem_of_getElem? m) sr g (c' x' e').1
  · simp only [Rec.cmOf, a1, a1', a2, a2', b, b', sc, Sum.inr.injEq, Option.some.injEq, Note.mk.injEq, Sy.ψ.injEq, Sy.rcm.injEq]
    constructor
    · rintro ⟨-, rfl, ⟨rfl, rfl⟩, -⟩
      cases m.symm.trans m'
      have : y.get ET = y'.get ET := by
        cases i; exact sr.trans sr'.symm; exact congrArg Prod.fst (Option.some.inj (sr.symm.trans sr'))
      rw [this]
    · intro q
      have := (X.C.same (x := .cm e i _ u) (y := .cm e' i' _ u') ⟨List.mem_of_getElem? m, sr⟩ ⟨List.mem_of_getElem? m', sr'⟩
        (X.C.F.same_closed (X.C.cm_closed g) (tm_nw _) (X.C.cm_closed g') (tm_nw _) q)).eq (.inl (by simp [Id.tag]))
      simp only [Id.cm.injEq] at this
      obtain ⟨rfl, rfl, t, rfl⟩ := this
      obtain rfl := X.l.idx m m'
      exact ⟨(X.W.pk_iff X.C y y').2 (by rw [t]), rfl, ⟨rfl, rfl⟩, rfl, rfl⟩
theorem Rd.ok (X : Rd P S rs ω R sh o s π h D ans n) {cm} (x : Bool → Fin U × Ask U × ZName)
    (v : ∀ y ∈ (x s).2.1.ins, (R.note s y.2).isSome ∧ ∀ x, R.plain s y.2 = some x → cm x ∈ ans ∧ n (cmW x) = .w (cm x)) :
    Det n (okT P ((ET).K (x s).1) ((x s).2.1.get P ET h)) (R.verdict P s cm (.plan x)) :=
  (Det.nodup' _).bind ((Det.each _ _ fun _ _ => .eqT _ _).bind (.pure (by
    simp only [Rec.verdict]
    rw [decide_eq_decide]
    simp only [List.all_map, List.all_eq_true, Function.comp_apply, id, decide_eq_true_eq, get_n]
    simp only [Ask.get, List.forall_mem_map, List.map_map, Function.comp_def, ne_eq, List.map_eq_nil_iff, List.length_eq_zero_iff]
    rw [nodup_congr _ fun a m b m' => X.cmt (v a m).1 (v b m').1 (v a m).2 (v b m').2,
      List.map_congr_left fun a m => X.value (v a m).1, forall₂_congr fun a m => X.pkt (v a m).1 (.addr (x s).1 a.1),
      forall₂_congr (p := fun a (_ : a ∈ (x s).2.1.ins) => R.value s a.2 ≤ P.M) (q := fun a _ => (a.2.get P ET h).v ≤ P.M) fun a m => by rw [X.value (v a m).1]]
    simp only [Nat.cast_list_sum, List.map_map, Function.comp_def]
    rfl)))

theorem flat_inj {α β} {f : α → List β} (k) (hk : ∀ a, (f a).length = k) : ∀ {l l' : List α} {r r'}, l.length = l'.length →
    l.flatMap f ++ r = l'.flatMap f ++ r' → l.map f = l'.map f ∧ r = r'
  | [], [], _, _, _, e => ⟨rfl, e⟩
  | a :: l, b :: l', _, _, c, e => by
    simp only [List.flatMap_cons, List.append_assoc] at e
    obtain ⟨e1, e2⟩ := List.append_inj e (by rw [hk, hk])
    obtain ⟨e3, e4⟩ := flat_inj k hk (by simpa using c) e2
    exact ⟨by simp [e1, e3], e4⟩
theorem map_rel {α β γ} {f : α → β} {g : α → γ} : ∀ {l l' : List α}, (∀ a ∈ l, ∀ b ∈ l', f a = f b → g a = g b) →
    l.map f = l'.map f → l.map g = l'.map g
  | [], [], _, _ => rfl
  | [], _ :: _, _, e => by simp at e
  | _ :: _, [], _, e => by simp at e
  | a :: l, b :: l', h, e => by
    simp only [List.map_cons, List.cons.injEq] at e ⊢
    exact ⟨h a (.head _) b (.head _) e.1, map_rel (fun a m b m' => h a (.tail _ m) b (.tail _ m')) e.2⟩
theorem Rd.noteEq (X : Rd P S rs ω R sh o s π h D ans n) {a a'} (v : (R.note s a).isSome) (v' : (R.note s a').isSome)
    (e : (a.get P ET h).map n = (a'.get P ET h).map n) : R.note s a = R.note s a' := by
  simp only [Note.map, Note.mk.injEq] at e
  have k := (X.key v v').2 ⟨e.2.2.2, e.2.2.1⟩
  have u : R.value s a = R.value s a' := by rw [X.value v, X.value v', e.2.1]
  obtain ⟨y, hy⟩ : ∃ y, (R.note s a').map (·.pk) = some (R.pk s y) := by
    rcases X.view v' with ⟨x, e, -, b⟩ | ⟨p, e, i, y, u, m, e', -⟩
    exacts [⟨.word x.pk, by rw [e]; rfl⟩, ⟨y, by rw [e']; rfl⟩]
  have p := ((X.pkt v y).2 (e.1.trans ((X.pkt v' y).1 hy))).trans hy.symm
  obtain ⟨⟨_, _, _, _⟩, g⟩ := Option.isSome_iff_exists.1 v; obtain ⟨⟨_, _, _, _⟩, g'⟩ := Option.isSome_iff_exists.1 v'
  simp only [Rec.value, g, g'] at k u p ⊢; simp at k u p ⊢; exact ⟨p, u, k.2, k.1⟩
theorem Rd.req (X : Rd P S rs ω R sh o s π h D ans n) {q q' : Ask U} (v : ∀ y ∈ q.ins, (R.note s y.2).isSome)
    (v' : ∀ y ∈ q'.ins, (R.note s y.2).isSome) (e : (q.get P ET h).args.map n = (q'.get P ET h).args.map n) :
    R.req s q = R.req s q' := by
  simp only [Req.args, Ask.get, nats, List.map_append, List.map_cons, List.map_nil, List.map_flatMap, List.flatMap_map,
    List.length_map, List.append_assoc, List.cons_append, List.nil_append, cast_w, X.C.w, List.cons.injEq, Tm.w.injEq,
    List.map_map, Function.comp_def] at e
  obtain ⟨l1, e⟩ := e
  obtain ⟨e1, e⟩ := flat_inj 5 (fun _ => rfl) l1 e
  simp only [List.cons.injEq, Tm.w.injEq] at e
  obtain ⟨e2, e⟩ := flat_inj 2 (fun _ => rfl) e.1 e.2
  simp only [List.cons.injEq, Tm.w.injEq] at e
  obtain ⟨a, b, c, d1, d2, f, g, l3, e⟩ := e
  obtain ⟨e3, e4⟩ := List.append_inj e (by simpa using l3)
  have wi : ∀ {l l' : List Nat}, l.map (fun x => (Tm.w x : T)) = l'.map (fun x => Tm.w x) → l = l' :=
    fun e => List.map_injective_iff.2 (fun _ _ => Tm.w.inj) e
  simp only [Rec.req, Prod.mk.injEq]
  refine ⟨map_rel (fun y m y' m' t => ?_) e1, map_rel (fun y m y' m' t => ?_) e2, (X.W.pk_iff X.C _ _).2 a, by rw [b, c, f, g],
    by omega, wi e3, wi (List.cons.inj e4).2⟩
  · simp only [List.cons.injEq, Tm.w.injEq] at t
    rw [t.1, X.noteEq (v y m) (v' y' m') (by simp only [Note.map, t])]
  · simp only [List.cons.injEq, Tm.w.injEq] at t
    rw [t.2.1, (X.W.pk_iff X.C _ _).2 t.1]

theorem get_add (l : h.plans.length = R.plans.length) {a} (v : (R.note s a).isSome) (b q z d) :
    a.get P E (h.add E b q z d) = a.get P E h := by
  rcases note_cases v with ⟨x, rfl⟩ | ⟨p, i, fee, x, y, rfl, hx, -⟩
  · rfl
  · have : (h.add E b q z d).plans[p]? = h.plans[p]? := List.getElem?_append_left (l ▸ (List.getElem?_eq_some_iff.1 hx).1)
    cases i <;> simp only [nameOf, NoteName.get, this]
theorem ask_add (l : h.plans.length = R.plans.length) {a : Ask U} (v : ∀ y ∈ a.ins, (R.note s y.2).isSome) (b q z d) :
    a.get P E (h.add E b q z d) = a.get P E h := by
  simp only [Ask.get]; rw [List.map_congr_left fun y m => by rw [get_add l (v y m)]]
theorem note_add {x a} (v : (R.note s a).isSome) : (Rec.note { R with plans := R.plans ++ [x] } s a).isSome := by
  rcases note_cases v with ⟨x, rfl⟩ | ⟨p, i, fee, x', y, rfl, hx, c⟩
  · rfl
  · have : (R.plans ++ [x])[p]? = some x' := (List.getElem?_append_left (List.getElem?_eq_some_iff.1 hx).1).trans hx
    cases i with
    | none => simp [nameOf, Rec.note, this]
    | some i => simp only [nameOf, Rec.note, this, Option.bind_some, show (x' s).2.1.outs[i]? = some y from c]; rfl
theorem Id.Wf.mono {G G' : Entry U T → Prop} (g : ∀ e, G e → G' e) {x : Id U} (w : x.Wf G) : x.Wf G' := by
  cases x <;> first | exact w | exact g _ w | exact ⟨g _ w.1, w.2⟩
theorem app_get {α} {l : List α} {p : Nat} {x y} (m : l[p]? = some x) : (l ++ [y])[p]? = some x :=
  (List.getElem?_append_left (List.getElem?_eq_some_iff.1 m).1).trans m
theorem app_cases {α} {l : List α} {p : Nat} {x y} (m : (l ++ [y])[p]? = some x) : l[p]? = some x ∨ p = l.length ∧ x = y := by
  rw [List.getElem?_append] at m; split at m
  · exact .inl m
  · obtain ⟨a, b⟩ := List.getElem?_eq_some_iff.1 m; simp at a b; exact .inr ⟨by omega, b.symm⟩
theorem mem_ext {ι} {x : Nat → ι} {c y} (m : y ∈ ext x c) : ∃ i < c.length, y.1 = x i := by
  simp only [ext, List.mem_reverse, List.mem_map] at m
  obtain ⟨z, m, rfl⟩ := m; exact ⟨z.2, by simpa using List.snd_lt_of_mem_zipIdx m, rfl⟩

/-- RecOk is kept when ots is replaced, since its fields do not depend on ots -/
theorem RecOk.ots (k : RecOk P R sh o) (l) : RecOk P { R with ots := l } sh o := ⟨k.1, k.2, k.3, k.4, k.5, k.6, k.7⟩
theorem show_ots (hP : P.Ok) (d : Entry U T) : ∀ (l : List Nat) {R : Rec U} (k : RecOk P R sh o) {K : Bool → Hon U T → List Nat → Play Tag},
    l.Nodup → (∀ os, Sim N ω tt sh o (fun s h => K s h os) (Inv P ET ω { R with ots := os.reverse ++ R.ots } B pl)) →
    Sim N ω tt sh o (fun s h => each shw (l.map fun i => tt (.ot (h.plans.getLastD d) i)) (K s h)) fun σ => Inv P ET ω R B pl σ ∧
      σ.h.plans.getLastD d ∈ σ.h.plans ∧ ∀ i ∈ l, ∀ v, (.ot (σ.h.plans.getLastD d) i, v) ∉ σ.D
  | [], _, _, _, _, h => (h []).weak fun _ _ i _ => i.1
  | j :: l, R, k, K, nd, h => by
    refine Sim.new (fun σ n ⟨i, m, no⟩ F => ⟨?_, fun v => ⟨?_, m, fun a b u c => ?_⟩⟩) fun v =>
      show_ots hP d l (k.ots (v :: R.ots)) (K := fun s h os => K s h (v :: os)) (List.nodup_cons.1 nd).2 fun os => by
        simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using h (v :: os)
    · have C := (i.rd hP k F).C
      exact C.fresh m (C.closed Tag.noConfusion) fun y c q => no j (.head _) y.2 (q.eq (.inl Tag.noConfusion) ▸ c)
    · exact ⟨i.link.same rfl, List.forall_mem_cons.2 ⟨m, i.wf⟩, ⟨fun a κ u c => i.know.pkS a κ u (by simpa [Hid.add] using c),
        fun y c a κ e => .tail _ (i.know.pkC y c a κ e), fun p e a u c g => i.know.rcS p e a u c
          ((List.mem_cons.1 g).resolve_left fun q => rc_ne Tag.noConfusion (Prod.mk.inj q).1),
        fun op c e g => (i.know.rcC op c e g).imp (.tail _) (.tail _), fun e c => (i.know.msk e c).imp fun _ => .tail _,
        List.forall_mem_cons.2 ⟨⟨_, _, .head _⟩, i.know.ots' fun _ => .tail _⟩⟩,
        List.forall_mem_cons.2 ⟨.inl (by simp [Id.tag]), i.src⟩, fun r c e g κ ok => (i.rel r c e g κ ok).grow (fun _ => .tail _)
          (List.forall_mem_cons.2 ⟨.inr Tag.noConfusion, fun _ => .inl⟩), i.box, i.plc⟩
    · rcases List.mem_cons.1 c with c | c
      · cases c; exact (List.nodup_cons.1 nd).1 b
      · exact no a (.tail _ b) u c
theorem step_plan (hP : P.Ok) (x : Bool → Fin U × Ask U × ZName) : Step P S rs ω N (.plan x) := by
  intro R B pl cm sh o K k nm vd fair h
  have vx : ∀ s, ∀ y ∈ (x s).2.1.ins, (R.note s y.2).isSome := fun s y m => nm s _ (List.mem_map_of_mem m)
  have vs : ∀ s, R.verdict P s cm (.plan x) = R.verdict P false cm (.plan x) := by rintro (_ | _); rfl; exact vd.symm
  have det : ∀ σ n, Pre P S rs ω R B pl cm (.plan x) σ → σ.Fix ω tt n →
      Det n (okT P ((ET).K (x σ.s).1) ((x σ.s).2.1.get P ET σ.h)) (R.verdict P false cm (.plan x)) := fun σ n i F =>
    vs σ.s ▸ (i.1.rd hP k F).ok x fun y m => ⟨vx _ y m, fun z e => (i.2 _ _ (List.mem_map_of_mem m) z e).imp_right (· n F)⟩
  cases hv : R.verdict P false cm (.plan x) with
  | false =>
    refine (h .refuse B sh o pl k).mono fun σ n i F => ⟨i.1, fun b u t => det σ n i F _ _ _ _ _ _ _ ?_⟩
    simp only [hv, Bool.false_eq_true, and_false, ite_false]; exact t
  | true =>
    have nn : ∀ s, (x s).2.1.n = (x false).2.1.n ∧ (x s).2.1.vb = (x false).2.1.vb ∧ (x s).2.1.id = (x false).2.1.id ∧
        (x s).2.1.ext = (x false).2.1.ext ∧ (x s).2.1.text.tail = (x false).2.1.text.tail := by
      rintro (_ | _); exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨a, b, c, d, e⟩ := fair.1; exact ⟨a.symm, b.symm, c.symm, d.symm, e.symm⟩
    have k' : RecOk P { R with plans := R.plans ++ [x] } (sh ++ [((x false).2.1.n, fun s => (x s).2.1.ins.length)]) o := by
      refine ⟨fun z m s y hy => note_add ?_, fun z m s => ?_,
        fun op m => let ⟨x, hx, g⟩ := k.opd op m; ⟨x, app_get hx, g⟩, fun r m => let ⟨x, hx, g⟩ := k.rel r m; ⟨x, app_get hx, g⟩,
        fun l m s => note_add (k.lst l m s), by simp [k.sh], fun z m => ?_⟩
      · rcases List.mem_append.1 m with m | m
        · exact k.names z m s y hy
        · cases List.mem_singleton.1 m; exact vx s y hy
      · rcases List.mem_append.1 m with m | m
        · exact k.shape z m s
        · cases List.mem_singleton.1 m
          have := (vs s).trans hv
          simp only [Rec.verdict, decide_eq_true_eq] at this
          exact ⟨⟨this.1, this.2.1, this.2.2.1, this.2.2.2.2.2.1⟩, nn s⟩
      · obtain ⟨op, mo, a, i, b, c⟩ := k.o z m
        obtain ⟨y, hy, -⟩ := k.opd op mo
        exact ⟨op, mo, a, i, b, fun s => by rw [c]; simp only [Rec.ins, hy, app_get hy]⟩
    let en := fun s (h : Hon U T) (d : T → Nat) => (⟨(x s).1, (x s).2.1.get P ET h, (x s).2.2.get ET, d⟩ : Entry U T)
    have nw : ∀ σ n, Inv P ET ω R B pl σ → σ.Fix ω tt n → ∀ e ∈ σ.h.plans, ∀ d,
        ¬ Same n (e.co ET 7 0) ((en σ.s σ.h d).co ET 7 0) := fun σ n I F e m d s => by
      have X := I.rd hP k F
      obtain ⟨p, m⟩ := List.mem_iff_getElem?.1 m; obtain ⟨y, hy⟩ := I.link.ex' m
      obtain ⟨a1, q1, z1, _⟩ := I.link.ent p y e hy m
      have s := s.2
      simp only [coinArgs, List.map_cons, List.map_append, List.cons_append, List.cons.injEq, en] at s
      obtain ⟨a, b, c⟩ := s
      have a : e.a = (x σ.s).1 := by
        have := X.C.F.same_sec (X.C.hk e.a) a; simp [Same, envT, Setup.env, cast_w] at this; exact X.C.vr_inj this
      have b : (y σ.s).2.2 = (x σ.s).2.2 := by
        rw [z1] at b; refine z_inj (U := U) (S := S) (rs := rs) ?_
        rcases z_form (U := U) (S := S) (rs := rs) (y σ.s).2.2 with ⟨i, h⟩ | ⟨i, h⟩ <;>
        rcases z_form (U := U) (S := S) (rs := rs) (x σ.s).2.2 with ⟨j, h'⟩ | ⟨j, h'⟩ <;>
          rw [h, h'] at b ⊢ <;> simpa [X.C.atom, X.C.w] using b
      exact fair.2 y (List.mem_of_getElem? hy) σ.s (by
        rw [← a1, a, b, X.req (k.names y (List.mem_of_getElem? hy) _) (vx _) (q1 ▸ (List.append_inj' c rfl).1)])
    have sec : ∀ σ, Inv P ET ω R B pl σ → (∀ d, en σ.s σ.h d ∉ σ.h.plans) → ∀ D n r i, (r = 0 ∨ r = 7 ∧ i = 0) → Hid.Fix ω tt { σ with D := D } n →
        (∀ e e', (e ∈ σ.h.plans ∨ e = en σ.s σ.h fun _ => 0) → (e' ∈ σ.h.plans ∨ e' = en σ.s σ.h fun _ => 0) →
          Same n (e.co ET 7 0) (e'.co ET 7 0) → e = e') →
        (∀ y ∈ D, y ∈ σ.D ∨ ∃ r' i', y.1 = .co (en σ.s σ.h fun _ => 0) r' i' ∧ (r' = 0 ∨ r' = 7 ∧ i' = 0) ∧ (r', i') ≠ (r, i)) →
        Sec n (tt (.co (en σ.s σ.h fun _ => 0) r i)) := fun σ I no D n r i hr F inj g => by
      have C : Ctx P S rs ω (fun e => e ∈ σ.h.plans ∨ e = en σ.s σ.h fun _ => 0) D σ.ans n := by
        refine ⟨F, fun y m => ?_, inj⟩
        · rcases g y m with m | ⟨r', i', e, t, -⟩
          · exact (I.wf y m).mono fun _ => .inl
          · rw [e]; exact ⟨.inr rfl, by omega⟩
      refine C.fresh ⟨.inr rfl, by omega⟩ (C.closed (by simp [Id.tag])) fun ⟨z, u⟩ m q => ?_
      obtain rfl := q.eq (.inl (by simp [Id.tag]))
      rcases g _ m with m | ⟨r', i', e, -, t⟩
      · exact no _ (I.wf _ m).1
      · cases e; exact t rfl
    let d := en false ⟨[], [], []⟩ fun _ => 0
    let l0 := List.range (if (ET).eo (x false).2.1.ext then 2 * (((x false).2.1.n + (P.of (x false).2.1.ext).C - 1) / (P.of (x false).2.1.ext).C) else 0)
    obtain ⟨t, tw, ht⟩ := show_ots (B := B) (pl := pl) hP d l0 k' List.nodup_range fun os => (asks hP (k'.ots _) (ccCalls os) [] fun cs =>
      (h (.words os) { B with m := B.m ++ [cs] } _ o pl (k'.ots _)).weak fun σ n i _ =>
        ⟨i.1.1, i.1.2, i.1.3, i.1.4, i.1.5, i.1.6, i.1.7⟩).weak fun σ n i _ => ⟨i, List.nil_subset _⟩
    have last : Sim N ω tt (sh ++ [((x false).2.1.n, fun s => (x s).2.1.ins.length)]) o (fun s h => each shw
        (l0.map fun i => tt (.ot (h.plans.getLastD d) i)) fun os => each (fun c : Call => (Play.ask c.1 c.2 : M Nat)) (ccCalls os)
          fun cs => K s (.words os) h { B with m := B.m ++ [cs] })
        fun σ : Hid (Hon U T) (Id U) => ∃ D, Hid.L tt { σ with D := D } = σ.L tt ∧ Inv P ET ω { R with plans := R.plans ++ [x] } B pl { σ with D := D } ∧
          σ.h.plans.getLastD d ∈ σ.h.plans ∧ ∀ i ∈ l0, ∀ v, (.ot (σ.h.plans.getLastD d) i, v) ∉ D :=
      ⟨t, tw, fun b σ n g F => by
        obtain ⟨D, e, i⟩ := g
        exact e ▸ ht b { σ with D := D } n i (by unfold Hid.Fix; rw [e]; exact F)⟩
    refine Sim.mono (I' := Inv P ET ω R B pl) (Sim.dec (Sim.new (x := fun s h => .co (en s h fun _ => 0) 7 0)
      (J := fun v σ' => ∃ σ, Inv P ET ω R B pl σ ∧ (∀ d, en σ.s σ.h d ∉ σ.h.plans) ∧ σ' = σ.add (.co (en σ.s σ.h fun _ => 0) 7 0) v)
      (fun σ n i F => ?_) fun mask =>
      Sim.plan (x := fun s h i => .co (en s h fun _ => 0) 0 i)
        (upd := fun s h c => h.add ET (x s).1 ((x s).2.1.get P ET h) (x s).2.2 (decT mask c)) ?_ ?_ last))
      fun σ n i F => ⟨i.1, fun b u t => det σ n i F _ _ _ _ _ _ _ ?_⟩
    · have no : ∀ d, en σ.s σ.h d ∉ σ.h.plans := fun d m => nw σ n i F _ m d (Same.rfl' id)
      refine ⟨sec σ i no σ.D n 7 0 (by simp) F ?_ fun _ => .inl, fun v => ⟨σ, i, no, rfl⟩⟩
      rintro e e' (m | rfl) (m' | rfl) s
      exacts [(i.rd hP k F).C.inj e e' m m' s, absurd s (nw σ n i F e m _), absurd s.symm' (nw σ n i F e' m' _), rfl]
    · rintro _ c n ⟨σ, I, no, rfl⟩ lt F
      refine sec σ I no _ n 0 _ (.inl rfl) F (mask_inj F ?_) fun y m => ?_
      · rintro e (m | rfl)
        · exact (I.know.msk e m).imp fun _ g => List.mem_append_right _ (.tail _ g)
        · exact ⟨mask, List.mem_append_right _ (.head _)⟩
      rcases List.mem_append.1 m with m | m
      · obtain ⟨i, lt, e⟩ := mem_ext m; exact .inr ⟨0, i, e, .inl rfl, by simp; omega⟩
      · rcases List.mem_cons.1 m with rfl | m
        · exact .inr ⟨7, 0, rfl, by simp, by simp⟩
        · exact .inl m
    · rintro _ c ⟨σ, I, no, rfl⟩ lc
      have l := I.link
      let e1 := en σ.s σ.h (decT mask c)
      refine ⟨ext (fun i => .co e1 0 i) c ++ (.co e1 7 0, mask) :: σ.D, by
        simp only [Hid.L, ext, Hid.add, List.map_append, List.map_reverse, List.map_map, List.map_cons]; rfl, ?_⟩
      have s1 : σ.D ⊆ ext (fun i => .co e1 0 i) c ++ (.co e1 7 0, mask) :: σ.D := fun _ m => List.mem_append_right _ (.tail _ m)
      have s3 : ∀ y ∈ ext (fun i => Id.co e1 0 i) c ++ (.co e1 7 0, mask) :: σ.D, y ∈ σ.D ∨ (∃ i, y.1 = .co e1 0 i) ∨ y.1 = .co e1 7 0 := fun y m => by
        rcases List.mem_append.1 m with m | m
        · obtain ⟨i, _, e⟩ := mem_ext m; exact .inr (.inl ⟨i, e⟩)
        · rcases List.mem_cons.1 m with rfl | m; exact .inr (.inr rfl); exact .inl m
      have tg : ∀ y ∈ ext (fun i => Id.co e1 0 i) c ++ (.co e1 7 0, mask) :: σ.D, y ∈ σ.D ∨ y.1.tag = .co := fun y m =>
        (s3 y m).imp_right (by rintro (⟨i, e⟩ | e) <;> rw [e] <;> rfl)
      have bk : ∀ {p : Nat} {e y}, R.plans[p]? = some y → (σ.h.plans ++ [e1])[p]? = some e → σ.h.plans[p]? = some e := fun hy m => by
        obtain ⟨e', m'⟩ := l.ex hy; rw [m', ← m, app_get m']
      have s2 : (Id.co e1 7 0, mask) ∈ ext (fun i => .co e1 0 i) c ++ (.co e1 7 0, mask) :: σ.D := List.mem_append_right _ (.head _)
      generalize ext (fun i => Id.co e1 0 i) c ++ (.co e1 7 0, mask) :: σ.D = D at *
      refine ⟨?_, by simp [Hon.add], fun i _ v c => no (decT mask _) (by simpa [Hon.add, Id.Wf, Hid.add] using I.wf _ ((tg _ c).resolve_right nofun))⟩
      refine ⟨⟨by simp [Hid.add, Hon.add, l.len], by simp [Hid.add, l.lenπ], l.cor, fun p y e hy m => ?_,
        List.nodup_append.2 ⟨l.nd, by simp, fun a m b m' q => no _ (List.mem_singleton.1 m' ▸ q ▸ m)⟩⟩, fun y m => ?_,
        ⟨fun a κ u m => I.know.pkS a κ u ((tg _ m).resolve_right nofun), fun y m a κ e => s1 (I.know.pkC y m a κ e),
          fun p e i u m d => ?_, fun op m e g => (I.know.rcC op m e (bk (k.opd op m).choose_spec.1 g)).imp (s1 ·) (s1 ·),
          fun e m => (List.mem_append.1 m).elim (fun m => (I.know.msk e m).imp fun _ g => s1 g) fun m => List.mem_singleton.1 m ▸ ⟨_, s2⟩, I.know.ots' s1⟩,
        fun y m => ?_, fun r m e g κ ok => (I.rel r m e (bk (k.rel r m).choose_spec.1 g) κ ok).grow s1
          fun y m => (tg y m).imp_right fun t => by simp [t], I.box,
        fun op m i hi e g => I.plc op m i hi e (bk (k.opd op m).choose_spec.1 g)⟩
      · rcases app_cases hy with hy | ⟨rfl, rfl⟩
        · obtain ⟨a, b, c, d⟩ := l.ent p y e hy (bk hy m)
          refine ⟨a, b.trans (ask_add l.len (k.names y (List.mem_of_getElem? hy) _) ..).symm, c, d.trans ?_⟩
          have : p < σ.π.length := l.lenπ ▸ (List.getElem?_eq_some_iff.1 hy).1
          simp [Hid.add, List.getElem?_append_left this]
        · have : e = e1 := by
            have : (σ.h.plans ++ [e1])[σ.h.plans.length]? = some e := l.len ▸ m
            simpa using this.symm
          subst this
          refine ⟨rfl, (ask_add l.len (vx _) ..).symm, rfl, (order_eq (c := c) (by rw [get_n, (nn _).1]; exact lc) fun i _ => ?_).trans ?_⟩
          · exact (decT_coin ..).trans (by rw [if_neg (by omega)]; simp)
          · simp [Hid.add, ← l.lenπ]
      · have e1m : e1 ∈ σ.h.plans ++ [e1] := by simp
        rcases s3 y m with m | ⟨i, e⟩ | e
        · exact (I.wf y m).mono fun _ => List.mem_append_left _
        · rw [e]; exact ⟨e1m, .inl rfl⟩
        · rw [e]; exact ⟨e1m, by simp⟩
      · have d : (rcId e i, u) ∈ σ.D := (s3 _ d).resolve_right (by cases i <;> simp [rcId])
        rcases app_cases (y := e1) m with m | ⟨_, rfl⟩
        · exact I.know.rcS p e i u m d
        · exact absurd (by have := I.wf _ d; cases i <;> exact this.1) (no (decT mask c))
      · rcases tg y m with m | t
        · refine (I.src y m).imp_right (.imp (fun ⟨z, a, g⟩ => ⟨z, a, g.trans ?_⟩)
            (.imp (fun ⟨r, a, e, b, g⟩ => ⟨r, a, e, app_get b, g⟩) fun ⟨r, a, e, b, g⟩ => ⟨r, a, e, app_get b, g⟩))
          simp only [nid, Hid.add, get_add l.len (k.lst z a σ.s)]
        · exact .inl (by simp [t])
    · have al : (x σ.s).2.2.Allowed σ.h (x σ.s).1 := by
        cases (x σ.s).2.2 <;> simp [ZName.Allowed, i.1.link.cor]
      simp only [hv, al, and_self, ite_true, get_n, (nn σ.s).1, Entry.ots, Req.c, show ((x σ.s).2.1.get P ET σ.h).ext = _ from (nn σ.s).2.2.2.1]
      simp only [Hon.add, List.getLastD_concat] at t ⊢; exact t
end PrunedLedger
