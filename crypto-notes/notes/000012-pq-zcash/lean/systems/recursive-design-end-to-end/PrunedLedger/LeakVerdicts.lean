import PrunedLedger.ShownNodeValues
import PrunedLedger.PairedStep
/-! The verdicts of Leak are those read from the record -/
namespace PrunedLedger
open Hide Classical
variable {U : Nat} {P : Params} {E : Env U T} {S : Scheme Nat} {rs : List Nat} {ω : K Tag Nat → Nat}
  {R : Rec U} {sh o : Sh} {s π} {h : Hon U T} {G : Entry U T → Prop} {D : List (Id U × Nat)}
  {ans : List Nat} {n : T → T}
local notation "ET" => envT S rs
local notation "tt" => tm P (envT S rs)
abbrev cmT (x : Note T) : T := (x.tri .h).cm .h
theorem Ctx.cm_congr (C : Ctx P S rs ω G D ans n) {x y : Note T} (e : x.map n = y.map n) :
    n (cmT x) = n (cmT y) := by
  simp only [Note.map, Note.mk.injEq] at e
  refine C.F.congr ⟨rfl, ?_⟩
  simp only [Note.tri, List.map_cons, e, List.cons.injEq, and_true]
  exact C.F.congr ⟨rfl, by simp [e]⟩
theorem Ctx.cm_plain (C : Ctx P S rs ω G D ans n) {x : Note T} {y : Note Nat}
    (e : x.map n = ⟨.w y.pk, y.v, .w y.ψ, .w y.rcm⟩) : n (cmT x) = n (cmW y) :=
  C.cm_congr (by rw [e]; simp [Note.map, C.w])
theorem cm_tm (e : Entry U T) (i y v) :
    cmT ⟨y, v, tm P E (psId P e i), tm P E (rcId e i)⟩ = tm P E (.cm e i y v) := by
  rw [← tm_rc, ← tm_ps]; rfl
theorem Rd.note_pk (X : Rd P S rs ω R sh o s π h D ans n) {N} (v : (R.note s N).isSome) (y) :
    (R.note s N).map (·.pk) = some (R.pk s y) ↔ n (N.get P ET h).pk = n (y.get ET) := by
  rcases X.view v with ⟨x, a, -, b⟩ | ⟨p, e, i, y', u, m, a, -, b, -, c⟩
  · rw [show n _ = _ from congrArg Note.pk b, a, ← X.C.w]
    exact Option.some_inj.trans (X.W.pk_iff X.C (.word x.pk) y)
  · rw [a, b]; simpa using X.W.pk_iff X.C y' y
theorem Rd.note (X : Rd P S rs ω R sh o s π h D ans n) {N N'} (v : (R.note s N).isSome)
    (v' : (R.note s N').isSome) : R.note s N = R.note s N' ↔ (N.get P ET h).map n = (N'.get P ET h).map n := by
  have k := X.key v v'
  rcases X.view v with ⟨x, a, -, b⟩ | ⟨p, e, i, y, u, m, a, -, b, -, c⟩ <;>
  rcases X.view v' with ⟨x', a', -, b'⟩ | ⟨p', e', i', y', u', m', a', -, b', -, c'⟩ <;> rw [a, a'] at k ⊢
  · simp [b, b']
  · simp [Note.map] at k ⊢; tauto
  · simp [Note.map] at k ⊢; tauto
  · rw [b, b'] at k ⊢; simp [Note.map, X.W.pk_iff X.C] at k ⊢; tauto
theorem Link.makes (hP : P.Ok) (l : Link P E R s π h) (k : RecOk P R sh o) {p : Nat} {e}
    (m : h.plans[p]? = some e) (ep fee) :
    (∀ N ∈ R.makes s p fee, (R.note s N).isSome ∧ ∃ i y v, ∃ κ : Key, κ.Ok P e.q.n ∧
      rid E e ep fee κ = .cm e i y v ∧ N.get P E h = ⟨y, v, tm P E (psId P e i), tm P E (rcId e i)⟩) ∧
    ∀ κ : Key, κ.Ok P e.q.n → ∀ e' i y v, rid E e ep fee κ = .cm e' i y v → e' = e ∧
      nameOf p i fee ∈ R.makes s p fee ∧ (nameOf p i fee).get P E h = ⟨y, v, tm P E (psId P e i), tm P E (rcId e i)⟩ ∧
      ∀ Y : Form, Y.pairs.length = e.q.n → word Y κ ∈ Y.pairs.map (·.1) ++ [Y.cms] := by
  obtain ⟨x, hx⟩ := l.ex' m
  have q := (l.ent p x e hx m).2.1
  obtain ⟨c1, c2, c3⟩ := l.made hP k (i := none) (fee := fee) hx m rfl
  have w : e.q.w = (x s).2.1.w := by rw [q]; rfl
  simp only [Rec.makes, hx, Option.map_some, Option.getD_some, List.mem_cons, List.mem_map, List.mem_range]
  constructor
  · rintro N (rfl | ⟨i, lt, rfl⟩)
    · exact ⟨Option.isSome_iff_exists.2 ⟨_, c1⟩, none, _, _, .cms, trivial, by rw [rid, ← c2, w]; rfl, c3⟩
    · obtain ⟨d1, d2, d3⟩ := l.made hP k (i := some i) (fee := fee) hx m (List.getElem?_eq_getElem lt)
      obtain ⟨pl, g⟩ := ord_out (E := E) d2
      exact ⟨Option.isSome_iff_exists.2 ⟨_, d1⟩, some i, _, _, .tg pl false, ord_lt g, rid_out g, d3⟩
  · intro κ ok e' i y v g
    cases κ with
    | A => cases g
    | cms => cases g; exact ⟨rfl, .inl rfl, by rw [c3, ← c2, w]; rfl, by simp [word]⟩
    | tg pl b =>
      rcases ord_cases (E := E) e ok with ⟨j, z, a, c⟩ | ⟨j, z, a, c⟩
      · rw [rid_in c] at g; cases g
      · rw [rid_out c] at g; cases b <;> cases g
        have lt : j < (x s).2.1.outs.length := by
          have := (List.getElem?_eq_some_iff.1 a).1; simpa [q, Ask.get] using this
        obtain ⟨d1, d2, d3⟩ := l.made hP k (i := some j) (fee := fee) hx m (List.getElem?_eq_getElem lt)
        cases a.symm.trans d2
        refine ⟨rfl, .inr ⟨j, lt, rfl⟩, d3, fun Y e => List.mem_append_left _ ?_⟩
        have : pl < Y.pairs.length := e ▸ ok
        exact List.mem_map.2 ⟨_, List.getElem_mem this, by simp [word, List.getD, this]⟩

variable {B : Box} {pl} {σ : Hid (Hon U T) (Id U)} {cm : Note Nat → Nat}
set_option quotPrecheck false in
local notation "RD" => Rd P S rs ω R sh o σ.s σ.π σ.h σ.D σ.ans n
/-- a valid name whose cm, if open, is in the table -/
def Good' (R : Rec U) (s : Bool) (n : T → T) (cm : Note Nat → Nat) (N : NoteName) : Prop :=
  (R.note s N).isSome ∧ ∀ x, R.plain s N = some x → n (cmW x) = .w (cm x)
theorem Inv.leaf (I : Inv P ET ω R B pl σ) (X : RD) {ch b N} (M : Min P ET R B σ n ch) (hb : b ∈ ch)
    (g : Good' R σ.s n cm N) :
    n (cmT (N.get P ET σ.h)) ∈ (leaves b).map Tm.w ↔ R.leaf σ.s cm N b := by
  rcases X.view g.1 with ⟨x, a, a', c⟩ | ⟨p, e, i, y, u, m, a, a', c, sr, d⟩ <;> simp only [Rec.leaf, a']
  · simp [X.C.cm_plain c, g.2 x a']
  simp only [decide_eq_true_eq, List.mem_map, leaves, List.mem_flatMap]
  constructor
  · rintro ⟨v, ⟨Y, hY, hv⟩, t⟩
    rw [c, cm_tm] at t
    obtain ⟨z, dz, q⟩ := X.C.entry (x := .cm e i _ u) ⟨List.mem_of_getElem? m, sr⟩ (X.C.cm_closed d) t.symm
    obtain rfl := q.eq (.inl (by simp [Id.tag]))
    obtain ⟨r, hr, e', m', le, k, ok, q⟩ := I.held X M hb hY (v := v) (by
      simp only [List.mem_append, List.mem_map, Form.shows, List.mem_flatMap] at hv ⊢
      exact hv.imp_left fun ⟨p, a, b⟩ => ⟨p, a, by simp [b]⟩) dz (X.C.cm_closed d) (.inl rfl)
    obtain ⟨m1, m2⟩ := X.l.makes X.hP X.k m' r.2.e r.2.fee
    obtain ⟨rfl, f1, f2, -⟩ := m2 k ok _ _ _ _ (q.eq (.inr (by simp [Id.tag])))
    exact ⟨r, hr, _, X.l.terms m' le ▸ f1, (X.note (m1 _ f1).1 g.1).2 (by rw [f2, c])⟩
  · rintro ⟨r, hr, N', hN, t⟩
    obtain ⟨e', m', f, le, w⟩ := M.2 b hb r hr
    rw [X.l.terms m' le] at hN
    obtain ⟨m1, m2⟩ := X.l.makes X.hP X.k m' r.2.e r.2.fee
    obtain ⟨v', i', y', u', k, ok, q1, q2⟩ := m1 N' hN
    refine ⟨word r.2 k, ⟨_, (mem_visits.1 (held_sub hr)).1, (m2 k ok _ _ _ _ q1).2.2.2 _ f⟩, ?_⟩
    rw [← X.C.cm_congr ((X.note v' g.1).1 t), q2, cm_tm, ← q1, (w k ok fun j c => by subst c; cases q1).1]
theorem Det.eq {α} {m : M α} {a b} (h : Det n m a) (e : a = b) : Det n m b := e ▸ h
theorem Det.memW (C : Ctx P S rs ω G D ans n) (x) (l : List Nat) :
    Det n (memT x (l.map .w)) (decide (n x ∈ l.map Tm.w)) :=
  (Det.each _ _ fun _ _ => .eqT _ _).bind (.pure (by
    rw [Bool.eq_iff_iff]; simp [C.w, @eq_comm _ (n x)]))
abbrev fullT (S : Scheme Nat) (rs : List Nat) (h : Hon U T) (P : Params) (x : Fin U × Nat × NoteName) : Full T :=
  ((envT S rs : Env U T).K x.1).full .h x.2.1 (x.2.2.get P (envT S rs) h)
theorem Ctx.full (C : Ctx P S rs ω G D ans n) {x : Fin U × Nat × NoteName}
    (e : n (x.2.2.get P ET h).pk = n ((Payee.addr x.1 x.2.1).get ET)) :
    n ((fullT S rs h P x).cm .h) = n (cmT (x.2.2.get P ET h)) :=
  C.cm_congr (x := (fullT S rs h P x).note .h) (by simp only [Note.map, e]; rfl)
theorem mem_shown' {ch : Chain} {a : Shown} (m : a ∈ shown P ch) : ∃ b ∈ ch, ∃ Y ∈ b, a.tg ∈ Y.pairs ∧ a.e = Y.e := by
  obtain ⟨x, hx, p, hp, rfl⟩ := mem_shown.1 m
  obtain ⟨b, hb, hY⟩ := mem_forms.1 hx
  exact ⟨b, List.mem_of_getElem? hb, _, hY, hp, rfl⟩
theorem Inv.accept (I : Inv P ET ω R B pl σ) (X : RD) {ch x} (M : Min P ET R B σ n ch) (g : Good' R σ.s n cm x.2.2) :
    Det n (acceptT P ((ET).K x.1) ch x.2.1 (x.2.2.get P ET σ.h)) (R.accept σ.s cm ch x) := by
  refine (Det.eqT _ _).bind ((Det.memW X.C _ _).bind ((Det.each _ _ fun _ _ => .eqT _ _).bind (.pure ?_)))
  rw [Bool.eq_iff_iff]
  simp only [Rec.accept, Bool.and_eq_true, decide_eq_true_eq, X.note_pk g.1, and_assoc, Bool.not_eq_true',
    List.any_eq_false, List.forall_mem_map, id, List.any_eq_true, List.map_flatMap, List.mem_flatMap, X.C.w]
  refine and_congr_right fun e => and_congr (exists_congr fun b => and_congr_right fun hb => ?_) ⟨?_, ?_⟩
  · rw [← I.leaf X M hb g, ← X.C.full e]
  · intro a b hb r hr y hy k
    obtain ⟨p, hp, t⟩ := I.spent' X (M.2 b hb r hr) hy g.1 k
    obtain ⟨ht, hb⟩ := List.mem_iff_getElem?.1 hb
    exact a _ (mem_shown.2 ⟨(ht, r.2), mem_forms.2 ⟨b, hb, (mem_visits.1 (held_sub hr)).1⟩, p, hp, rfl⟩) t.symm
  · intro a z m t
    obtain ⟨b, hb, Y, hY, hp, -⟩ := mem_shown' m
    obtain ⟨r, hr, y, hy, k⟩ := I.spent X M hb hY (List.mem_flatMap.2 ⟨_, hp, .head _⟩) g.1 t.symm
    exact a b hb r hr y hy k
theorem Pre.good {m} (p : Pre P S rs ω R B pl cm m σ) (F : σ.Fix ω tt n)
    (v : ∀ t, ∀ a ∈ R.names t m, (R.note t a).isSome) {a} (ha : a ∈ R.names σ.s m) : Good' R σ.s n cm a :=
  ⟨v _ a ha, fun x e => (p.2.1 _ a ha x e).2 n F⟩
theorem Pre.min {m ch} (p : Pre P S rs ω R B pl cm m σ) (F : σ.Fix ω tt n) (s : ∀ t, R.more t m ⊆ R.names t m)
    (c : ch ∈ m.chains) (M : Mined P R cm B ch) : Min P ET R B σ n ch := by
  refine ⟨fun x hx => ?_, fun b hb r hr => p.2.2 n F r (List.mem_flatMap.2 ⟨ch, c, List.mem_flatMap.2 ⟨b, hb, held_sub hr⟩⟩)⟩
  by_cases e : x.2.pairs = []
  · exact .inl ⟨e, (M.2 x hx).1.1 e⟩
  by_cases r : R.Released x.2
  · exact .inr (.inl ⟨e, r⟩)
  refine .inr (.inr fun v hv sv => by_contra fun nv => (M.2 x hx).2 ⟨e, r, v, hv, sv, fun t y hy e => nv ?_⟩)
  obtain ⟨a, ha, g⟩ := List.mem_filterMap.1 hy
  exact e ▸ (p.2.1 t a (s t (List.mem_append_left _ ha)) y g).1
theorem both {α} {f : Bool → α} (e : f false = f true) (s) : f s = f false := by cases s; rfl; exact e.symm
theorem step_credit (hP : P.Ok) {N} (x : Bool → Fin U × Nat × NoteName × Chain) :
    Step P S rs ω N (.credit x) := by
  intro R B pl cm sh o K k v e f ih
  refine (ih (.words [(R.verdict P false cm (.credit x)).toNat]) B sh o pl k).mono fun σ n p F => ⟨p.1, fun b u => ?_⟩
  rw [← both (f := fun s => R.verdict P s cm (.credit x)) e σ.s]
  exact ((p.1.accept (x := ((x σ.s).1, (x σ.s).2.1, (x σ.s).2.2.1)) (p.1.rd hP k F) (p.min F (fun _ _ a => .tail _ a) (by cases σ.s <;> simp [Pair.chains]) (f σ.s))
    (p.good F v (.head _)))) _ _ _ (fun r => K σ.s (.words [r.toNat]) σ.h B) _ _ _

theorem cell_ins (hP : P.Ok) (e : Entry U T) : (∀ c ∈ (e.plan P E).cells, c.ins.length ≤ P.C ∧
    ∀ N ∈ c.ins, ∃ x ∈ e.q.ins, N = (E.K e.a).full E.H x.1 x.2) ∧
    ∀ x ∈ e.q.ins, ∃ c ∈ (e.plan P E).cells, (E.K e.a).full E.H x.1 x.2 ∈ c.ins := by
  simp only [Entry.plan, plan, List.forall_mem_map]
  simp only [List.mem_map, pcell, Cell.ins, items, chunk_map, List.mem_filterMap, List.mem_range]
  constructor
  · refine fun j _ => ⟨(List.length_filterMap_le ..).trans (by simpa using chunk_len), ?_⟩
    rintro N ⟨a, ⟨_, ⟨⟨x | x, i⟩, m, rfl⟩, rfl⟩, g⟩ <;> cases g
    have := List.mem_of_getElem? (mem_order.1 (chunk_sub m))
    exact ⟨x, by simpa [Req.acts] using this, rfl⟩
  · intro x m
    obtain ⟨pl, i, g⟩ := ord_in (E := E) m
    obtain ⟨lt, g'⟩ := List.getElem?_eq_some_iff.1 g
    have := mem_chunk hP lt; rw [g'] at this
    refine ⟨_, ⟨pl / P.C, (Nat.div_lt_iff_lt_mul hP.C).2 ?_, rfl⟩, _,
      List.mem_map.2 ⟨_, List.mem_map.2 ⟨_, this, rfl⟩, rfl⟩, rfl⟩
    have := ord_lt g
    have := Nat.div_add_mod (e.q.n + P.C - 1) P.C
    have := Nat.mod_lt (e.q.n + P.C - 1) hP.C
    rw [Nat.mul_comm, Req.c]; omega
theorem sum_le {C K : Nat} (hC : 0 < C) (l : List Nat) (a : l.length ≤ C) (b : ∀ x ∈ l, C * x ≤ K) : l.sum ≤ K := by
  have : C * l.sum ≤ l.length * K := by
    clear a; induction l with
    | nil => simp
    | cons x l ih =>
      have := ih fun y m => b y (by simp [m]); have := b x (by simp)
      simp [Nat.mul_add, Nat.succ_mul]; omega
  exact Nat.le_of_mul_le_mul_left (this.trans (Nat.mul_le_mul_right _ a)) hC
noncomputable def evN (P : Params) (n : T → T) (c : Chain) (N : Full T) : Bool × Nat :=
  let i := (c.map fun b => decide (n (N.cm .h) ∈ (leaves b).map Tm.w)).findIdx id
  (i < c.length && !((List.range' (i / P.E) (ep P c.length - i / P.E)).map fun f =>
    decide (n (N.nf .h f) ∈ (0 :: F P c f).map Tm.w)).any id, ep P c.length - i / P.E)
theorem Inv.evid (I : Inv P ET ω R B pl σ) (X : RD) {ch ℓ x} (M : Min P ET R B σ n ch) (g : Good' R σ.s n cm x.2.2)
    (a : R.accept σ.s cm ch x) : evN P n (ch.take ℓ) (fullT S rs σ.h P x) =
      ((ch.take ℓ).any (R.leaf σ.s cm x.2.2),
        ep P (ch.take ℓ).length - (ch.take ℓ).findIdx (R.leaf σ.s cm x.2.2) / P.E) := by
  simp only [Rec.accept, decide_eq_true_eq, X.note_pk g.1] at a
  have e : ((ch.take ℓ).map fun b => decide (n ((fullT S rs σ.h P x).cm .h) ∈ (leaves b).map Tm.w)) =
      (ch.take ℓ).map (R.leaf σ.s cm x.2.2) := List.map_congr_left fun b hb => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, X.C.full a.1, I.leaf X M (List.mem_of_mem_take hb) g]
  have no : ∀ f, n ((fullT S rs σ.h P x).nf .h f) ∉ (0 :: F P (ch.take ℓ) f).map Tm.w := by
    intro f m
    obtain ⟨v, m, t⟩ := List.mem_map.1 m
    rcases List.mem_cons.1 m with rfl | m
    · obtain ⟨z, d, q⟩ := X.C.entry (x := nid P ET σ.h x f) trivial (X.C.closed (by simp [nid, Id.tag])) t.symm
      exact X.C.not_ans d (fun o => X.C.closed (by simp [nid, Id.tag]) ((X.C.of_eqv q).symm'.opened o)) (.head _)
    · obtain ⟨z, m, q⟩ := mem_F.1 m
      obtain ⟨b, hb, Y, hY, hp, -⟩ := mem_shown' m
      obtain ⟨r, hr, y, hy, k⟩ := I.spent X M (List.mem_of_mem_take hb) hY (v := v) (List.mem_flatMap.2 ⟨_, hp, by
        rw [← show _ = v from congrArg Prod.snd q]; simp only [Shown.filed]; split <;> simp⟩) g.1 t.symm
      exact a.2.2 b (List.mem_of_mem_take hb) r hr y hy k
  simp only [evN, e, no, List.findIdx_map, Function.comp_def, id]
  generalize ch.take ℓ = c
  congr 1; rw [Bool.eq_iff_iff]; simp [List.findIdx_lt_length]
theorem Inv.prove (I : Inv P ET ω R B pl σ) (X : RD) {p ch ℓ fee e} (m : σ.h.plans[p]? = some e)
    (f : R.Fair P B cm (.release p ch ℓ fee)) (M : Min P ET R B σ n ch) (g : ∀ y ∈ R.ins σ.s p, Good' R σ.s n cm y.2.2) :
    Det n (proveT P ET e ch ℓ fee) (R.verdict P σ.s cm (.release p ch ℓ fee)) := by
  obtain ⟨i1, i2⟩ := X.l.ins X.k m
  obtain ⟨x, hx⟩ := X.l.ex' m
  have q := (X.l.ent p x e hx m).2.1
  obtain ⟨c1, c2⟩ := cell_ins (E := ET) X.hP e
  have a : Det n (each (fun x : Nat × Note T => acceptT P ((ET).K e.a) ch x.1 x.2) e.q.ins)
      ((R.ins σ.s p).map (R.accept σ.s cm ch)) := by
    rw [i1]; clear i1 f; generalize R.ins σ.s p = l at *
    induction l with
    | nil => exact .pure rfl
    | cons y l ih =>
      exact ((i2 y (.head _)).1 ▸ I.accept X ‹_› (g y (.head _))).bind
        ((ih (fun z m => g z (.tail _ m)) fun z m => i2 z (.tail _ m)).bind (.pure rfl))
  have d : ∀ N, Det n (evidT P (ch.take ℓ) N) (evN P n (ch.take ℓ) N) := fun N => by
    refine Det.bind (Det.each _ _ fun _ _ => .memW X.C _ _) ?_
    exact Det.bind (Det.each _ _ fun _ _ => .memW X.C _ _) (.pure rfl)
  refine a.bind ((Det.each (fun c => c.ins.map (evN P n (ch.take ℓ))) _ fun c _ =>
    Det.each _ _ fun N _ => d N).bind (.pure ?_))
  rw [Bool.eq_iff_iff]
  have ev : ∀ y ∈ R.ins σ.s p, R.accept σ.s cm ch y → evN P n (ch.take ℓ)
      (((ET).K e.a).full (ET : Env U T).H y.2.1 (y.2.2.get P ET σ.h)) = ((ch.take ℓ).any (R.leaf σ.s cm y.2.2),
        ep P (ch.take ℓ).length - (ch.take ℓ).findIdx (R.leaf σ.s cm y.2.2) / P.E) :=
    fun y hy a => by rw [← (i2 y hy).1]; exact I.evid X M (g y hy) a
  rw [i1] at c1 c2
  simp only [Rec.verdict, decide_eq_true_eq, List.all_eq_true, List.forall_mem_map, id, hx, Option.mem_def,
    Option.some.injEq, exists_eq_left', show e.q.eb = (x σ.s).2.1.eb by rw [q]; rfl,
    show e.q.cap = (x σ.s).2.1.cap by rw [q]; rfl] at c2 ⊢
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, ⟨h3, h4⟩, fun y hy => ⟨h2 y hy, ?_⟩⟩
    obtain ⟨c, hc, mc⟩ := c2 y hy
    have := (h5 c hc).1 _ mc; rwa [ev y hy (h2 y hy)] at this
  · rintro ⟨h1, ⟨h3, h4⟩, h2⟩
    refine ⟨h1, fun y hy => (h2 y hy).1, h3, h4, fun c hc => ⟨fun N mN => ?_,
      sum_le X.hP.C _ (by simpa using (c1 c hc).1) (by
        simp only [List.forall_mem_map]; intro N mN
        obtain ⟨_, t, rfl⟩ := (c1 c hc).2 N mN
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 t
        rw [ev y hy (h2 y hy).1, List.length_take, min_eq_left h1]; exact f.2.1 _ y hy (h2 y hy).2)⟩⟩
    obtain ⟨_, t, rfl⟩ := (c1 c hc).2 N mN
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 t
    rw [ev y hy (h2 y hy).1]; exact (h2 y hy).2
end PrunedLedger
