import PrunedLedger.PairedNodeIds
import Ledger.PlacesStep
import PrunedLedger.HonestCodeMaps
/-! The invariant that ties the record to Leak's nodes on one side -/
namespace PrunedLedger
open Hide
variable {U : Nat} (P : Rows) (E : Env U T)
inductive Key | A (j : Nat) | tg (pl : Nat) (b : Bool) | cms deriving DecidableEq
def Key.Ok (P : Params) (n : Nat) : Key → Prop | .A j => j < (n + P.C - 1) / P.C | .tg pl _ => pl < n | .cms => True
def word (Y : Form) : Key → Nat
  | .A j => Y.eff.a j | .cms => Y.cms
  | .tg pl b => if b then (Y.pairs.getD pl (0, 0)).2 else (Y.pairs.getD pl (0, 0)).1
def Entry.ord (e : Entry U T) := order E.H (E.K e.a) e.q e.z e.dec
def rid (e : Entry U T) (ep fee : Nat) : Key → Id U
  | .A j => .A e j | .cms => .cm e none e.q.pks (e.q.w - fee)
  | .tg pl b => match (e.ord E)[pl]? with
    | some (.inl x, _) => .nf e.a x.1 x.2.rcm x.2.ψ (ep + b.toNat)
    | some (.inr x, i) => if b then .pad e (i - e.q.ins.length) else .cm e (some (i - e.q.ins.length)) x.1 x.2
    | none => .r 0
def nid (h : Hon U T) (x : Fin U × Nat × NoteName) (f : Nat) : Id U :=
  .nf x.1 x.2.1 (x.2.2.get P E h).rcm (x.2.2.get P E h).ψ f
def Ask.n (q : Ask U) : Nat := q.ins.length + q.outs.length
def Ask.src (q : Ask U) : Option Nat → Option (Payee U × Nat) | some i => q.outs[i]? | none => some (q.pks, q.w)
abbrev Opd.at (o : Opd) (s : Bool) : Option Nat := o.i.map (· s)

structure RecOk (R : Rec U) (sh o : Sh) : Prop where
  names : ∀ x ∈ R.plans, ∀ s, ∀ y ∈ (x s).2.1.ins, (R.note s y.2).isSome
  shape : ∀ x ∈ R.plans, ∀ s, let q := (x s).2.1; let q' := (x false).2.1
    (1 ≤ q.n ∧ q.n ≤ (P.of q.ext).nmax ∧ q.vb.natAbs ≤ P.M ∧ q.cap ≤ q.w) ∧
    q.n = q'.n ∧ q.vb = q'.vb ∧ q.id = q'.id ∧ q.ext = q'.ext ∧ q.text.tail = q'.text.tail
  opd : ∀ o ∈ R.opened, ∃ x, R.plans[o.p]? = some x ∧ ∃ a v, ∀ s, ∃ y,
    (x s).2.1.src (o.at s) = some (y, v) ∧ R.pk s y = .w a
  rel : ∀ r ∈ R.rels, ∃ x, R.plans[r.1]? = some x ∧ (∀ s, r.2.fee ≤ (x s).2.1.w) ∧ N1 (P.of r.2.eff.ext) r.2 ∧
    let q := (x false).2.1; r.2.eff = ⟨q.n, q.vb, q.id, q.ext, r.2.eff.memo, r.2.eff.A⟩
  lst : ∀ l ∈ R.lists, ∀ s, (R.note s (l.1 s).2.2).isSome
  sh : sh = R.plans.map fun x => ((x false).2.1.n, fun s => (x s).2.1.ins.length)
  o : ∀ y ∈ o, ∃ op ∈ R.opened, op.p = y.1 ∧ ∃ i, op.i = some i ∧ ∀ s, y.2 s = (R.ins s op.p).length + i s
structure Link (R : Rec U) (s : Bool) (π : List (List Nat)) (h : Hon U T) : Prop where
  len : h.plans.length = R.plans.length
  lenπ : π.length = R.plans.length
  cor : h.corrupt = []
  ent : ∀ (p : Nat) x e, R.plans[p]? = some x → h.plans[p]? = some e → e.a = (x s).1 ∧
    e.q = (x s).2.1.get P E h ∧ e.z = (x s).2.2.get E ∧ (e.ord E).map (·.2) = perm (π.getD p [])
  nd : h.plans.Nodup
structure Know (R : Rec U) (s : Bool) (h : Hon U T) (D : List (Id U × Nat)) : Prop where
  pkS : ∀ a k v, (.pk a k, v) ∈ D → ∃ x ∈ R.pks, x.1 s = .pk a k
  pkC : ∀ x ∈ R.pks, ∀ a k, x.1 s = .pk a k → (.pk a k, x.2) ∈ D
  rcS : ∀ (p : Nat) e i v, h.plans[p]? = some e → (rcId e i, v) ∈ D → ∃ o ∈ R.opened, o.p = p ∧ o.at s = i
  rcC : ∀ o ∈ R.opened, ∀ e, h.plans[o.p]? = some e →
    (rcId e (o.at s), o.rcm) ∈ D ∧ (psId P e (o.at s), o.ψ) ∈ D
  msk : ∀ e ∈ h.plans, ∃ v, (.co e 7 0, v) ∈ D
  ots : ∀ v ∈ R.ots, ∃ e i, (.ot e i, v) ∈ D
def cmω (ω : K Tag Nat → Nat) (a v b c : Nat) : Nat := ω (.call .cm [ω (.call .own [c, a]), b, v])
/-- x was shown with the word v: drawn, or a cm that was open -/
def Val (ω : K Tag Nat → Nat) (D : List (Id U × Nat)) (ans : List Nat) (x : Id U) (v : Nat) : Prop :=
  (x, v) ∈ D ∨ v ∈ ans ∧ (∀ u, (x, u) ∉ D) ∧ ∃ e i y u a b c, x = .cm e i y u ∧
    (y = .w a ∨ ∃ a' k, y = tm P E (.pk a' k) ∧ (.pk a' k, a) ∈ D) ∧
    (psId P e i, b) ∈ D ∧ (rcId e i, c) ∈ D ∧ v = cmω ω a u b c
structure Inv (ω : K Tag Nat → Nat) (R : Rec U) (B : Box) (pl : Nat → Nat → Nat)
    (σ : Hid (Hon U T) (Id U)) : Prop where
  link : Link P E R σ.s σ.π σ.h
  wf : ∀ y ∈ σ.D, y.1.Wf (· ∈ σ.h.plans)
  know : Know P R σ.s σ.h σ.D
  src : ∀ y ∈ σ.D, y.1.tag ∈ [Tag.key, .co, .pk, .ot] ∨ (∃ l ∈ R.lists, y.1 = nid P E σ.h (l.1 σ.s) l.2) ∨
    (∃ r ∈ R.rels, ∃ e, σ.h.plans[r.1]? = some e ∧ ∃ k : Key, k.Ok (P.of e.q.ext) e.q.n ∧ y.1 = rid E e r.2.e r.2.fee k) ∨
    ∃ o ∈ R.opened, ∃ e, σ.h.plans[o.p]? = some e ∧ y.1 = psId P e (o.at σ.s)
  rel : ∀ r ∈ R.rels, ∀ e, σ.h.plans[r.1]? = some e → ∀ k : Key, k.Ok (P.of e.q.ext) e.q.n →
    Val P E ω σ.D σ.ans (rid E e r.2.e r.2.fee k) (word r.2 k)
  box : ∀ x ∈ B.v, (∃ r ∈ R.rels, ∃ j < r.2.eff.c, x = r.2.inst (P.of r.2.eff.ext) x.an j) ∨ ∀ w ∈ x.outs, w ∈ 0 :: σ.ans
  plc : ∀ o ∈ R.opened, ∀ i, o.i = some i → ∀ e, σ.h.plans[o.p]? = some e →
    ((e.ord E).map (·.2)).idxOf (e.q.ins.length + i σ.s) = pl o.p (i false)

variable {P E} {S : Setup} {rs : List Nat} {ω : K Tag Nat → Nat} {R : Rec U} {sh o : Sh} {s π}
  {h : Hon U T} {G : Entry U T → Prop} {D : List (Id U × Nat)} {ans : List Nat} {n : T → T}
local notation "ET" => envT S rs
local notation "tt" => tm P (envT S rs)
theorem Link.ex (l : Link P E R s π h) {p : Nat} {x} (m : R.plans[p]? = some x) : ∃ e, h.plans[p]? = some e :=
  ⟨_, List.getElem?_eq_getElem (l.len ▸ (List.getElem?_eq_some_iff.1 m).1)⟩
theorem Link.ex' (l : Link P E R s π h) {p : Nat} {e} (m : h.plans[p]? = some e) : ∃ x, R.plans[p]? = some x :=
  ⟨_, List.getElem?_eq_getElem (l.len ▸ (List.getElem?_eq_some_iff.1 m).1)⟩
theorem z_inj {a b : ZName} (e : a.get (ET : Env U T) = b.get (ET : Env U T)) : a = b := by
  cases a <;> cases b <;> simp_all [ZName.get, envT, Setup.env, cast_w]
theorem z_form (a : ZName) : (∃ i, a.get (ET : Env U T) = .atom i) ∨ ∃ v, a.get (ET : Env U T) = .w v := by
  cases a; exacts [.inl ⟨_, rfl⟩, .inr ⟨_, rfl⟩]
theorem Link.idx (l : Link P E R s π h) {p p' : Nat} {e} (m : h.plans[p]? = some e)
    (m' : h.plans[p']? = some e) : p = p' :=
  (List.getElem?_inj (List.getElem?_eq_some_iff.1 m).1 l.nd).1 (m.trans m'.symm)
theorem mkCtx (msk : ∀ e, G e → ∃ v, (.co e 7 0, v) ∈ D) (wf : ∀ y ∈ D, y.1.Wf G)
    (F : Fix ω (D.map fun y => (tt y.1, y.2)) ans n) : Ctx P S rs ω G D ans n := ⟨F, wf, mask_inj F msk⟩

theorem Know.ots' (W : Know P R s h D) {D'} (g : D ⊆ D') : ∀ v ∈ R.ots, ∃ e i, (.ot e i, v) ∈ D' :=
  fun v m => let ⟨e, i, a⟩ := W.ots v m; ⟨e, i, g a⟩
theorem Know.pk_w (W : Know P R s h D) {y a} (e : R.pk s y = .w a) :
    y.get ET = .w a ∨ ∃ a' k, y.get ET = tt (.pk a' k) ∧ (.pk a' k, a) ∈ D := by
  cases y with
  | word x => cases e; exact .inl rfl
  | addr a' k =>
    simp only [Rec.pk] at e; split at e <;> cases e
    rename_i x hx
    exact .inr ⟨a', k, rfl, W.pkC x (List.mem_of_find?_eq_some hx) _ _ (by simpa using List.find?_some hx)⟩
theorem Ctx.kn (C : Ctx P S rs ω G D ans n) {y a}
    (e : y = .w a ∨ ∃ a' k, y = tt (.pk a' k) ∧ (.pk a' k, a) ∈ D) : n y = .w a := by
  rcases e with rfl | ⟨_, _, rfl, m⟩; exacts [C.w _, C.hit m]
theorem Know.pk (W : Know P R s h D) (C : Ctx P S rs ω G D ans n) (y : Payee U) :
    (∃ a, R.pk s y = .w a ∧ n (y.get ET) = .w a) ∨
    ∃ a k, y = .addr a k ∧ R.pk s y = .pk a k ∧ Sec n (tt (.pk a k)) := by
  cases y with
  | word x => exact .inl ⟨x, rfl, C.w _⟩
  | addr a k =>
    cases f : R.pks.find? (·.1 s = .pk a k) with
    | some x => have : R.pk s (.addr a k) = .w x.2 := by simp only [Rec.pk, f]
                exact .inl ⟨_, this, C.kn (W.pk_w this)⟩
    | none =>
      refine .inr ⟨a, k, rfl, by simp only [Rec.pk, f], C.fresh trivial (C.closed (by simp [Id.tag])) ?_⟩
      rintro ⟨y, v⟩ m e
      obtain rfl := e.eq (.inl (by simp [Id.tag]))
      obtain ⟨x, m, e⟩ := W.pkS _ _ _ m
      simpa [e] using List.find?_eq_none.1 f x m
theorem Know.pk_iff (W : Know P R s h D) (C : Ctx P S rs ω G D ans n) (y y' : Payee U) :
    R.pk s y = R.pk s y' ↔ n (y.get ET) = n (y'.get ET) := by
  rcases W.pk C y with ⟨a, e, g⟩ | ⟨a, k, rfl, e, g⟩ <;> rcases W.pk C y' with ⟨a', e', g'⟩ | ⟨a', k', rfl, e', g'⟩
  · simp [e, e', g, g']
  · simp only [e, e', g, reduceCtorEq, false_iff]; exact fun c => g' (isW_iff.2 ⟨_, c.symm⟩)
  · simp only [e, e', g', reduceCtorEq, false_iff]; exact fun c => g (isW_iff.2 ⟨_, c⟩)
  · rw [e, e']
    refine ⟨fun c => by cases c; rfl, fun c => ?_⟩
    cases (C.eqv0 (x := .pk a k) (y := .pk a' k') trivial trivial (by simp [Id.tag]) (by simp [Id.tag]) c).eq
      (.inl (by simp [Id.tag])); rfl

theorem eff_a (e : Entry U T) {j} (hj : j < e.q.c (P.of e.q.ext)) : (e.eff P E).a j = tm P E (.A e j) := by
  simp [Entry.eff, Entry.plan, plan, Eff.a, List.getD, hj, tm, tm0]
theorem get_n (q : Ask U) : (q.get P E h).n = q.n := by simp [Ask.get, Req.n, Ask.n]
theorem Link.ext (l : Link P E R s π h) (k : RecOk P R sh o) {p : Nat} {x e} (hx : R.plans[p]? = some x)
    (m : h.plans[p]? = some e) : e.q.ext = (x false).2.1.ext := by
  rw [(l.ent p x e hx m).2.1]; exact (k.shape x (List.mem_of_getElem? hx) s).2.2.2.2.1
theorem Link.relx (l : Link P E R s π h) (k : RecOk P R sh o) {r e} (hr : r ∈ R.rels) (m : h.plans[r.1]? = some e) :
    r.2.eff.ext = e.q.ext := by
  obtain ⟨x, hx, -, -, c⟩ := k.rel r hr; rw [l.ext k hx m, c]
theorem Link.c_pos (hP : P.Ok) (l : Link P E R s π h) (k : RecOk P R sh o) {p : Nat} {e}
    (m : h.plans[p]? = some e) : 0 < e.q.c (P.of e.q.ext) := by
  obtain ⟨x, hx⟩ := l.ex' m
  have := (k.shape x (List.mem_of_getElem? hx) s).1.1
  have g : e.q.n = (x s).2.1.n := by rw [(l.ent p x e hx m).2.1, get_n]
  exact Nat.div_pos (by omega) (hP.row _).C
theorem rc_wf {e i} (g : G e) : (rcId e i).Wf G ∧ (rcId e i).tag = .co := by
  cases i <;> simp [rcId, Id.Wf, g, Id.tag]
theorem rc_inj {e e' : Entry U T} {i i'} (c : rcId e i = rcId e' i') : e = e' ∧ i = i' := by
  cases i <;> cases i' <;> simp [rcId] at c ⊢
  · exact c
  · obtain ⟨rfl, c⟩ := c; simpa using c
/-- a named note is written or opened, or made by a plan and its rcm is secret -/
inductive View (P S rs) (R : Rec U) (s) (h : Hon U T) (n : T → T) (N : NoteName) : Prop
  | plain (x : Note Nat) : R.note s N = some ⟨.w x.pk, x.v, .w x.ψ, .w x.rcm⟩ → R.plain s N = some x →
      (N.get P (envT S rs) h).map n = ⟨.w x.pk, x.v, .w x.ψ, .w x.rcm⟩ → View P S rs R s h n N
  | sec (p : Nat) (e i y v) : h.plans[p]? = some e → R.note s N = some ⟨R.pk s y, v, .ψ p i, .rcm p i⟩ →
      R.plain s N = none → N.get P (envT S rs) h =
        ⟨y.get (envT S rs), v, tm P (envT S rs) (psId P e i), tm P (envT S rs) (rcId e i)⟩ →
      Src e i (y.get (envT S rs)) v → Sec n (tm P (envT S rs) (rcId e i)) → View P S rs R s h n N
theorem Link.made (hP : P.Ok) (l : Link P E R s π h) (k : RecOk P R sh o) {p : Nat} {x e i fee y v}
    (hx : R.plans[p]? = some x) (m : h.plans[p]? = some e) (c : (x s).2.1.src i = some (y, v)) :
    let u := if i.isSome then v else v - fee
    R.note s (nameOf p i fee) = some (R.made s p i y u) ∧ Src e i (y.get E) u ∧
    (nameOf p i fee).get P E h = ⟨y.get E, u, tm P E (psId P e i), tm P E (rcId e i)⟩ := by
  have q := (l.ent p x e hx m).2.1
  cases i with
  | none =>
    cases c
    have := l.c_pos hP k m
    refine ⟨by simp [nameOf, Rec.note, hx], by simp [Src, q, Ask.get], ?_⟩
    simp only [nameOf, NoteName.get, m, Option.map_some, Option.getD_some, Entry.change,
      eff_a e (show e.q.c (P.of e.q.ext) - 1 < e.q.c (P.of e.q.ext) by omega)]
    congr 1 <;> simp [q, Ask.get]
  | some i =>
    have c : (x s).2.1.outs[i]? = some (y, v) := c
    have d : e.q.outs[i]? = some (y.get E, v) := by simp [q, Ask.get, c]
    refine ⟨by simp [nameOf, Rec.note, hx, c], d, ?_⟩
    simp only [nameOf, NoteName.get, m, Option.bind_some, Entry.out, d]; rfl
theorem note_cases {N} (v : (R.note s N).isSome) : (∃ x, N = .plain x) ∨
    ∃ p i fee x y, N = nameOf p i fee ∧ R.plans[p]? = some x ∧ (x s).2.1.src i = some y := by
  cases N with
  | plain x => exact .inl ⟨x, rfl⟩
  | change p fee =>
    cases hx : R.plans[p]? <;> simp [Rec.note, hx] at v
    exact .inr ⟨p, none, fee, _, _, rfl, hx, rfl⟩
  | out p i =>
    cases hx : R.plans[p]? <;> simp [Rec.note, hx] at v
    exact .inr ⟨p, some i, 0, _, _, rfl, hx, List.getElem?_eq_getElem v⟩
theorem view (hP : P.Ok) (l : Link P ET R s π h) (k : RecOk P R sh o) (W : Know P R s h D)
    (C : Ctx P S rs ω (· ∈ h.plans) D ans n) {N} (v : (R.note s N).isSome) : View P S rs R s h n N := by
  rcases note_cases v with ⟨x, rfl⟩ | ⟨p, i, fee, x, ⟨y, u⟩, rfl, hx, c⟩
  · exact .plain x rfl rfl (by simp [NoteName.get, Note.map, cast_w, C.w])
  obtain ⟨e, m⟩ := l.ex hx
  obtain ⟨a1, a2, a3⟩ := l.made hP k (fee := fee) hx m c
  generalize (if i.isSome then u else u - fee) = u' at *
  cases f : R.opened.find? fun o => o.p = p ∧ o.i.map (· s) = i with
  | some op =>
    have mo := List.mem_of_find?_eq_some f
    obtain ⟨rfl, rfl⟩ : op.p = p ∧ op.at s = i := by simpa using List.find?_some f
    obtain ⟨x', hx', a, _, g⟩ := k.opd op mo
    obtain ⟨y', g1, g2⟩ := g s
    cases hx.symm.trans hx'; cases c.symm.trans g1
    simp only [Rec.made, f, g2] at a1
    obtain ⟨b1, b2⟩ := W.rcC op mo e m
    exact .plain ⟨a, u', op.ψ, op.rcm⟩ a1 (by simp only [Rec.plain, a1])
      (by simp only [a3, Note.map, C.kn (W.pk_w g2), C.hit b1, C.hit b2])
  | none =>
    simp only [Rec.made, f] at a1
    have w := rc_wf (G := (· ∈ h.plans)) (i := i) (List.mem_of_getElem? m)
    refine .sec p e i y u' m a1 (by simp only [Rec.plain, a1]; split <;> simp_all) a3 a2
      (C.fresh w.1 (C.closed (by simp [w.2])) ?_)
    rintro ⟨z, v⟩ mz g
    obtain rfl := g.eq (.inl (by simp [w.2]))
    obtain ⟨op, mo, g⟩ := W.rcS _ _ _ _ m mz
    simpa [g.1, g.2] using List.find?_eq_none.1 f op mo
end PrunedLedger
