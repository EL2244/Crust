import PrunedLedger.RecordInvariant
import Ledger.ProveEvidence
/-! Values of shown nodes; tests against chains are read from releases -/
namespace PrunedLedger
open Hide
variable {U : Nat} {P : Params} {E : Env U T} {S : Scheme Nat} {rs : List Nat} {ω : K Tag Nat → Nat}
  {R : Rec U} {sh o : Sh} {s π} {h : Hon U T} {G : Entry U T → Prop} {D : List (Id U × Nat)}
  {ans : List Nat} {n : T → T}
local notation "ET" => envT S rs
local notation "tt" => tm P (envT S rs)
/-- all that the lemmas on names need -/
structure Rd (P : Params) (S rs ω) (R : Rec U) (sh o s π h D ans n) : Prop where
  hP : P.Ok
  l : Link P (envT S rs) R s π h
  k : RecOk P R sh o
  W : Know P R s h D
  C : Ctx P S rs ω (· ∈ h.plans) D ans n
theorem Rd.view (X : Rd P S rs ω R sh o s π h D ans n) {N} (v : (R.note s N).isSome) :
    View P S rs R s h n N := PrunedLedger.view X.hP X.l X.k X.W X.C v
theorem Rd.key (X : Rd P S rs ω R sh o s π h D ans n) {N N'} (v : (R.note s N).isSome)
    (v' : (R.note s N').isSome) : ((R.note s N).map fun n => (n.rcm, n.ψ)) = ((R.note s N').map fun n => (n.rcm, n.ψ))
    ↔ n (N.get P ET h).rcm = n (N'.get P ET h).rcm ∧ n (N.get P ET h).ψ = n (N'.get P ET h).ψ := by
  rcases X.view v with ⟨x, a, -, b⟩ | ⟨p, e, i, y, u, m, a, -, b, -, c⟩ <;>
  rcases X.view v' with ⟨x', a', -, b'⟩ | ⟨p', e', i', y', u', m', a', -, b', -, c'⟩ <;>
  (try simp only [Note.map, Note.mk.injEq] at b b') <;> rw [a, a']
  · simp [b, b']
  · simp only [b, b']; simpa using fun g => absurd (isW_iff.2 ⟨_, g.symm⟩) c'
  · simp only [b, b']; simpa using fun g => absurd (isW_iff.2 ⟨_, g⟩) c
  · simp only [b, b', Option.map_some, Option.some.injEq, Prod.mk.injEq, Sy.rcm.injEq, Sy.ψ.injEq, and_self]
    constructor
    · rintro ⟨rfl, rfl⟩; cases m.symm.trans m'; exact ⟨rfl, rfl⟩
    · intro g
      have w := rc_wf (G := (· ∈ h.plans)) (i := i) (List.mem_of_getElem? m)
      have w' := rc_wf (G := (· ∈ h.plans)) (i := i') (List.mem_of_getElem? m')
      obtain ⟨rfl, rfl⟩ := rc_inj ((X.C.eqv0 w.1 w'.1 (by simp [w.2]) (by simp [w'.2]) g.1).eq (.inl (by simp [w.2])))
      exact ⟨X.l.idx m m', rfl⟩
theorem Rd.nid (X : Rd P S rs ω R sh o s π h D ans n) {x x' : Fin U × Nat × NoteName} {f f'}
    (v : (R.note s x.2.2).isSome) (v' : (R.note s x'.2.2).isSome) : Eqv n (nid P ET h x f) (nid P ET h x' f') ↔
      R.key s x.1 x.2.1 x.2.2 = R.key s x'.1 x'.2.1 x'.2.2 ∧ f = f' := by
  simp only [Rec.key, Prod.mk.injEq, X.key v v', PrunedLedger.nid]
  constructor
  · rintro (e | ⟨_, _, _, _, _, _, _, a, b, c, d⟩)
    · simp only [Id.nf.injEq] at e; simp [e]
    · cases a; simp only [Id.nf.injEq] at b; simp [b, c, d]
  · rintro ⟨⟨a, b, c, d⟩, rfl⟩; exact .inr ⟨_, _, _, _, _, _, _, rfl, by rw [a, b], c, d⟩
theorem Ctx.cm_args (C : Ctx P S rs ω G D ans n) {x y z : T} {a b c u} (hx : n x = .w c) (hy : n y = .w a)
    (hz : n z = .w b) : [Tm.h .own [x, y], z, .w u].map n = [ω (.call .own [c, a]), b, u].map .w := by
  simp [C.pub (t := .own) (a := [x, y]) (vs := [c, a]) (by simp) (by simp [hx, hy]), hz, C.w]
theorem Ctx.valw (C : Ctx P S rs ω G D ans n) {x v l} (w : x.Wf G) (a : Val P ET ω D l x v) :
    n (tt x) = .w v := by
  rcases a with a | ⟨-, no, e, i, y, u, a, b, c, rfl, h1, h2, h3, rfl⟩
  · exact C.hit a
  · refine C.F.opn _ _ _ (C.miss fun z m _ s => no z.2 ?_)
      (C.cm_args (tm_rc P _ e i ▸ C.hit h3) (C.kn h1) (tm_ps P _ e i ▸ C.hit h2))
    rw [(C.same w (C.wf _ m) s).eq (.inl (by simp [Id.tag]))]; exact m

theorem ord_len (e : Entry U T) : (e.ord E).length = e.q.n := by simp [Entry.ord, order, Req.n]
theorem ord_nodup (e : Entry U T) : ((e.ord E).map (·.2)).Nodup :=
  ((List.perm_insertionSort _ _).map Prod.snd).nodup_iff.2 (by simp [List.nodup_range'])
theorem ord_cases (e : Entry U T) {pl} (h : pl < e.q.n) :
    (∃ i x, e.q.ins[i]? = some x ∧ (e.ord E)[pl]? = some (.inl x, i)) ∨
    ∃ i y, e.q.outs[i]? = some y ∧ (e.ord E)[pl]? = some (.inr y, e.q.ins.length + i) := by
  have g := List.getElem?_eq_getElem (l := e.ord E) (by rwa [ord_len])
  generalize (e.ord E)[pl]'_ = z at g
  obtain ⟨z, i⟩ := z
  have := mem_order.1 (List.mem_of_getElem? g)
  simp only [Req.acts, List.getElem?_append, List.length_map, List.getElem?_map] at this
  split at this <;> obtain ⟨x, a, rfl⟩ := Option.map_eq_some_iff.1 this
  · exact .inl ⟨i, x, a, g⟩
  · exact .inr ⟨_, x, a, by rw [g]; congr 2; omega⟩
theorem ord_lt {e : Entry U T} {pl : Nat} {z} (g : (e.ord E)[pl]? = some z) : pl < e.q.n :=
  ord_len (E := E) e ▸ (List.getElem?_eq_some_iff.1 g).1
theorem ord_in {e : Entry U T} {x} (m : x ∈ e.q.ins) : ∃ (pl : Nat) (i : Nat), (e.ord E)[pl]? = some (.inl x, i) := by
  obtain ⟨i, m⟩ := List.mem_iff_getElem?.1 m
  obtain ⟨pl, g⟩ := List.mem_iff_getElem?.1 (show (Sum.inl x, i) ∈ e.ord E from mem_order.2 (by
    simp [Req.acts, List.getElem?_append, (List.getElem?_eq_some_iff.1 m).1, (List.getElem?_eq_some_iff.1 m).2]))
  exact ⟨pl, i, g⟩
theorem ord_out {e : Entry U T} {i : Nat} {y} (m : e.q.outs[i]? = some y) :
    ∃ pl : Nat, (e.ord E)[pl]? = some (.inr y, e.q.ins.length + i) :=
  List.mem_iff_getElem?.1 (mem_order.2 (by simp [Req.acts, List.getElem?_append, m]))
theorem ord_idx {e : Entry U T} {pl : Nat} {z} (g : (e.ord E)[pl]? = some z) :
    ((e.ord E).map (·.2)).idxOf z.2 = pl := by
  obtain ⟨lt, g⟩ := List.getElem?_eq_some_iff.1 g
  have := (ord_nodup (E := E) e).idxOf_getElem (i := pl) (by simpa)
  simpa [g] using this
theorem rid_in {e : Entry U T} {pl x i ep fee b} (g : (e.ord E)[pl]? = some (.inl x, i)) :
    rid E e ep fee (.tg pl b) = .nf e.a x.1 x.2.rcm x.2.ψ (ep + b.toNat) := by simp only [rid, g]
theorem rid_out {e : Entry U T} {pl y i ep fee b} (g : (e.ord E)[pl]? = some (.inr y, e.q.ins.length + i)) :
    rid E e ep fee (.tg pl b) = if b then .pad e i else .cm e (some i) y.1 y.2 := by
  simp only [rid, g, Nat.add_sub_cancel_left]
theorem rid_wf {e : Entry U T} {ep fee} {k : Key} (g : G e) (ok : k.Ok P e.q.n) : (rid E e ep fee k).Wf G := by
  cases k with
  | A => exact g
  | cms => exact ⟨g, rfl⟩
  | tg pl b =>
    rcases ord_cases (E := E) e ok with ⟨i, x, _, c⟩ | ⟨i, y, a, c⟩
    · rw [rid_in c]; trivial
    · rw [rid_out c]; split; exacts [g, ⟨g, a⟩]
theorem Link.ins (l : Link P E R s π h) (k : RecOk P R sh o) {p : Nat} {e} (m : h.plans[p]? = some e) :
    e.q.ins = (R.ins s p).map (fun y => (y.2.1, y.2.2.get P E h)) ∧
    ∀ y ∈ R.ins s p, y.1 = e.a ∧ (R.note s y.2.2).isSome := by
  obtain ⟨x, hx⟩ := l.ex' m
  obtain ⟨a, q, -⟩ := l.ent p x e hx m
  simp only [Rec.ins, hx, Option.map_some, Option.getD_some, List.map_map, List.forall_mem_map]
  exact ⟨by rw [q]; rfl, fun y hy => ⟨a.symm, k.names x (List.mem_of_getElem? hx) s y hy⟩⟩
/-- a nullifier among the nodes of a release is one of an input -/
theorem Link.rid_nf (l : Link P E R s π h) (k : RecOk P R sh o) {p : Nat} {e} (m : h.plans[p]? = some e)
    {ep fee} {κ : Key} (ok : κ.Ok P e.q.n) (t : (rid E e ep fee κ).tag = .nf) : ∃ y ∈ R.ins s p, ∃ b : Bool,
      rid E e ep fee κ = nid P E h y (ep + b.toNat) := by
  cases κ with
  | A => cases t
  | cms => cases t
  | tg pl b =>
    rcases ord_cases (E := E) e ok with ⟨i, x, a, c⟩ | ⟨i, y, a, c⟩
    · have := List.mem_of_getElem? a; rw [(l.ins k m).1] at this
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 this
      exact ⟨y, hy, b, by rw [rid_in c, nid, ((l.ins k m).2 y hy).1]⟩
    · rw [rid_out c] at t; split at t <;> cases t
theorem Link.rel (l : Link P E R s π h) (k : RecOk P R sh o) {r} (hr : r ∈ R.rels) :
    ∃ e, h.plans[r.1]? = some e ∧ r.2.eff.n = e.q.n ∧ N1 P r.2 ∧ r.2.fee ≤ e.q.w := by
  obtain ⟨x, hx, a, b, c⟩ := k.rel r hr
  obtain ⟨e, m⟩ := l.ex hx
  have q := (l.ent _ x e hx m).2.1
  refine ⟨e, m, ?_, b, by rw [q]; exact a s⟩
  rw [q, get_n, c, (k.shape x (List.mem_of_getElem? hx) s).2.1]
theorem word_mem {Y : Form} {v} (m : v ∈ Y.shows ++ [Y.cms]) :
    ∃ k : Key, k.Ok P Y.pairs.length ∧ (∀ j, k ≠ .A j) ∧ word Y k = v := by
  rcases List.mem_append.1 m with m | m
  · obtain ⟨p, hp, m⟩ := List.mem_flatMap.1 m
    obtain ⟨i, lt, rfl⟩ := List.mem_iff_getElem.1 hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · exact ⟨.tg i false, lt, nofun, by simp [word, List.getD, lt]⟩
    · exact ⟨.tg i true, lt, nofun, by simp [word, List.getD, lt]⟩
  · exact ⟨.cms, trivial, nofun, (List.mem_singleton.1 m).symm⟩
theorem Link.terms (l : Link P E R s π h) {p : Nat} {e fee} (m : h.plans[p]? = some e) (le : fee ≤ e.q.w) :
    R.terms s p fee = R.makes s p fee :=
  if_pos fun x hx => by have := (l.ent p x e hx m).2.1; rw [this] at le; exact le
theorem Val.mem {x v} (a : Val P E ω D ans x v) (t : x.tag ≠ .cm ∨ v ∉ ans) : (x, v) ∈ D := by
  rcases a with a | ⟨b, -, _, _, _, _, _, _, _, rfl, -⟩
  · exact a
  · simp [Id.tag, b] at t

variable {B : Box} {pl} {σ : Hid (Hon U T) (Id U)}
theorem Inv.rd (I : Inv P ET ω R B pl σ) (hP : P.Ok) (k : RecOk P R sh o) (F : σ.Fix ω tt n) :
    Rd P S rs ω R sh o σ.s σ.π σ.h σ.D σ.ans n := ⟨hP, I.link, k, I.know, mkCtx I.know.msk I.wf F⟩
set_option quotPrecheck false in
local notation "RD" => Rd P S rs ω R sh o σ.s σ.π σ.h σ.D σ.ans n
theorem Inv.relw (I : Inv P ET ω R B pl σ) (X : RD) {r e} {k : Key} (hr : r ∈ R.rels)
    (m : σ.h.plans[r.1]? = some e) (ok : k.Ok P e.q.n) : n (tt (rid ET e r.2.e r.2.fee k)) = .w (word r.2 k) :=
  X.C.valw (rid_wf (List.mem_of_getElem? m) ok) (I.rel r hr e m k ok)
/-- Mined and walked, with open values read as answers of H -/
def Min (P : Params) (E : Env U T) (R : Rec U) (B : Box) (σ : Hid (Hon U T) (Id U)) (n : T → T) (ch : Chain) : Prop :=
  (∀ x ∈ forms ch, (x.2.pairs = [] ∧ ∃ i ∈ B.v, i.prev = x.2.cms) ∨ (x.2.pairs ≠ [] ∧ R.Released x.2) ∨
    ∀ v ∈ x.2.shows ++ [x.2.cms], R.Shown v → v ∈ σ.ans) ∧ ∀ b ∈ ch, ∀ r ∈ R.held b, Sem P E σ n r
theorem held_sub {b r} (h : r ∈ R.held b) : r ∈ R.visits b := by
  obtain ⟨Y, a, h⟩ := List.mem_flatMap.1 h
  obtain ⟨r', c, rfl⟩ := List.mem_map.1 h
  exact List.mem_flatMap.2 ⟨Y, a, List.mem_map_of_mem (List.mem_of_getLast? (Option.mem_toList.1 c))⟩
theorem held_ex {b Y} (hY : Y ∈ b) (ne : Y.pairs ≠ []) (h : R.Released Y) : ∃ p, (p, Y) ∈ R.held b := by
  obtain ⟨r, hr, t⟩ := h
  have := List.ne_nil_of_mem (List.mem_filter.2 ⟨hr, decide_eq_true t⟩ : r ∈ R.rels.filter fun r => R.tx r.2.eff = R.tx Y.eff)
  exact ⟨_, List.mem_flatMap.2 ⟨Y, List.mem_filter.2 ⟨hY, decide_eq_true ne⟩,
    List.mem_map_of_mem (Option.mem_toList.2 (List.getLast?_eq_some_getLast this))⟩⟩
theorem mem_visits {b r} : r ∈ R.visits b ↔
    r.2 ∈ b ∧ r.2.pairs ≠ [] ∧ ∃ r' ∈ R.rels, R.tx r'.2.eff = R.tx r.2.eff ∧ r'.1 = r.1 := by
  simp only [Rec.visits, List.mem_flatMap, List.mem_filter, List.mem_map, decide_eq_true_eq]
  exact ⟨fun ⟨Y, a, r', c, e⟩ => e ▸ ⟨a.1, a.2, r', c.1, c.2, rfl⟩,
    fun ⟨a, b, r', c, d, e⟩ => ⟨_, ⟨a, b⟩, r', ⟨c, d⟩, Prod.ext e rfl⟩⟩
theorem Inv.shown (I : Inv P ET ω R B pl σ) (X : RD) {v x} (d : (x, v) ∈ σ.D) (t : x.tag = .cm ∨ x.tag = .nf) :
    R.Shown v := by
  rcases I.src _ d with g | ⟨l, hl, -⟩ | ⟨r, hr, e, m, k, ok, g⟩ | ⟨op, -, e, -, g⟩
  · rcases t with t | t <;> simp [t] at g
  · exact .inl hl.2
  · obtain ⟨e', m', a, n1, -⟩ := X.l.rel X.k hr
    cases m.symm.trans m'
    have w : v = word r.2 k := by
      rcases I.rel r hr e m k ok with b | ⟨-, b, -⟩
      · exact X.C.val (g ▸ d) b
      · exact absurd (g ▸ d) (b v)
    refine .inr ⟨r, hr, w ▸ ?_⟩
    cases k with
    | A j => rw [show x = _ from g] at t; simp [rid, Id.tag] at t
    | cms => simp [word]
    | tg q b =>
      have lt : q < r.2.pairs.length := by rw [n1.2.2.1, a]; exact ok
      refine List.mem_append_left _ (List.mem_flatMap.2 ⟨_, List.getElem_mem lt, ?_⟩)
      cases b <;> simp [word, List.getD, lt]
  · rw [show x = _ from g] at t; cases h : op.at σ.s <;> simp [h, psId, Id.tag] at t
/-- a handle on a chain is a term of a plan whose tx the form has -/
theorem Inv.held (I : Inv P ET ω R B pl σ) (X : RD) {ch b Y v x} (M : Min P ET R B σ n ch) (hb : b ∈ ch) (hY : Y ∈ b)
    (m : v ∈ Y.shows ++ [Y.cms]) (d : (x, v) ∈ σ.D) (o : ¬ Opened n (tt x)) (tg : x.tag = .cm ∨ x.tag = .nf) : ∃ r ∈ R.held b, ∃ e,
      σ.h.plans[r.1]? = some e ∧ r.2.fee ≤ e.q.w ∧ ∃ k : Key, k.Ok P e.q.n ∧ Eqv n (rid ET e r.2.e r.2.fee k) x := by
  obtain ⟨ht, hb'⟩ := List.mem_iff_getElem?.1 hb
  rcases M.1 (ht, Y) (mem_forms.2 ⟨b, hb', hY⟩) with ⟨mt, i, hi, ie⟩ | ⟨ne, rl⟩ | H
  · have mt : Y.pairs = [] := mt
    obtain rfl : v = i.prev := by rw [ie]; simpa [Form.shows, mt] using m
    rcases I.box i hi with ⟨r, hr, j, hj, e⟩ | g
    · obtain ⟨en, me, a, n1, -⟩ := X.l.rel X.k hr
      have lt : (j + r.2.eff.c - 1) % r.2.eff.c < r.2.eff.c := Nat.mod_lt _ (by omega)
      have := (I.rel r hr en me (.A _) (by rwa [n1.2.2.2.1, a] at lt)).mem (.inl (by simp [rid, Id.tag]))
      rw [← a, ← n1.2.2.2.1] at this
      rw [e] at d
      rw [X.C.uniq d this] at tg; simp [rid, Id.tag] at tg
    · exact (X.C.not_ans d o (g _ (.head _))).elim
  · obtain ⟨p, hm⟩ := held_ex hY ne rl
    obtain ⟨e, he, a, le, w⟩ := M.2 b hb _ hm
    obtain ⟨k, ok, na, rfl⟩ := word_mem (P := P) m
    obtain ⟨z, dz, q⟩ := (w k (a ▸ ok) na).2.resolve_left fun c => X.C.not_ans d o (.tail _ c)
    exact ⟨_, hm, e, he, le, k, a ▸ ok, X.C.uniq dz d ▸ q⟩
  · exact (X.C.not_ans d o (.tail _ (H v m (I.shown X d tg)))).elim
theorem Inv.spent (I : Inv P ET ω R B pl σ) (X : RD) {ch b Y v x f} (M : Min P ET R B σ n ch) (hb : b ∈ ch) (hY : Y ∈ b)
    (m : v ∈ Y.shows) (vx : (R.note σ.s x.2.2).isSome) (e : n (tt (nid P ET σ.h x f)) = .w v) :
    ∃ r ∈ R.held b, ∃ y ∈ R.ins σ.s r.1, R.key σ.s y.1 y.2.1 y.2.2 = R.key σ.s x.1 x.2.1 x.2.2 := by
  obtain ⟨z, d, q⟩ := X.C.entry (x := nid P ET σ.h x f) trivial (X.C.closed (by simp [nid, Id.tag])) e
  have t : z.tag = .nf := by rcases q with rfl | ⟨_, _, _, _, _, _, _, -, rfl, -⟩ <;> rfl
  obtain ⟨r, hr, en, me, -, k, ok, q'⟩ := I.held X M hb hY (List.mem_append_left _ m) d (X.C.closed (by simp [t])) (.inr t)
  obtain ⟨y, hy, b, g⟩ := X.l.rid_nf (ep := r.2.e) (fee := r.2.fee) X.k me ok (by
    rcases q' with q' | ⟨_, _, _, _, _, _, _, q', -⟩ <;> rw [q']; exacts [t, rfl])
  rw [g] at q'
  exact ⟨r, hr, y, hy, ((X.nid ((X.l.ins X.k me).2 y hy).2 vx).1 (X.C.same trivial trivial
    ((X.C.of_eqv q').trans' (X.C.of_eqv q).symm'))).1⟩
theorem Inv.spent' (I : Inv P ET ω R B pl σ) (X : RD) {r x y} (M : Sem P ET σ n r) (hy : y ∈ R.ins σ.s r.1)
    (vx : (R.note σ.s x.2.2).isSome) (e : R.key σ.s y.1 y.2.1 y.2.2 = R.key σ.s x.1 x.2.1 x.2.2) :
    ∃ p ∈ r.2.pairs, n (tt (nid P ET σ.h x r.2.e)) = .w p.1 := by
  obtain ⟨en, me, d, -, w⟩ := M
  obtain ⟨i1, i2⟩ := X.l.ins X.k me
  obtain ⟨pl, i, g⟩ := ord_in (E := ET) (e := en) (x := (y.2.1, y.2.2.get P ET σ.h)) (i1 ▸ List.mem_map_of_mem hy)
  have lt : pl < r.2.pairs.length := d ▸ ord_lt g
  have := (w (.tg pl false) (ord_lt g) nofun).1
  rw [rid_in g, ← (i2 y hy).1] at this
  refine ⟨r.2.pairs[pl], List.getElem_mem lt, ?_⟩
  rw [X.C.F.congr (X.C.of_eqv ((X.nid vx (i2 y hy).2).2 ⟨e.symm, rfl⟩))]
  simpa [word, List.getD, lt, nid] using this
end PrunedLedger
