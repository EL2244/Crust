import PrunedLedger.HidingMoves
import Ledger.LeakOffBadTerms
import Ledger.RingLemmas
/-! The order of a plan as perm, and the ring step of the lemma that a handle on a chain sits in a release. -/
namespace PrunedLedger
open Hide
section
variable {W : Type} [NatCast W] {H : Hash W} {K : Keys W} {q : Req W} {z : W} {dec : W → Nat} {c : List Nat}
theorem ins_map {α β} (r : α → α → Prop) (s : β → β → Prop) [DecidableRel r] [DecidableRel s] (f : α → β) (a) :
    ∀ l : List α, (∀ b ∈ l, r a b ↔ s (f a) (f b)) → (l.orderedInsert r a).map f = (l.map f).orderedInsert s (f a)
  | [], _ => rfl
  | b :: l, h => by
    have := ins_map r s f a l fun x hx => h x (by simp [hx])
    by_cases e : r a b <;> simp [List.orderedInsert, e, ← h b (by simp), this]
theorem sort_map {α β} (r : α → α → Prop) (s : β → β → Prop) [DecidableRel r] [DecidableRel s] (f : α → β) :
    ∀ l : List α, (∀ a ∈ l, ∀ b ∈ l, r a b ↔ s (f a) (f b)) →
      (l.insertionSort r).map f = (l.map f).insertionSort s
  | [], _ => rfl
  | a :: l, h => by
    rw [List.insertionSort_cons, List.map_cons, List.insertionSort_cons, ins_map r s f,
      sort_map r s f l fun x hx y hy => h x (by simp [hx]) y (by simp [hy])]
    intro b hb; exact h a (by simp) b (by simp at hb; simp [hb])
/-- the actions of the request, inputs first -/
abbrev Req.acts (q : Req W) : List ((Nat × Note W) ⊕ (W × Nat)) := q.ins.map Sum.inl ++ q.outs.map Sum.inr
theorem mem_order {x} : x ∈ order H K q z dec ↔ q.acts[x.2]? = some x.1 := by
  rw [order, List.mem_insertionSort, List.mem_zipIdx_iff_getElem?]
theorem order_eq (hl : c.length = q.n) (hd : ∀ i < q.n, dec (coin H K q z 0 i) = c.getD i 0) :
    (order H K q z dec).map (·.2) = perm c := by
  have l : q.acts.length = q.n := by simp [Req.n]
  rw [order, sort_map _ (fun i j => c.getD i 0 ≤ c.getD j 0), perm, hl, ← l]
  · congr 1; simp [List.range_eq_range']
  · intro a ha b hb
    rw [hd _ (l ▸ (List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 ha)).1),
      hd _ (l ▸ (List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hb)).1)]
theorem order_get (hl : c.length = q.n) (hd : ∀ i < q.n, dec (coin H K q z 0 i) = c.getD i 0) (pl : Nat) :
    (order H K q z dec)[pl]? = (perm c)[pl]?.bind fun i => q.acts[i]?.map (·, i) := by
  rw [← order_eq hl hd, List.getElem?_map]
  cases e : (order H K q z dec)[pl]? with
  | none => rfl
  | some x => simp [mem_order.1 (List.mem_of_getElem? e)]
end

variable {P : Params}
/-- the words of an instance that V computes: descriptors, pairs, cm* -/
def Inst.outs (x : Inst) : List Nat :=
  x.prev :: x.A :: x.pairs.flatMap (fun p => [p.1, p.2]) ++ (x.last.map (·.2)).toList
/-- releases (plan, form, anchor), handles Hd, and the records of the box -/
structure Rels (P : Params) (rs : List (Nat × Form × Nat)) (Hd : Nat → Prop) (v : List Inst) : Prop where
  n1 : ∀ r ∈ rs, N1 P r.2.1
  det : ∀ r ∈ rs, ∀ r' ∈ rs, ∀ j < r.2.1.eff.c, ∀ j' < r'.2.1.eff.c,
    r.2.1.eff.a j = r'.2.1.eff.a j' → r.1 = r'.1 ∧ j = j'
  same : ∀ r ∈ rs, ∀ r' ∈ rs, r.1 = r'.1 → r.2.1.eff = r'.2.1.eff ∧ (r.2.1.e = r'.2.1.e → r.2.1.pairs = r'.2.1.pairs)
  hd : ∀ r ∈ rs, ∀ j < r.2.1.eff.c, Hd (r.2.1.eff.a j)
  box : ∀ x ∈ v, (∃ r ∈ rs, ∃ j < r.2.1.eff.c, x = r.2.1.inst P r.2.2 j) ∨ ∀ w ∈ x.outs, ¬ Hd w
/-- Y has the words of the release r -/
def Holds (Y : Form) (an : Nat) (r : Nat × Form × Nat) : Prop :=
  Y.eff.A = r.2.1.eff.A ∧ Y.pairs = r.2.1.pairs ∧ Y.e = r.2.1.e ∧ Y.fee = r.2.1.fee ∧ Y.cms = r.2.1.cms ∧
  an = r.2.2 ∧ Y.eff.n = r.2.1.eff.n ∧ Y.eff.vb = r.2.1.eff.vb ∧ Y.eff.id = r.2.1.eff.id
theorem pred_mod' {j c : Nat} (h : j < c) : (j + c - 1) % c = if j = 0 then c - 1 else j - 1 := by
  split
  · subst j; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  · rw [show j + c - 1 = j - 1 + c by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
theorem ring_step (hP : P.Ok) {rs Hd v} (R : Rels P rs Hd v) {Y : Form} {an} (n1 : N1 P Y)
    (hv : ∀ j < Y.eff.c, Y.inst P an j ∈ v) (h : ∃ w ∈ Y.eff.A ++ Y.shows ++ [Y.cms], Hd w) :
    ∃ r ∈ rs, Holds Y an r := by
  have hc := n1.c_pos hP
  let Rel := fun j => ∃ r ∈ rs, ∃ i < r.2.1.eff.c, Y.inst P an j = r.2.1.inst P r.2.2 i
  have of : ∀ j < Y.eff.c, ∀ w ∈ (Y.inst P an j).outs, Hd w → Rel j := fun j hj w m d =>
    (R.box _ (hv j hj)).resolve_right fun n => n w m d
  have start : ∃ j < Y.eff.c, Rel j := by
    obtain ⟨w, m, d⟩ := h
    simp only [List.mem_append, List.mem_singleton] at m
    rcases m with (m | m) | rfl
    · obtain ⟨j, hj, e⟩ := Eff.mem_A.1 m; exact ⟨j, hj, of j hj w (by simp [Inst.outs, Form.inst, e]) d⟩
    · obtain ⟨p, m, e⟩ := List.mem_flatMap.1 m
      rw [← chunks_eq (n1.le_cC hP)] at m
      obtain ⟨j, hj, m⟩ := List.mem_flatMap.1 m
      have hj := List.mem_range.1 hj
      exact ⟨j, hj, of j hj w (List.mem_append_left _ (.tail _ (.tail _ (List.mem_flatMap.2 ⟨p, m, e⟩)))) d⟩
    · exact ⟨Y.eff.c - 1, by omega, of _ (by omega) _
        (by simp [Inst.outs, Form.inst, show Y.eff.c - 1 + 1 = Y.eff.c by omega]) d⟩
  have back : ∀ j < Y.eff.c, Rel j → Rel ((j + Y.eff.c - 1) % Y.eff.c) := by
    rintro j hj ⟨r, m, i, hi, e⟩
    refine of _ (Nat.mod_lt _ hc) _ (.tail _ (.head _)) ?_
    exact (congrArg Inst.prev e ▸ R.hd r m _ (Nat.mod_lt _ (by omega)) : Hd (Y.inst P an j).prev)
  have down : ∀ k j, j + k < Y.eff.c → Rel (j + k) → Rel j := by
    intro k; induction k with
    | zero => exact fun _ _ h => h
    | succ k ih =>
      intro j l h; have := back _ l h
      rw [pred_mod' l, if_neg (by omega)] at this; exact ih j (by omega) this
  have all : ∀ j < Y.eff.c, Rel j := by
    obtain ⟨j, hj, h⟩ := start
    have z := back 0 hc (down j 0 (by omega) (by simpa))
    rw [pred_mod' hc, if_pos rfl] at z
    intro j hj; exact down (Y.eff.c - 1 - j) j (by omega) (by rwa [show j + (Y.eff.c - 1 - j) = Y.eff.c - 1 by omega])
  have fst : ∀ {j i} {r : Nat × Form × Nat}, Y.inst P an j = r.2.1.inst P r.2.2 i → (j = 0 ↔ i = 0) := by
    intro j i r e; have := congrArg (·.first.isSome) e
    by_cases a : j = 0 <;> by_cases b : i = 0 <;> simp_all [Form.inst]
  obtain ⟨r0, m0, i0, h0, e0⟩ := all 0 hc
  have up : ∀ j < Y.eff.c, ∃ r ∈ rs, r.1 = r0.1 ∧ j < r.2.1.eff.c ∧ Y.inst P an j = r.2.1.inst P r.2.2 j := by
    intro j; induction j with
    | zero => intro _; have := (fst e0).1 rfl; subst this; exact ⟨r0, m0, rfl, h0, e0⟩
    | succ j ih =>
      intro hj
      obtain ⟨r, m, p, l, e⟩ := ih (by omega)
      obtain ⟨r', m', i, hi, e'⟩ := all _ hj
      have i0 : i ≠ 0 := fun z => by have := (fst e').2 z; omega
      have a := congrArg Inst.A e; have b := congrArg Inst.prev e'
      simp only [Form.inst, pred_mod' hj, pred_mod' hi, if_neg i0, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel] at a b
      obtain ⟨q, t⟩ := R.det r m r' m' j l (i - 1) (by omega) (a.symm.trans b)
      have : i = j + 1 := by omega
      subst this; exact ⟨r', m', q ▸ p, hi, e'⟩
  obtain ⟨r, m, p, l, e⟩ := up (Y.eff.c - 1) (by omega)
  have la := congrArg Inst.last e
  simp only [Form.inst, show Y.eff.c - 1 + 1 = Y.eff.c by omega, if_true] at la
  have cc : Y.eff.c = r.2.1.eff.c := by by_contra n; simp [n] at la
  simp only [if_pos cc, Option.some.injEq, Prod.mk.injEq] at la
  have ee : Y.e = r.2.1.e := congrArg Inst.e e
  have cell : ∀ j < Y.eff.c, Y.eff.a j = r.2.1.eff.a j ∧ chunk P Y.pairs j = chunk P r.2.1.pairs j ∧
      (j = 0 → Y.eff.vb = r.2.1.eff.vb) := by
    intro j hj
    obtain ⟨r', m', p', _, e'⟩ := up j hj
    obtain ⟨a, b⟩ := R.same r' m' r m (p'.trans p.symm)
    rw [← a, ← b ((congrArg Inst.e e').symm.trans ee)]
    exact ⟨congrArg Inst.A e', congrArg Inst.pairs e', fun z => by simpa [Form.inst, z] using congrArg Inst.first e'⟩
  have pp : Y.pairs = r.2.1.pairs := by
    rw [← chunks_eq (n1.le_cC hP), ← chunks_eq ((R.n1 r m).le_cC hP), ← cc]
    exact List.flatMap_congr fun j hj => (cell j (List.mem_range.1 hj)).2.1
  refine ⟨r, m, ?_, pp, ee, la.1, la.2, congrArg Inst.an e, by rw [← n1.2.2.1, pp, (R.n1 r m).2.2.1],
    (cell 0 hc).2.2 rfl, congrArg Inst.id e⟩
  apply List.ext_getElem cc; intro j h1 h2
  simpa [Eff.a, List.getD, h1, h2] using (cell j h1).1
/-- with the records of S, also tx; tx p is the word recorded for plan p -/
theorem ring_tx (hP : P.Ok) {rs Hd v} (R : Rels P rs Hd v) {s : List (Nat × Nat × Nat)} {tx : Nat → Nat}
    (hs : ∀ x ∈ s, (∃ r ∈ rs, ∃ j < r.2.1.eff.c, x = (r.2.1.eff.a j, j, tx r.1)) ∨ ¬ Hd x.1)
    {Y : Form} {an t r} (m : r ∈ rs) (h : Holds Y an r) (h0 : (Y.eff.a 0, 0, t) ∈ s) : t = tx r.1 := by
  have hc := (R.n1 r m).c_pos hP
  have e : Y.eff.a 0 = r.2.1.eff.a 0 := by simp only [Eff.a, h.1]
  obtain ⟨r', m', j, hj, e'⟩ := (hs _ h0).resolve_right fun n => n (e ▸ R.hd r m 0 hc)
  simp only [Prod.mk.injEq] at e'
  rw [e'.2.2, (R.det r m r' m' 0 hc j hj (e.symm.trans e'.1)).1]
end PrunedLedger
