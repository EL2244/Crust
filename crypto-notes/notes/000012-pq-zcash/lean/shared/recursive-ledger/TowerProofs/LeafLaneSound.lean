import TowerProofs.LeafLaneSlots
import TowerProofs.ValidatorSoundLemmas
import TowerProofs.ValidatorSoundness
/-! The slot form of a leaf lane implies the rows of its program file. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace TowerProofs.SlotProgramsModel
open TowerProofs.Rows Finset
theorem apl_sum (m) (x : Q) : ∀ n, Q.apl m x n = ∑ i ∈ range n, if x.bit i then m i else 0
  | 0 => rfl
  | n + 1 => by rw [Q.apl, sum_range_succ, apl_sum m x n]; split <;> simp
theorem apl_sq (m) (x : Q) : ∀ n, Q.apl (fun i => m i * m i) x n = Q.apl m x n * Q.apl m x n
  | 0 => (mul_zero _).symm
  | n + 1 => by rw [Q.apl, Q.apl, apl_sq m x n]; split; grind; rfl
theorem bit_q2 (a b : TowerField.K) (i) : (q2 a b).bit i = if i < 64 then a.getLsbD i else b.getLsbD (i - 64) := BitVec.getLsbD_append
theorem q2_add (a b c d : TowerField.K) : q2 a b + q2 c d = q2 (a ^^^ c) (b ^^^ d) := BitVec.eq_of_getLsbD_eq fun i _ => by
  show Q.bit _ i = Q.bit _ i; simp only [Q.bit_add, bit_q2, BitVec.getLsbD_xor]; split <;> rfl
structure Good (L : LP) (VT : Array (Array Q)) (ε : TowerField.K → Q) : Prop where
  add : ∀ a b, ε (a ^^^ b) = ε a + ε b
  mul : ∀ a b, ε (TowerField.kmul a b) = ε a * ε b
  one : ε 1#64 = 1
  lo : L.lo < 4096 ∧ ∀ a b, ap VT L.lo (q2 a b) = ε a
  hi : L.hi < 4096 ∧ ∀ a b, ap VT L.hi (q2 a b) = ε b
  bit : ∀ j < 128, L.bit j < 4096 ∧ ∀ x, ap VT (L.bit j) x = if x.bit j then 1 else 0
  fr : ∀ v < 4096, L.fr v < 4096 ∧ ∀ x, ap VT (L.fr v) x = ap VT v x * ap VT v x
theorem good {L : LP} {VT} (h : L.ok VT = true) : Good L VT (emb VT L.lo) := by
  simp only [LP.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := h
  have p : ∀ i < 64, im VT L.lo i = im VT L.lo 1 ^ i := fun i => by
    induction i with
    | zero => exact fun _ => a.1.trans (pow_zero _).symm
    | succ i ih => exact fun h => by rw [b i (by omega), ih (by omega), pow_succ']
  have lo : ∀ u v, ap VT L.lo (q2 u v) = TowerField.io (im VT L.lo 1) u := fun u v => by
    refine (apl_sum (im VT L.lo) _ (64 + 64)).trans ?_
    rw [sum_range_add, sum_eq_zero (s := range 64) (f := fun i => if (q2 u v).bit (64 + i) then im VT L.lo (64 + i) else 0) fun i m => by simp [(c i (mem_range.1 m)).1], add_zero]
    exact sum_congr rfl fun i m => by rw [bit_q2, if_pos (mem_range.1 m), p i (mem_range.1 m)]
  have hx : im VT L.lo 1 ^ 64 = im VT L.lo 1 ^ 4 + im VT L.lo 1 ^ 3 + im VT L.lo 1 + 1 := by rw [pow_succ' _ 63, ← p 63, ← p 4, ← p 3, a.2.1] <;> omega
  have t : (2 : Q) = 0 := CharTwo.two_eq_zero
  refine ⟨fun u v => by simp only [emb, lo, TowerField.io_xor _ t], fun u v => by simp only [emb, lo, TowerField.io_mul _ t hx], by simp only [emb, lo, TowerField.io_one], ⟨a.2.2.1, fun u v => by simp only [emb, lo]⟩,
    ⟨a.2.2.2, fun u v => ?_⟩, fun j hj => ⟨(d j hj).1, fun x => ?_⟩, fun v hv => ⟨(e v hv).1, fun x => (Q.apl_congr x _ (e v hv).2).trans (apl_sq ..)⟩⟩
  · refine (apl_sum (im VT L.hi) _ (64 + 64)).trans ?_
    rw [emb, lo, sum_range_add, sum_eq_zero fun i m => by simp [(c i (mem_range.1 m)).2.1], zero_add]
    exact sum_congr rfl fun i m => by rw [bit_q2, if_neg (show ¬ 64 + i < 64 by omega), (c i (mem_range.1 m)).2.2, p i (mem_range.1 m), Nat.add_sub_cancel_left]
  · refine (Q.apl_congr x _ (d j hj).2).trans ((apl_sum ..).trans ?_)
    rw [sum_eq_single j (fun i _ n => by simp [n]) fun n => absurd (mem_range.2 hj) n, if_pos rfl]
variable {L : LP} {VT : Array (Array Q)} {ε : TowerField.K → Q} {w : Nat → Q}
theorem Good.zero (g : Good L VT ε) : ε 0#64 = 0 := by have := g.add 0#64 0#64; rw [BitVec.xor_self] at this; grind
theorem Good.inj (g : Good L VT ε) {a} (h : ε a = 0) : a = 0 := by
  by_contra n
  haveI : Finite TowerField.K := Finite.of_injective BitVec.toFin fun _ _ => BitVec.eq_of_toFin_eq
  obtain ⟨b, e⟩ := Finite.surjective_of_injective (f := TowerField.kmul a) (fun x y e => by
    rw [← BitVec.xor_eq_zero_iff, ← TowerField.kmul_xor, TowerField.kmul_eq_zero] at e; exact BitVec.xor_eq_zero_iff.1 (e.resolve_left n)) 1#64
  have := g.mul a b; rw [e, h, zero_mul, g.one] at this; exact one_ne_zero this
theorem v_add (a b : Row) : (a.add b).v w = a.v w + b.v w := by
  obtain ⟨p, c⟩ := a
  induction p with
  | nil => simp only [Row.add, Row.v, ev_append, dotV_add, List.nil_append, List.map_nil, dotV]
  | cons x p ih => simp only [Row.add, Row.v, List.cons_append, List.map_cons, dotV] at ih ⊢; rw [ih, add_assoc]
theorem v_tidy (r : Row) : (tidy r).v w = r.v w := by
  obtain ⟨p, c⟩ := r
  induction p with
  | nil => exact ev_nf c
  | cons x p ih =>
    simp only [tidy, Row.v, List.filter_cons, List.map_cons, dotV] at ih ⊢; split
    · rw [List.map_cons, dotV, ih]
    · next h => rw [ih]; by_cases a : x.1 = [] <;> simp_all [ev]
theorem v_scale (k) (a : Row) : Row.v w ⟨a.ps.map fun p => (scale k p.1, p.2), scale k a.c⟩ = k * a.v w := by
  obtain ⟨p, c⟩ := a
  induction p with
  | nil => exact ev_scale k c
  | cons x p ih => simp only [Row.v, List.map_cons, dotV, Prod.map, ev_scale] at ih ⊢; rw [ih]; ring
theorem hloc_pl (C a) : ¬ hloc C a % 4096 < 20 ∧ hloc C a % 4096 < 52 := by
  unfold hloc
  have : a % 32 / 2 < 16 := by omega
  have : a / 2048 % 2 < 2 := by omega
  generalize a % 32 / 2 = x at *; generalize a / 2048 % 2 = y at *; generalize (C + a / 4096) * 64 + a / 32 % 64 = z; omega
section
variable (g : Good L VT ε) (h0 : ∀ x, ap VT 0 x = x)
include h0 in
theorem vw_ap (v x) : vw VT v x = ap VT v x := by
  unfold vw; split
  · next c => rw [c, h0]
  · rfl
include g h0
theorem sq_ok : ∀ l, ev (atom VT w) (sqF L l) = ev (atom VT w) l * ev (atom VT w) l
  | [] => (mul_zero _).symm
  | e :: l => by
    have : atom VT w (if e.1 = 0 then 0 else (e.1 - 1) / 4096 * 4096 + L.fr ((e.1 - 1) % 4096) + 1) = atom VT w e.1 * atom VT w e.1 := by
      split
      · next c => rw [c]; exact (one_mul _).symm
      · next c =>
        have := g.fr ((e.1 - 1) % 4096) (by omega)
        rw [atom, atom, if_neg c, if_neg (by omega), vw_ap h0, vw_ap h0, ← this.2]; have := this.1; congr 1
        · omega
        · congr 1; omega
    rw [sqF, List.map_cons, ev, ← sqF, sq_ok l, this, ev]; grind
theorem loc_ok (W : Client) {pq pub} (hp : ∀ i, pq (1 + i) = ε (pub i)) (q r) (e : locF L q = some r) : r.v (atom VT (wd W pq)) = ε (rd (rdw (toBin L.C W) pub) q) := by
  obtain ⟨ty, bt, a, b⟩ := q
  simp only [locF] at e; split at e
  · next c =>
    cases e; obtain ⟨rfl, rfl, c⟩ := c
    show ev _ _ = _
    rw [ev_pl]; simp only [wd, show (L.o * 4096 + 52 + (1 + a)) % 4096 = 52 + (1 + a) by omega]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left, hp]; rfl
  · split at e
    · next c =>
      cases e
      have k : ∀ j < 10, ev (atom VT (wd W pq)) (cw a j) = q2 (word (W.cal a) (2 * j)) (word (W.cal a) (2 * j + 1)) := fun j _ => by
        rw [cw, ev_pl]; simp only [wd]; rw [if_pos (by omega)]; congr 2 <;> first | omega | (congr 1; omega)
      obtain ⟨x, y, e, u⟩ : ∃ x y, ev (atom VT (wd W pq)) (wform L.C ty a b) = q2 x y ∧ rdw (toBin L.C W) pub ty a b = if (if ty = 3 then a % 2 else b % 2) = 0 then x else y := by
        obtain rfl | rfl | rfl | rfl : ty = 0 ∨ ty = 1 ∨ ty = 2 ∨ ty = 3 := by omega
        · refine ⟨_, _, k _ (by split <;> omega), ?_⟩
          simp only [rdw, slot, toBin, if_true, ← apply_ite (word (W.cal a)), Nat.reduceEqDiff, if_false]; congr 1; split <;> split <;> omega
        · refine ⟨_, _, (ev_append ..).trans (by rw [k _ (by omega), k _ (by omega), q2_add]), ?_⟩
          simp only [rdw, toBin, Nat.reduceEqDiff, if_true, if_false]; split <;> congr 2 <;> omega
        · refine ⟨_, _, (ev_append ..).trans (by rw [k _ (by omega), k _ (by omega), q2_add]), ?_⟩
          simp only [rdw, toBin, Nat.reduceEqDiff, if_true, if_false]; split <;> congr 2 <;> omega
        · refine ⟨_, _, (ev_pl _).trans (by simp only [wd]; rw [if_neg (hloc_pl _ _).1, if_pos (hloc_pl _ _).2]), ?_⟩
          simp only [rdw, toBin, Nat.reduceEqDiff, if_true, if_false]; split
          · next c => simp only [c, Nat.mul_zero, Nat.zero_add]
          · rw [show a % 2 = 1 by omega]
      have pn : plain (wform L.C ty a b) = true := by simp only [wform]; split_ifs <;> simp [plain, cw, pl]
      generalize hh : (if ty = 3 then a % 2 else b % 2) = h at u
      have : h < 2 := by rw [← hh]; split <;> omega
      show ev _ (vl _ _) = _
      rw [vl, view_ok _ _ _ (.inr ⟨by split_ifs; exacts [g.lo.1, g.hi.1, (g.bit _ (by omega)).1], pn⟩), one_mul, vw_ap h0, e, rd]; simp only [u]
      split_ifs with c1 c2 c2
      exacts [g.lo.2 .., g.hi.2 .., by rw [(g.bit _ (by omega)).2, bit_q2, if_pos (show 64 * h + (bt - 1) < 64 by omega), c2, bitK, apply_ite ε, g.one, g.zero]; simp,
        by rw [(g.bit _ (by omega)).2, bit_q2, if_neg (show ¬ 64 * h + (bt - 1) < 64 by omega), bitK, apply_ite ε, g.one, g.zero, show 64 * h + (bt - 1) - 64 = bt - 1 by omega]]
    · cases e
variable {X : Nat → Option Row} {val : Nat → TowerField.K} (hX : ∀ v r, X v = some r → r.v (atom VT w) = ε (val v))
include hX
omit g h0 in
theorem li_ok {v l} (e : li X v = some l) : ev (atom VT w) l = ε (val v) := by
  simp only [li, Option.bind_eq_some_iff] at e
  obtain ⟨⟨p, c⟩, a, b⟩ := e
  split at b
  · next q => cases b; cases q; exact hX _ _ a
  · cases b
omit h0 in
theorem lin_ok (c) : ∀ ts r, linR L VT X c ts = some r → r.v (atom VT w) = ε (linv 1 val c ts)
  | [], r, e => by cases e; simp [Row.v, dotV, ev, atom, emb, g.lo.2, linv]
  | t :: l, r, e => by
    simp only [linR, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨a, x, s, y, e⟩ := e; cases e
    rw [v_add, v_scale, lin_ok c l s y, hX _ _ x, linv, g.add, g.mul, emb, g.lo.2]
def V (ε : TowerField.K → Q) (w : Nat → Q) (r : Row × Row × Row) (t : TowerField.T) : Prop := r.1.v w = ε t.c0 ∧ r.2.1.v w = ε t.c1 ∧ r.2.2.v w = ε t.c2
omit h0 in
theorem add3_ok {c r s t} (e : add3 X c r = some s) (h : V ε (atom VT w) r t) : V ε (atom VT w) s (TowerField.fadd (el val c) t) := by
  simp only [add3, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨a, x, b, y, c, z, e⟩ := e; cases e
  simp only [V, v_add, hX _ _ x, hX _ _ y, hX _ _ z, h.1, h.2.1, h.2.2, TowerField.fadd, el, g.add, and_self]
theorem term_ok (c) : ∀ ts r, termR L X ts = some r → V ε (atom VT w) r (TowerField.fadd (el val c) (terms val c ts))
  | [], r, e => by cases e; rw [terms, RowChecker.fadd_self]; exact ⟨g.zero.symm, g.zero.symm, g.zero.symm⟩
  | t :: l, r, e => by
    simp only [termR, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨s, y, _, a0, _, a1, _, a2, _, b0, _, b1, _, b2, e⟩ := e; cases e
    have := term_ok c l s y
    rw [terms]; simp only [V, TowerField.fadd, g.add] at this
    cases t.1 <;> simp only [V, v_add, this, Bool.false_eq_true, if_true, if_false] <;>
      simp only [Row.v, List.map_cons, List.map_nil, Prod.map, dotV, ev_append, sq_ok g h0, li_ok hX a0, li_ok hX a1, li_ok hX a2, li_ok hX b0, li_ok hX b1, li_ok hX b2,
        TowerField.fadd, TowerField.fmul, el, g.add, g.mul, ev] <;> refine ⟨?_, ?_, ?_⟩ <;> grind
theorem gate_ok {c ts r} (e : (termR L X ts).bind (add3 X c) = some r) : V ε (atom VT w) r (terms val c ts) := by
  obtain ⟨s, a, b⟩ := Option.bind_eq_some_iff.1 e
  have := add3_ok g hX b (term_ok g h0 hX c ts s a)
  simpa only [TowerField.fadd, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] using this
theorem def_ok (op) (d : ∀ e ∈ defs 1 val op, val e.1 = e.2) : ∀ e ∈ defR L VT X op, ∀ r, e.2 = some r → r.v (atom VT w) = ε (val e.1) := by
  unfold defR; split
  · simp only [defs, List.forall_mem_singleton, Option.map_eq_some_iff] at d ⊢
    rintro _ ⟨r, e, rfl⟩; rw [v_tidy, d, lin_ok g hX _ _ _ e]
  · next n _ _ o c ts =>
    simp only [defs, V3.l, BatchRelation.l, List.zip_cons_cons, List.zip_nil_right] at d
    cases q : (termR L X ts).bind (add3 X c) with
    | none => intro e m r s; have := List.mem_of_mem_take m; simp only [List.mem_cons, List.not_mem_nil, or_false] at this; rcases this with rfl | rfl | rfl <;> cases s
    | some r =>
      have := gate_ok g h0 hX q
      match n with
      | 0 | 1 | 2 | n + 3 => simp at d ⊢; try simp [v_tidy, d, this.1, this.2.1, this.2.2]
  · simp
end
theorem set_ok {p : Nat → Row → Prop} {X : Array (Option Row)} (h : ∀ v r, X.getD v none = some r → p v r) {x o} (e : ∀ r, o = some r → p x r) :
    ∀ v r, (X.setIfInBounds x o).getD v none = some r → p v r := fun v r => by
  have := h v r
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds] at this ⊢
  split
  · next q => subst q; split
              · exact e r
              · exact fun h => nomatch h
  · exact this
theorem link_q (g : Good L VT ε) (h0 : ∀ x, ap VT 0 x = x) (W : Client) {pq pub} (hp : ∀ i, pq (1 + i) = ε (pub i)) {X val} (hX : ∀ v r, X v = some r → r.v (atom VT (wd W pq)) = ε (val v)) (c mask) :
    ∀ l i row, (∀ q ∈ linkQ L X c mask l i, ∃ u, q = some u ∧ u.v (atom VT (wd W pq)) = 0) → ∀ x ∈ links val (rdw (toBin L.C W) pub 0 c) mask l i row, x.2 = 0
  | [], _, _, _ => fun _ m => nomatch m
  | v :: l, i, row, r => by
    rw [linkQ] at r; rw [links]; split
    · next a =>
      split
      · next b => rw [if_neg fun h => h.2 b] at r; exact link_q g h0 W hp hX c mask l _ _ r
      · next b =>
        rw [if_pos ⟨a, b⟩, List.forall_mem_cons] at r
        obtain ⟨u, e, z⟩ := r.1
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
        obtain ⟨x, p, y, q, e⟩ := e; cases e
        rw [v_add, hX _ _ p, loc_ok g h0 W hp _ _ q, ← g.add] at z
        exact List.forall_mem_cons.2 ⟨g.inj z, link_q g h0 W hp hX c mask l _ _ r.2⟩
    · next a => rw [if_neg fun h => a h.1] at r; exact link_q g h0 W hp hX c mask l _ _ r
theorem forms_ok (g : Good L VT ε) (h0 : ∀ x, ap VT 0 x = x) (W : Client) {pq pub} (hp : ∀ i, pq (1 + i) = ε (pub i)) {P : Rows.Prog} {val : Nat → TowerField.K} (z : val 0 = 0)
    (l : ∀ e ∈ P.loc, val e.1 = rd (rdw (toBin L.C W) pub) e.2) (d : ∀ op ∈ P.ops, ∀ e ∈ defs 1 val op, val e.1 = e.2) :
    ∀ v r, (forms L VT P).getD v none = some r → r.v (atom VT (wd W pq)) = ε (val v) := by
  let p : Array (Option Row) → Prop := fun X => ∀ v r, X.getD v none = some r → r.v (atom VT (wd W pq)) = ε (val v)
  refine foldl_inv p _ _ _ (foldl_inv p _ _ _ (set_ok (fun v r e => ?_) fun r e => ?_) fun X e m q => set_ok q fun r a => ?_) fun X op m q => foldl_inv p _ _ _ q fun Y e n u => set_ok u (def_ok g h0 q op (d op m) e n)
  · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at e; split at e <;> cases e
  · cases e; rw [z]; exact g.zero.symm
  · rw [l e m]; exact loc_ok g h0 W hp _ _ a
theorem row_q (g : Good L VT ε) (h0 : ∀ x, ap VT 0 x = x) (W : Client) {pq pub} (hp : ∀ i, pq (1 + i) = ε (pub i)) {X val} (hX : ∀ v r, X v = some r → r.v (atom VT (wd W pq)) = ε (val v)) (op)
    (r : ∀ q ∈ rowQ L X op, ∃ u, q = some u ∧ u.v (atom VT (wd W pq)) = 0) : ∀ x ∈ rows val (rdw (toBin L.C W) pub 0) op, x.2 = 0 := by
  cases op with
  | call c _ _ row mask ins => exact link_q g h0 W hp hX c mask ins 0 row r
  | gate k n row id o c ts =>
    match k with
    | 0 => simp [rows]
    | k + 1 =>
      simp only [rows, rowQ, BatchRelation.l, List.zip_cons_cons, List.zip_nil_right] at r ⊢
      cases q : ((termR L X ts).bind (add3 X c)).bind fun r => if k + 1 = 1 then add3 X o r else some r with
      | none => rw [q] at r; cases n; simp; simp at r
      | some u =>
        obtain ⟨t, a, b⟩ := Option.bind_eq_some_iff.1 q
        have : V ε (atom VT (wd W pq)) u (if k + 1 = 1 then TowerField.fadd (el val o) (terms val c ts) else terms val c ts) := by
          split at b
          · next e => rw [if_pos e]; exact add3_ok g hX b (gate_ok g h0 hX a)
          · next e => rw [if_neg e]; cases b; exact gate_ok g h0 hX a
        rw [q] at r
        generalize (if k + 1 = 1 then _ else _ : TowerField.T) = y at this ⊢
        match n with
        | 0 => simp
        | 1 => simp [this.1] at r ⊢; exact g.inj r
        | 2 => simp [this.1, this.2.1] at r ⊢; exact ⟨g.inj r.1, g.inj r.2⟩
        | n + 3 => simp [this.1, this.2.1, this.2.2] at r ⊢; exact ⟨g.inj r.1, g.inj r.2.1, g.inj r.2.2⟩
  | _ => simp [rows]
/-- Slot form => program file: rows, exports and constants. -/
theorem leaf_sound {P : Rows.Prog} {com G find} (h : leafChk L P com G find = true) (W : Client) (pq : Nat → Q) (pub : Nat → TowerField.K)
    (hp : ∀ i, pq (1 + i) = emb G.view L.lo (pub i)) (s : G.Sat (wd W pq)) :
    Glue1 P 1 (rdw (toBin L.C W) pub) ∧ (∀ x ∈ (P.xi.flatMap V3.l).zipIdx, G.fv (wd W pq) G.sx x.2 = emb G.view L.lo (P.val 1 (rdw (toBin L.C W) pub) x.1)) ∧
    ∀ c d, P.ct[c]? = some d → G.ct[ctq G.inb c]? = some d := by
  simp only [leafChk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨wp, wg⟩, g⟩, ct⟩, r⟩, x⟩ := h
  have g := good g
  have h0 : ∀ x, ap G.view 0 x = x := fun x => by
    simp only [Prog.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range] at wg; exact (Q.apl_congr x _ wg.1).trans (Q.apl_id x)
  obtain ⟨⟨z, l, d⟩, -⟩ := wf_spec wp 1 (rdw (toBin L.C W) pub)
  have hX := forms_ok g h0 W hp z l d
  have hR := tb_rows wg W pq s
  refine ⟨fun op m => row_q g h0 W hp hX op fun q n => ?_, fun y m => ?_, fun c d e => ?_⟩
  · have := r op m q n
    cases q with
    | none => cases this
    | some u => exact ⟨u, rfl, (nrm_val rfl _ _).symm.trans (hR _ (Array.mem_of_getElem? (of_decide_eq_true this)))⟩
  · obtain ⟨u, a, b⟩ := Option.map_eq_some_iff.1 (x y m)
    rw [← li_ok hX a, ← ev_nf u, b, ev_nf, fl_ok wg fun n e => by simp [wd, e]]
  · rw [ct.1, show ctq 6 c = c by unfold ctq; omega, ← Array.getElem?_toList]
    rw [← ct.2, List.getElem?_take] at e; split at e
    exacts [e, nomatch e]
#print axioms leaf_sound
end TowerProofs.SlotProgramsModel
