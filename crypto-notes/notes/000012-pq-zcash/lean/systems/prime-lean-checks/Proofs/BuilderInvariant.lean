import Proofs.BuilderAnchorChain
import Proofs.TreeGrowth
/-! What builders' objects mean, once their last anchor is on the chain. -/
namespace PrimeDesign.BuilderHist
variable (c : Cfg) (E : Env) (C : Ev → Prop) (B : List Blk)
/-- Below hi lie the stamps M of one epoch, then lo; K speaks of M. -/
def Over (lo hi : W) (K : List Sp → Prop) : Prop := ∀ e P, Pos c E C B hi e P →
  ∃ M P0, P = M ++ P0 ∧ Pos c E C B lo e P0 ∧ (∀ x ∈ M, Real B x ∧ c.ep x.1 = e) ∧ K M
/-- S opens on words of M only, and on all of them that pass f. -/
def Hold (f : W → Prop) (S : W) (M : List Sp) : Prop :=
  ∃ o : Op, Ok E C (o.name c) S ∧ (∀ w ∈ o.mem, ∃ x ∈ M, w ∈ x.2.2) ∧ ∀ x ∈ M, ∀ w ∈ x.2.2, f w → w ∈ o.mem
def HoldP (f : W → Prop) (ps : List Part) (M : List Sp) : Prop :=
  ∃ l, Sums c E C ps l ∧ (∀ w ∈ l, ∃ x ∈ M, w ∈ x.2.2) ∧ ∀ x ∈ M, ∀ w ∈ x.2.2, f w → w ∈ l
def Fit (R : W) (p : Pref) (w : W) : Prop := spell (c.cls R w) 0 p.d = p.bits
def Small (p : Pref) : Prop := p.d ≤ 32 ∧ p.bits < 2 ^ p.d
def Back (a : W) (e : Nat) (P : List Sp) : Prop := ∃ P0, Pos c E C B a e P0 ∧ P0 ⊆ P
def Bk (n : Net) (p : Pref) (S : W) : Prop := n.e < 2 ^ 32 ∧ Small p ∧ ∀ e P, Pos c E C B n.hi e P → e = n.e + 1 ∧ Back c E C B n.lo n.e P ∧
  ∃ cs, Ok E C ((Op.cells cs).name c) S ∧ (∀ l ∈ cs.zipIdx, ∀ x ∈ nz l.1, spell (c.cls n.R x) p.d c.cb = l.2) ∧
    (∀ w ∈ nz cs.flatten, ∃ x ∈ P, Real B x ∧ c.ep x.1 = n.e ∧ w ∈ x.2.2) ∧
    ∀ x, Real B x → c.ep x.1 = n.e → ∀ w ∈ x.2.2, Fit c n.R p w → w ∈ nz cs.flatten
inductive TI (n : Net) : W → Prop
  | leaf {p S r} : Bk c E C B n p S → Ok E C (leaf n p S) r → TI n r
  | node {l r} : (∀ x ∈ l, TI n x) → Hs E C .bt l r → TI n r
def Inv : Ob → Prop
  | .stretch a0 a1 _ M => ∀ e P, Pos c E C B a1 e P → Back c E C B a0 e P ∧ ∃ o : Op, Ok E C (o.name c) M ∧ ∀ a ∈ o.mem, Back c E C B a e P
  | .heap _ a0 a1 _ S => Over c E C B a0 a1 (Hold c E C (fun _ => True) S)
  | .routed n p _ S => Small p ∧ Over c E C B n.lo n.hi (Hold c E C (Fit c n.R p) S)
  | .halves n p S0 S1 => ∀ b : Bool, Small ⟨p.d + 1, p.bits + 2 ^ p.d * b.toNat⟩ ∧
      Over c E C B n.lo n.hi (Hold c E C (Fit c n.R ⟨p.d + 1, p.bits + 2 ^ p.d * b.toNat⟩) (if b then S1 else S0))
  | .bank n p S => Bk c E C B n p S
  | .pair n x y => n.e < 2 ^ 32 ∧ TI c E C B n x ∧ TI c E C B n y
  | .tree n r => n.e < 2 ^ 32 ∧ TI c E C B n r
variable {c E C B}
theorem Over.imp {lo hi K K'} (h1 : Over c E C B lo hi K) (h2 : ∀ M, K M → K' M) : Over c E C B lo hi K' := fun e P p =>
  let ⟨M, P0, a, b, d, k⟩ := h1 e P p; ⟨M, P0, a, b, d, h2 M k⟩
theorem Hold.imp {f g S M} (h1 : Hold c E C f S M) (h2 : ∀ w, g w → f w) : Hold c E C g S M :=
  let ⟨o, a, b, d⟩ := h1; ⟨o, a, b, fun x hx w hw hg => d x hx w hw (h2 w hg)⟩
theorem fold_hs {a e n a'} (h1 : Ok E C (fold c a e n) a') : Hs E C .st [a, num e, n] a' ∧ e < 2 ^ 256 := by
  simp only [fold, ok_bind, ok_need, ok_h] at h1
  obtain ⟨_, _, _, ⟨h2, _⟩, h1⟩ := h1
  have := emax_lt (c := c)
  exact ⟨h1, by omega⟩
theorem join_hs {d d' t x y r} (h1 : Ok E C (join c d d' t x y) r) : Hs E C t [x, y] r := by
  simp only [join, ok_bind, ok_need, ok_h] at h1; obtain ⟨_, _, h1⟩ := h1; exact h1
theorem over_one (G : Good E C) (N : Named c E C B) {a e n a' f} (h1 : Ok E C (fold c a e n) a') : Over c E C B a a' (Hold c E C f n) := fun e' P p => by
  obtain ⟨rfl, x, P0, rfl, q, r, s, rfl⟩ := p.inv_st G (fold_hs h1).1 (fold_hs h1).2
  have o := name_op (N x r)
  refine ⟨[x], P0, rfl, q, by simp [r, s], _, o.1, ?_, ?_⟩ <;> simp [o.2.1]
  exact fun _ u _ => u
theorem over_join {a b d S S' J f} (h1 : Over c E C B a b (Hold c E C f S)) (h2 : Over c E C B b d (Hold c E C f S')) (h3 : Hs E C .jn [S, S'] J) :
    Over c E C B a d (Hold c E C f J) := fun e P p => by
  obtain ⟨M, P0, rfl, q, r, o, o1, o2, o3⟩ := h2 e P p
  obtain ⟨M', P1, rfl, q', r', o', o1', o2', o3'⟩ := h1 e P0 q
  refine ⟨M ++ M', P1, by simp, q', fun x hx => (List.mem_append.mp hx).elim (r x) (r' x), .join o' o, join_open.mpr ⟨_, o1', _, o1, h3⟩, ?_, ?_⟩
  · intro w hw
    rcases List.mem_append.mp hw with u | u
    · obtain ⟨x, v, v'⟩ := o2' w u; exact ⟨x, List.mem_append_right _ v, v'⟩
    · obtain ⟨x, v, v'⟩ := o2 w u; exact ⟨x, List.mem_append_left _ v, v'⟩
  · intro x hx w hw hf
    rcases List.mem_append.mp hx with u | u
    · exact List.mem_append_right _ (o3 x u w hw hf)
    · exact List.mem_append_left _ (o3' x u w hw hf)
theorem Hold.soft {f S M o} (h1 : Hold c E C f S M) : HoldP c E C f [.set S o] M := let ⟨o, a, b⟩ := h1; ⟨_, .set ⟨o, a, .refl _⟩, b⟩
theorem over_nil {a S f} (h1 : Ok E C (name c .tg []) S) : Over c E C B a a (Hold c E C f S) := fun _ P p =>
  ⟨[], P, rfl, p, by simp, _, (name_op h1).1, by simp [(name_op h1).2.1], by simp⟩
theorem spell_lt (y : W) (i : Nat) : ∀ n, spell y i n < 2 ^ n
  | 0 => by simp [spell]
  | n + 1 => by have := spell_lt y i n; simp only [spell, Nat.pow_succ]; cases y.getLsbD (i + n) <;> simp <;> omega
theorem fit_succ {R w p} {b : Bool} (hs : Small p) (h1 : Fit c R ⟨p.d + 1, p.bits + 2 ^ p.d * b.toNat⟩ w) : Fit c R p w ∧ spell (c.cls R w) p.d 1 = b.toNat := by
  simp only [Fit, spell, Nat.zero_add, Nat.add_zero] at h1 ⊢
  have := spell_lt (c.cls R w) 0 p.d; have := hs.2
  revert h1; cases (c.cls R w).getLsbD p.d <;> cases b <;> simp <;> omega
theorem halve_ok (G : Good E C) (hc : c.Ok) {ctx ps S0 S1 l0 l1 R p u M} (hs : Small p) (h0 : ∀ x ∈ nz l0, spell (c.cls R x) p.d 1 = 0) (h1 : ∀ x ∈ nz l1, spell (c.cls R x) p.d 1 = 1)
    (h2 : Ok E C (same c ctx ps [lst .tg S0 l0, lst .tg S1 l1]) u) (b : Bool) (k : HoldP c E C (Fit c R p) ps M) :
    Hold c E C (Fit c R ⟨p.d + 1, p.bits + 2 ^ p.d * b.toNat⟩) (if b then S1 else S0) M := by
  obtain ⟨o, a1, a2, a3⟩ := k
  obtain ⟨pm, op⟩ := a1.same G hc h2
  have pm : ∀ w, w ∈ o ↔ w ∈ nz l0 ∨ w ∈ nz l1 := fun w => by simpa [Part.mem, lst, Op.mem] using pm.mem_iff (a := w)
  cases b
  · refine ⟨.list .tg l0, op _ _ (by simp [lst]), fun w hw => a2 w ((pm w).mpr (.inl hw)), fun x hx w hw hf => ?_⟩
    rcases (pm w).mp (a3 x hx w hw (fit_succ hs hf).1) with v | v
    · exact v
    · have := (fit_succ hs hf).2; rw [h1 w v] at this; cases this
  · refine ⟨.list .tg l1, op _ _ (by simp [lst]), fun w hw => a2 w ((pm w).mpr (.inr hw)), fun x hx w hw hf => ?_⟩
    rcases (pm w).mp (a3 x hx w hw (fit_succ hs hf).1) with v | v
    · have := (fit_succ hs hf).2; rw [h0 w v] at this; cases this
    · exact v
theorem store_ok (G : Good E C) (hc : c.Ok) {ctx ps S' u a hi} {cs : List (List W)} {n : Net} {p : Pref} (he : n.e < c.emax) (h0 : Hs E C .ep [a, num n.e] n.lo)
    (h1 : ∀ l ∈ cs.zipIdx, ∀ x ∈ nz l.1, spell (c.cls n.R x) p.d c.cb = l.2) (h2 : Ok E C (same c ctx ps [.set S' (.cells cs)]) u)
    (h3 : Hs E C .ep [n.hi, num (n.e + 1)] hi) (s : Small p) (k : Over c E C B n.lo n.hi (HoldP c E C (Fit c n.R p) ps)) : Bk c E C B { n with hi := hi } p S' := by
  have := emax_lt (c := c)
  refine ⟨by show n.e < _; omega, s, fun e P q => ?_⟩
  obtain ⟨rfl, _, q1⟩ := q.inv_ep G h3 (by omega)
  obtain ⟨q1, all⟩ := q1 _ rfl
  obtain ⟨M, P0, rfl, q0, r, o, a1, a2, a3⟩ := k _ _ q1
  obtain ⟨_, old, _⟩ := q0.inv_ep G h0 (by omega)
  obtain ⟨pm, op⟩ := a1.same G hc h2
  have pm : ∀ w, w ∈ o ↔ w ∈ nz cs.flatten := fun w => by
    have := pm.mem_iff (a := w); simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Part.mem, Op.mem] using this
  refine ⟨rfl, ⟨P0, q0, List.subset_append_right _ _⟩, cs, op _ _ (by simp), h1, fun w hw => ?_, fun x hx ex w hw hf => ?_⟩
  · obtain ⟨x, v, v'⟩ := a2 w ((pm w).mpr hw); exact ⟨x, List.mem_append_left _ v, (r x v).1, (r x v).2, v'⟩
  · have ex : c.ep x.1 = n.e := ex
    rcases all x hx with v | v
    · rcases List.mem_append.mp v with v | v
      · exact (pm w).mp (a3 x v w hw hf)
      · have := old x v; omega
    · omega
theorem down_ok (G : Good E C) {n} : ∀ {l : List (List W × Nat)} {r r'}, TI c E C B n r →
    Ok E C (l.foldlM (fun r x => do need (x.1.length = 4 ∧ r = (← h .bt x.1)); get x.1[x.2]?) r) r' → TI c E C B n r'
  | [], r, r', t, h1 => by simp only [ok_foldlM_nil] at h1; exact h1 ▸ t
  | x :: l, r, r', t, h1 => by
    simp only [ok_foldlM_cons] at h1
    obtain ⟨y, h2, h3⟩ := h1
    refine down_ok G ?_ h3
    simp only [ok_bind, ok_h, ok_need, ok_get] at h2
    obtain ⟨_, h2, _, ⟨_, rfl⟩, h4⟩ := h2
    cases t with
    | leaf _ h5 => simp only [leaf, ok_h] at h5; cases (G.hs h2 h5).1
    | node h5 h6 => exact h5 y ((G.hs h2 h6).2 ▸ List.mem_of_getElem? h4)
theorem opn_ok (G : Good E C) {n p S r} (t : TI c E C B n r) (hd : p.d ≤ 32) (hb : p.bits < 2 ^ 32) (h1 : Ok E C (leaf n p S) r) : Bk c E C B n p S := by
  simp only [leaf, ok_h] at h1
  cases t with
  | node _ h6 => cases (G.hs h1 h6).1
  | @leaf p' S' _ k h5 =>
    simp only [leaf, ok_h] at h5
    have e := List.append_cancel_left (G.hs h1 h5).2
    simp only [List.cons.injEq, and_true] at e
    obtain ⟨e1, e2, rfl⟩ := e
    obtain ⟨s1, s2⟩ := k.2.1
    have : 2 ^ p'.d ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) s1
    have e1 := num_inj (by omega) (by omega) e1
    have e2 := num_inj (by omega) (by omega) e2
    cases p; cases p'; cases e1; cases e2; exact k
theorem kind_ok {o y} (h1 : Ok E C (head o) y) : ∃ t r, y.1 = t :: r ∧ t < 8 := by
  cases o <;> simp only [head, ok_pure, ok_fail] at h1 <;> subst h1 <;> exact ⟨_, _, rfl, by decide⟩
theorem halve_inv (G : Good E C) (hc : c.Ok) {ctx S0 S1 l0 l1 p ps o} {n : Net} (hl : Small p ∧ Over c E C B n.lo n.hi (HoldP c E C (Fit c n.R p) ps))
    (h1 : Ok E C (halve c ctx S0 S1 l0 l1 n p ps) o) :
    Inv c E C B o := by
  simp only [halve, ok_bind, ok_need, ok_pure] at h1
  obtain ⟨_, ⟨h2, h3, h4⟩, u, h5, rfl⟩ := h1
  intro b
  refine ⟨⟨h2, ?_⟩, hl.2.imp fun _ k => halve_ok G hc hl.1 h3 h4 h5 b k⟩
  have := hl.1.2; simp only [Nat.pow_succ]; cases b <;> simp <;> omega
theorem close_inv (G : Good E C) (hc : c.Ok) {ctx a S cs p ps o} {n : Net} (hl : Small p ∧ Over c E C B n.lo n.hi (HoldP c E C (Fit c n.R p) ps))
    (h1 : Ok E C (close c ctx a S cs n p ps) o) :
    Inv c E C B o := by
  simp only [close, ok_bind, ok_need, ok_pure, ok_h] at h1
  obtain ⟨_, h0, _, ⟨h2, rfl, h3⟩, u, h4, hi, h5, rfl⟩ := h1
  exact store_ok G hc h2 h0 h3 h4 h5 hl.1 hl.2
theorem net_eq {n n' : Net} : n = n' ↔ n.e = n'.e ∧ n.lo = n'.lo ∧ n.hi = n'.hi ∧ n.R = n'.R := by cases n; cases n'; simp
theorem pref_eq {p q : Pref} : p = q ↔ p.d = q.d ∧ p.bits = q.bits := by cases p; cases q; simp
theorem head_ok {o o' y y'} (h1 : Ok E C (head o) y) (h2 : Ok E C (head o') y') (b : ∀ n ∈ y.1, n < 2 ^ 72) (b' : ∀ n ∈ y'.1, n < 2 ^ 72)
    (e : y.1.map num ++ y.2 = y'.1.map num ++ y'.2) : o = o' := by
  have k := head_inj b b' e
  cases o <;> cases o' <;> simp only [head, ok_pure, ok_fail] at h1 h2 <;> subst h1 h2 <;>
    first | (refine absurd k.1 ?_; simp; done) | (have := k.2 rfl; simp only [Net.words, Prod.mk.injEq, List.cons.injEq] at this; simp [net_eq, pref_eq, this])
end PrimeDesign.BuilderHist
