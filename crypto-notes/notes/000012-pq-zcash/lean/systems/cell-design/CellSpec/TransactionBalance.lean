import CellSpec.SignatureGadget
/-! What the m cells of one transaction give together, on the concrete hashes: balance and the quorum property, or an explicit collision of H_lk. -/
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace Cell
open TowerField Leaf
variable {P : Par} {Vf : Dg → Dg → (Nat → K) → Prop}
/-- two named, different inputs of one keyed hash with one output -/
def Col (P : Par) (dom : String) (a b : List K) : Prop := a ≠ b ∧ H P dom a = H P dom b
theorem col_or {dom a b} (h : H P dom a = H P dom b) : a = b ∨ Col P dom a b := by by_cases c : a = b; exact .inl c; exact .inr ⟨c, h⟩
def comIn (P : Par) (m : Dg) (s : Mask) : List K := [m.a ^^^ hank P 0 s.l, m.b ^^^ hank P 1 s.l, m.c ^^^ hank P 2 s.l, m.d ^^^ hank P 3 s.l] ++ s.l
theorem l_inj {a b : Dg} {x y : List K} (h : a.l ++ x = b.l ++ y) : a = b ∧ x = y := by
  simp only [D.l, List.cons_append, List.nil_append, List.cons.injEq] at h; exact ⟨D.ext h.1 h.2.1 h.2.2.1 h.2.2.2.1, h.2.2.2.2⟩
theorem l_inj1 {a b : Dg} (h : a.l = b.l) : a = b := (l_inj (x := []) (y := []) (by simpa using h)).1
/-- Binding, for every domain: equal commitments have equal openings, or their two inputs collide -/
theorem com_bind {dom m m' s s'} (h : Com P dom m s = Com P dom m' s') : (m = m' ∧ s = s') ∨ Col P dom (comIn P m s) (comIn P m' s') := by
  refine (col_or (a := comIn P m s) (b := comIn P m' s') h).imp_left fun e => ?_
  simp only [comIn, List.cons_append, List.nil_append, List.cons.injEq] at e
  obtain ⟨a, b, c, d, e⟩ := e; rw [e] at a b c d
  refine ⟨D.ext (by simpa using a) (by simpa using b) (by simpa using c) (by simpa using d), ?_⟩
  simp only [Mask.l, List.append_assoc] at e; have f := l_inj e; have g := l_inj f.2
  exact Prod.ext f.1 (Prod.ext g.1 (l_inj1 g.2))
def lkW (s : State) : List K := ([n64 s.u] ++ s.sc.l ++ [n64 (s.opn.toNat + 2 ^ 8 * s.need + 2 ^ 16 * s.last)]) ++ s.pol.l
theorem lkW_inj {s t} (hs : State.ok s) (ht : State.ok t) (h : lkW s = lkW t) : s = t := by
  obtain ⟨u, o, ⟨lo, hi, d, c⟩, p, n, l⟩ := s; obtain ⟨u', o', ⟨lo', hi', d', c'⟩, p', n', l'⟩ := t
  simp only [lkW, D.l, Scope.l, State.ok, Scope.ok, List.cons_append, List.nil_append, List.cons.injEq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at *
  obtain ⟨e1, e2, e3, e4, p1, p2, p3, p4, -⟩ := h
  have : p = p' := D.ext (BitVec.toNat_inj.1 p1) (BitVec.toNat_inj.1 p2) (BitVec.toNat_inj.1 p3) (BitVec.toNat_inj.1 p4)
  cases o <;> cases o' <;> simp only [Bool.toNat_true, Bool.toNat_false, State.mk.injEq, Scope.mk.injEq, this, true_and, and_true] at * <;> omega
theorem Step.ok {x a nf cm A s s'} (h : Step P Vf x a nf cm A s s') (o : s.ok) : s'.ok := by
  have i : A.idx < 16 := by unfold Act.idx; cases A.bit 0 <;> cases A.bit 1 <;> cases A.bit 2 <;> cases A.bit 3 <;> decide
  have a4 := h.A4; have b := h.B.2; have t := h.S1.2.1; obtain ⟨-, o1, o2, o3⟩ := o; split at a4
  · rw [a4.2]; exact ⟨b, by simp [Scope.ok], by simp, by simp⟩
  · rw [a4]; refine ⟨b, ?_, ?_, ?_⟩
    · show (scOf A s).ok; unfold scOf; split
      · exact o1
      · next c => exact (h.A1.1 (by simpa using c)).1
    · show need2 A s < _; unfold need2 need1; split <;> split <;> omega
    · show last2 A s < _; unfold last2 last1; split <;> [omega; (split <;> omega)]
def closed (u : Nat) : State := ⟨u, false, ⟨0, 0, 0, 0⟩, Z, 0, 0⟩
/-- a run of the automaton over n actions -/
structure Run (P : Par) (Vf : Dg → Dg → (Nat → K) → Prop) (n : Nat) (x : Stmt K) (nf cm : Nat → Dg) (A : Nat → Act) (st : Nat → State) : Prop where
  step : ∀ a < n, Step P Vf x a (nf a) (cm a) (A a) (st a) (st (a + 1))
  start : st 0 = closed (st 0).u ∧ ((st 0).u : Int) = 2 ^ 62 - x.pub.toInt
  fin : (st n).opn = false ∧ (st n).u = 2 ^ 62
theorem Step.congr {x y a nf cm A s s'} (q : Step P Vf x a nf cm A s s') (e : x.sh = y.sh ∧ x.h = y.h ∧ x.root = y.root ∧ x.phi = y.phi) : Step P Vf y a nf cm A s s' :=
  ⟨q.S1, e.2.2.1 ▸ q.S2, q.O, e.2.1 ▸ e.2.2.2 ▸ q.A1, q.A2, e.1 ▸ q.A3, q.A4, q.B⟩
/-- the validator's statement x' is the witnessed one, or Hstmt collides on the two, or the witness holds a preimage of the all-zero digest (the simulation trapdoor) -/
theorem Accept.native {y x u} (a : Accept P Vf y x u) (x' : Stmt K) (e : (⟨y 1, y 2, y 3, y 4⟩ : Dg) = Hstmt P x'.l) :
    Rel P Vf x' u ∨ (x.l ≠ x'.l ∧ Hstmt P x.l = Hstmt P x'.l) ∨ H P "td" (u.td0.l ++ u.td1.l) = Z := by
  rcases a.2.1 with d | d
  · by_cases c : x.l = x'.l
    · have : x = x' := by cases x; cases x'; simp only [Stmt.l, D.l, List.cons_append, List.nil_append, List.cons.injEq] at c; simp only [Stmt.mk.injEq, D.ext_iff, c, and_self]
      exact .inl (this ▸ a.1)
    · exact .inr (.inl ⟨c, d.symm.trans e⟩)
  · exact .inr (.inr d)
def two {α} (f g : Nat → α) (a : Nat) : α := if a % 2 = 0 then f (a / 2) else g (a / 2)
def actOf (u : Nat → Wit) (a : Nat) : Act := if a % 2 = 0 then (u (a / 2)).a0 else (u (a / 2)).a1
def stOf (u : Nat → Wit) (a : Nat) : State := if a % 2 = 1 then (u (a / 2)).s1 else if a = 0 then (u 0).s0 else (u (a / 2 - 1)).s2
/-- the link rule makes one run, or two named inputs of H_lk collide -/
theorem cells_run (m : Nat) (hm : 0 < m) (x : Nat → Stmt K) (u : Nat → Wit) (r : ∀ i < m, Rel P Vf (x i) (u i) ∧ (x i).i.toNat = i ∧ (x i).m.toNat = m ∧ (x i).sh = (x 0).sh ∧ (x i).h = (x 0).h ∧ (x i).root = (x 0).root ∧ (x i).phi = (x 0).phi)
    (lk : ∀ i, i + 1 < m → (x i).lkOut = (x (i + 1)).lkIn) :
    Run P Vf (2 * m) (x 0) (two (fun i => (x i).nf0) fun i => (x i).nf1) (two (fun i => (x i).cm0) fun i => (x i).cm1) (actOf u) (stOf u) ∨
    ∃ i, i + 1 < m ∧ (Col P "lk" (lkW (u i).s2) (lkW (u (i + 1)).s0) ∨
      Col P "lk" (comIn P (H P "lk" (lkW (u i).s2)) (u i).saltOut) (comIn P (H P "lk" (lkW (u (i + 1)).s0)) (u (i + 1)).saltIn)) := by
  by_cases c : ∃ i, i + 1 < m ∧ lkW (u i).s2 ≠ lkW (u (i + 1)).s0
  · obtain ⟨i, a, b⟩ := c; refine .inr ⟨i, a, ?_⟩
    have f := (r i (by omega)).1.fin; have s := (r (i + 1) a).1.start; have := r i (by omega); have := (r (i + 1) a).2.1
    rw [if_neg (by omega)] at f; rw [if_neg (fun z => by rw [z] at this; simp at this)] at s
    exact (com_bind (f.symm.trans ((lk i a).trans s.1))).imp_left fun e => ⟨b, e.1⟩
  have s0 := (r 0 hm).1.start; rw [if_pos (show (x 0).i = 0 from n64_of _ 0 (r 0 hm).2.1)] at s0
  have ok : ∀ i < m, (u i).s0.ok := by
    intro i hi; have s := (r i hi).1.start; split at s
    · have := (r i hi).1.shape.2.2.2.2.2; have := s.2.1; rw [s.2.2]; exact ⟨by show (u i).s0.u < _; omega, by simp [Scope.ok], by simp, by simp⟩
    · exact s.2
  have e : ∀ i < m, stOf u (2 * i) = (u i).s0 := by
    intro i hi; unfold stOf; rw [if_neg (by omega)]; cases i with
    | zero => rfl
    | succ i =>
      rw [if_neg (by omega), show 2 * (i + 1) / 2 - 1 = i by omega]; have q := (r i (by omega)).1
      exact lkW_inj (q.act1.ok (q.act0.ok (ok i (by omega)))) (ok _ hi) (by by_contra z; exact c ⟨i, hi, z⟩)
  have e1 : ∀ i, stOf u (2 * i + 1) = (u i).s1 := fun i => by unfold stOf; rw [if_pos (by omega), show (2 * i + 1) / 2 = i by omega]
  have e2 : ∀ i, stOf u (2 * i + 1 + 1) = (u i).s2 := fun i => by unfold stOf; rw [if_neg (by omega), if_neg (by omega), show (2 * i + 1 + 1) / 2 - 1 = i by omega]
  refine .inl ⟨fun a ha => ?_, ⟨s0.2.2, s0.2.1⟩, ?_⟩
  · obtain ⟨i, rfl | rfl⟩ : ∃ i, a = 2 * i ∨ a = 2 * i + 1 := ⟨a / 2, by omega⟩ <;> obtain ⟨q, q1, -, q3⟩ := r i (by omega) <;> unfold actOf two
    · rw [e i (by omega), e1, if_pos (by omega), if_pos (by omega), if_pos (by omega), show 2 * i / 2 = i by omega]; have := q.act0.congr q3; rwa [q1] at this
    · rw [e1, e2, if_neg (by omega), if_neg (by omega), if_neg (by omega), show (2 * i + 1) / 2 = i by omega]; have := q.act1.congr q3; rwa [q1] at this
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have q := r k (by omega); have f := q.1.fin; rw [if_pos (by omega)] at f; rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, e2]; exact ⟨f.2.1, f.1⟩
variable {n : Nat} {sh : Dg} {y : Stmt K} {nf cm : Nat → Dg} {A : Nat → Act} {st : Nat → State}
theorem Run.balance (r : Run P Vf n y nf cm A st) : (sumN (fun a => (A a).val) n : Int) = sumN (fun a => (A a).v'.toNat) n + y.pub.toInt := by
  have : ∀ k ≤ n, (st k).u + sumN (fun a => (A a).v'.toNat) k = (st 0).u + sumN (fun a => (A a).val) k := by
    intro k hk; induction k with
    | zero => rfl
    | succ k ih => have s := r.step k hk; have := s.B.1; have := ih (by omega); simp only [sumN]; omega
  have := this n (by omega); have := r.start.2; have := r.fin.2; omega
/-- action b is an active row of policy pol on the message of sc -/
def Good (P : Par) (Vf : Dg → Dg → (Nat → K) → Prop) (sh : Dg) (A : Nat → Act) (sc : Scope) (pol : Dg) (b : Nat) : Prop :=
  sc.lo ≤ b ∧ b ≤ sc.hi ∧ (A b).pol P = pol ∧ Vf (A b).ak (H P "msg" (sh.l ++ sc.l)) (A b).sig ∧ (A b).knode P 4 = (A b).kr
def Quo (P : Par) (Vf : Dg → Dg → (Nat → K) → Prop) (sh : Dg) (A : Nat → Act) (sc : Scope) (pol : Dg) (need last T : Nat) : Prop :=
  ∃ L : List Nat, L.length + need = T ∧ (∀ b ∈ L, Good P Vf sh A sc pol b ∧ (A b).idx < last) ∧ L.Pairwise fun b c => (A c).idx < (A b).idx
theorem part_step {x a nf cm s s' T} (q : Step P Vf x a nf cm (A a) s s') (e : x.sh = sh) (lo : (scOf (A a) s).lo ≤ a)
    (p : Quo P Vf sh A (scOf (A a) s) ((A a).pol P) (need1 (A a) s) (last1 (A a) s) T) : Quo P Vf sh A (scOf (A a) s) ((A a).pol P) (need2 (A a) s) (last2 (A a) s) T := by
  unfold need2 last2; split
  · next c =>
    obtain ⟨L, l1, l2, l3⟩ := p; obtain ⟨b1, b2, b3, b4⟩ := q.A3.2 c; have v := q.A3.1; rw [b2, e] at v
    refine ⟨a :: L, by simp; omega, ?_, List.pairwise_cons.2 ⟨fun b hb => by have := (l2 b hb).2; omega, l3⟩⟩
    intro b hb; rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨⟨lo, q.A1.2.1, rfl, v, b3⟩, by omega⟩
    · exact ⟨(l2 b hb).1, by have := (l2 b hb).2; omega⟩
  · exact p
theorem nxt {x a nf cm s s'} (q : Step P Vf x a nf cm (A a) s s') : if a = (scOf (A a) s).hi then need2 (A a) s = 0 ∧ s'.opn = false
    else s'.opn = true ∧ s'.sc = scOf (A a) s ∧ s'.pol = (A a).pol P ∧ s'.need = need2 (A a) s ∧ s'.last = last2 (A a) s := by
  have a4 := q.A4; have a2 := q.A2; split at a4
  · next c => rw [if_pos c, a4.2]; exact ⟨a4.1, rfl⟩
  · next c => rw [if_neg c, a4]; refine ⟨rfl, rfl, ?_, rfl, rfl⟩; dsimp only; split
              · rfl
              · next d => rw [if_neg d] at a2; exact a2.symm
/-- an open state completes its quorum, inside the transaction -/
theorem Run.finish (r : Run P Vf n y nf cm A st) (T) : ∀ k a, a + k = n → (st a).opn → (st a).sc.lo ≤ a →
    ((st a).sc.hi < n) ∧ (Quo P Vf y.sh A (st a).sc (st a).pol (st a).need (st a).last T → ∃ l, Quo P Vf y.sh A (st a).sc (st a).pol 0 l T) := by
  intro k; induction k with
  | zero => intro a e o; obtain rfl : a = n := e; rw [r.fin.1] at o; cases o
  | succ k ih =>
    intro a e o lo; have es : y.sh = y.sh := rfl; have q := r.step a (by omega)
    have sc : scOf (A a) (st a) = (st a).sc := if_pos o
    have nx := nxt q; have a2 := q.A2; have ps := part_step (T := T) q es (sc ▸ lo); rw [sc] at nx ps
    have ih := fun o l => ih (a + 1) (by omega) o l
    refine ⟨by split at nx; omega; have := (ih nx.1 (by rw [nx.2.1]; omega)).1; rwa [nx.2.1] at this, fun p => ?_⟩
    split at a2
    · exact ⟨_, a2 ▸ p⟩
    · next c =>
      rw [a2, need1, last1, if_neg c, if_neg c] at ps; have ps := ps p; split at nx
      · exact ⟨_, nx.1 ▸ ps⟩
      · have := (ih nx.1 (by rw [nx.2.1]; omega)).2; rw [nx.2.1, nx.2.2.1, nx.2.2.2.1, nx.2.2.2.2, a2] at this; exact this ps
/-- Quorum per action: a lies in a range inside the transaction, and t >= 1 rows of that range, at distinct leaves, all of a's pol, verify on H_msg(sh, sc);
t is that of an action b with the same pol. -/
theorem Run.quorum (r : Run P Vf n y nf cm A st) (a) (ha : a < n) : let sc := scOf (A a) (st a)
    sc.lo ≤ a ∧ a ≤ sc.hi ∧ sc.hi < n ∧ y.h.toNat + 64 ≤ sc.D ∧ sc.D ≤ y.h.toNat + 1216 ∧
    ∃ b ≤ a, (A b).pol P = (A a).pol P ∧ 1 ≤ (A b).t.toNat ∧ ∃ l, Quo P Vf y.sh A sc ((A a).pol P) 0 l (A b).t.toNat := by
  have inv : ∀ a < n, (scOf (A a) (st a)).lo ≤ a ∧ ∃ b ≤ a, (A b).pol P = (A a).pol P ∧ 1 ≤ (A b).t.toNat ∧
      Quo P Vf y.sh A (scOf (A a) (st a)) ((A a).pol P) (need2 (A a) (st a)) (last2 (A a) (st a)) (A b).t.toNat := by
    intro a; induction a with
    | zero =>
      intro ha; have es : y.sh = y.sh := rfl; have q := r.step 0 ha; have o : (st 0).opn = false := by rw [r.start.1]; rfl
      have k := q.A1.1 o; have lo : (scOf (A 0) (st 0)).lo ≤ 0 := by simp [scOf, o, k.2.1]
      exact ⟨lo, 0, by omega, rfl, q.S1.1, part_step q es lo ⟨[], by simp [need1, k.2.2], by simp, by simp⟩⟩
    | succ a ih =>
      intro ha; have es : y.sh = y.sh := rfl; have q := r.step _ ha; have q' := r.step a (by omega); obtain ⟨i1, b, b1, b2, b3, b4⟩ := ih (by omega)
      have nx := nxt q'; have a2 := q.A2
      have lo : (scOf (A (a + 1)) (st (a + 1))).lo ≤ a + 1 := by
        split at nx
        · simp [scOf, nx.2, (q.A1.1 nx.2).2.1]
        · rw [scOf, if_pos nx.1, nx.2.1]; omega
      refine ⟨lo, ?_⟩; split at a2
      · next c => exact ⟨a + 1, by omega, rfl, q.S1.1, part_step q es lo ⟨[], by simp [need1, c], by simp, by simp⟩⟩
      · next c =>
        split at nx
        · exact absurd (q.A1.1 nx.2).2.2 c
        · refine ⟨b, by omega, by rw [a2, nx.2.2.1, b2], b3, part_step q es lo ?_⟩
          rw [scOf, if_pos nx.1, need1, last1, if_neg c, if_neg c, a2, nx.2.1, nx.2.2.1, nx.2.2.2.1, nx.2.2.2.2]; exact b4
  have q := r.step a ha; obtain ⟨i1, b, b1, b2, b3, b4⟩ := inv a ha; have nx := nxt q; have a1 := q.A1
  have f := fun o l => r.finish (A b).t.toNat (n - (a + 1)) (a + 1) (by omega) o l
  refine ⟨i1, a1.2.1, ?_, a1.2.2.1, a1.2.2.2.1, b, b1, b2, b3, ?_⟩ <;> split at nx
  · omega
  · have := (f nx.1 (by rw [nx.2.1]; omega)).1; rwa [nx.2.1] at this
  · exact ⟨_, nx.1 ▸ b4⟩
  · have := (f nx.1 (by rw [nx.2.1]; omega)).2; rw [nx.2.1, nx.2.2.1, nx.2.2.2.1, nx.2.2.2.2] at this; exact this b4
/-- tiling: every action of [lo, hi] has this scope (so ranges are equal or disjoint); the range of action 0 has phi <= cap <= v'_0 -/
theorem Run.tile (r : Run P Vf n y nf cm A st) (a) (ha : a < n) : (∀ b, (scOf (A a) (st a)).lo ≤ b → b ≤ (scOf (A a) (st a)).hi → scOf (A b) (st b) = scOf (A a) (st a)) ∧
    y.phi.toNat ≤ (scOf (A 0) (st 0)).cap ∧ (scOf (A 0) (st 0)).cap ≤ (A 0).v'.toNat := by
  refine ⟨?_, (r.step 0 (by omega)).A1.2.2.2.2 rfl⟩
  have up : ∀ a k, a + k < n → a + k ≤ (scOf (A a) (st a)).hi → scOf (A (a + k)) (st (a + k)) = scOf (A a) (st a) := by
    intro a k; induction k with
    | zero => exact fun _ _ => rfl
    | succ k ih =>
      intro p q; have e := ih (by omega) (by omega); have nx := nxt (r.step (a + k) (by omega)); rw [e, if_neg (by omega)] at nx
      exact (if_pos nx.1).trans nx.2.1
  have dn : ∀ a < n, scOf (A (scOf (A a) (st a)).lo) (st (scOf (A a) (st a)).lo) = scOf (A a) (st a) := by
    intro a; induction a with
    | zero => intro p; rw [show (scOf (A 0) (st 0)).lo = 0 by have := (r.quorum 0 p).1; omega]
    | succ a ih =>
      intro p; have nx := nxt (r.step a (by omega)); split at nx
      · rw [show (scOf (A (a + 1)) (st (a + 1))).lo = a + 1 by simp [scOf, nx.2, ((r.step _ p).A1.1 nx.2).2.1]]
      · rw [show scOf (A (a + 1)) (st (a + 1)) = scOf (A a) (st a) from (if_pos nx.1).trans nx.2.1]; exact ih (by omega)
  intro b p q; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le p; have := (r.quorum a ha).2.2.1
  rw [up _ k (by omega) (by rw [dn a ha]; exact q), dn a ha]
/-! Nullifiers fix the note, on the concrete hashes -/
namespace Act
variable (P) (A : Act)
def polIn : List K := [n64 P.alg, A.t] ++ A.kr.l
def owIn : List K := A.nk.l ++ (A.pol P).l
def pkIn : List K := (A.ow P).l ++ A.bl.l
def cmIn : List K := [0, A.v] ++ A.rho.l ++ A.rcm.l ++ (A.pk P).l
def lamIn : List K := (cmOf P A.v A.rho A.rcm A.srcm (A.pk P)).l ++ [n64 A.mode.toNat, A.amt, A.w2, A.w3]
end Act
/-- the eight named collisions below lam -/
def ColN (P : Par) (A B : Act) : Prop := Col P "leaf" (A.lamIn P) (B.lamIn P) ∨
  Col P "cm" (comIn P (H P "cm" (A.cmIn P)) A.srcm) (comIn P (H P "cm" (B.cmIn P)) B.srcm) ∨ Col P "cm" (A.cmIn P) (B.cmIn P) ∨
  Col P "pk" (comIn P (H P "pk" (A.pkIn P)) A.sbl) (comIn P (H P "pk" (B.pkIn P)) B.sbl) ∨ Col P "pk" (A.pkIn P) (B.pkIn P) ∨
  Col P "ow" (comIn P (H P "ow" (A.owIn P)) A.snk) (comIn P (H P "ow" (B.owIn P)) B.snk) ∨ Col P "ow" (A.owIn P) (B.owIn P) ∨ Col P "pol" (A.polIn P) (B.polIn P)
/-- nf fixes lam -/
theorem nf_lam {A B : Act} (h : A.nf P = B.nf P) : A.lam P = B.lam P ∨ Col P "nf" (comIn P (A.lam P) (xof96 (A.k P) (A.lam P))) (comIn P (B.lam P) (xof96 (B.k P) (B.lam P))) :=
  (com_bind h).imp_left (·.1)
/-- lam fixes the opening down to (t, kr), the value and nf -/
theorem lam_fix {A B : Act} (h : A.lam P = B.lam P) : (A.nf P = B.nf P ∧ A.val = B.val ∧ A.pol P = B.pol P ∧ A.t = B.t ∧ A.kr = B.kr ∧ A.v = B.v ∧ A.rho = B.rho ∧
    (A.nk, A.snk, A.bl, A.sbl, A.rcm, A.srcm) = (B.nk, B.snk, B.bl, B.sbl, B.rcm, B.srcm)) ∨ ColN P A B := by
  unfold ColN
  rcases col_or (a := A.lamIn P) (b := B.lamIn P) h with e | e; swap; · simp [e]
  obtain ⟨e, me⟩ := l_inj e
  rcases com_bind (m := H P "cm" (A.cmIn P)) (m' := H P "cm" (B.cmIn P)) e with ⟨e, s1⟩ | e; swap; · simp [e]
  rcases col_or e with e | e; swap; · simp [e]
  simp only [Act.cmIn, List.cons_append, List.nil_append, List.cons.injEq, List.append_assoc, true_and] at e
  obtain ⟨ev, e⟩ := e; obtain ⟨er, e⟩ := l_inj e; obtain ⟨ec, e⟩ := l_inj e; have e := l_inj1 e
  rcases com_bind (m := H P "pk" (A.pkIn P)) (m' := H P "pk" (B.pkIn P)) e with ⟨e, s2⟩ | e; swap; · simp [e]
  rcases col_or e with e | e; swap; · simp [e]
  obtain ⟨e, eb⟩ := l_inj e; have eb := l_inj1 eb
  rcases com_bind (m := H P "ow" (A.owIn P)) (m' := H P "ow" (B.owIn P)) e with ⟨e, s3⟩ | e; swap; · simp [e]
  rcases col_or e with e | e; swap; · simp [e]
  obtain ⟨en, ep⟩ := l_inj e; have ep := l_inj1 ep
  rcases col_or (a := A.polIn P) (b := B.polIn P) ep with e | e; swap; · simp [e]
  simp only [Act.polIn, List.cons_append, List.nil_append, List.cons.injEq, true_and] at e me
  have md : A.mode = B.mode := by have := me.1; revert this; cases A.mode <;> cases B.mode <;> decide
  exact .inl ⟨by simp only [Act.nf, Act.k, h, en, ec, eb], by simp only [Act.val, md, me.2.1, ev], ep, e.1, l_inj1 e.2, ev, er, by rw [en, s3, eb, s2, ec, s1]⟩
def nodeIn (P : Par) (leaf : Dg) (p : Path2) (l : Nat) : List K := if (p l).1 then (p l).2.l ++ (node P leaf p l).l else (node P leaf p l).l ++ (p l).2.l
/-- the full binary tree of height n over leaves f (index bits from the top) -/
def tree (P : Par) (f : List Bool → Dg) : Nat → List Bool → Dg
  | 0, i => f i
  | n+1, i => H P "nt" ((tree P f n (false :: i)).l ++ (tree P f n (true :: i)).l)
/-- a member of the root of a tree of the same depth is one of its leaves, or a path node collides with a tree node -/
theorem member_leaf {f leaf p} : ∀ n i, Member P n leaf p (tree P f n i) → (∃ j, j.length = n + i.length ∧ leaf = f j) ∨
    ∃ l < n, ∃ j, j.length + l + 1 = n + i.length ∧ Col P "nt" (nodeIn P leaf p l) ((tree P f l (false :: j)).l ++ (tree P f l (true :: j)).l) := by
  intro n; induction n with
  | zero => exact fun i h => .inl ⟨i, by simp, h⟩
  | succ n ih =>
    intro i h
    rcases col_or (a := nodeIn P leaf p n) (b := (tree P f n (false :: i)).l ++ (tree P f n (true :: i)).l) h with e | e
    · have k : ∀ b, Member P n leaf p (tree P f n (b :: i)) → _ := fun b m => (ih _ m).imp (fun ⟨j, x, y⟩ => (⟨j, by rw [x, List.length_cons]; omega, y⟩ : ∃ j : List Bool, j.length = n + 1 + i.length ∧ leaf = f j)) fun ⟨l, a, j, c, b⟩ => (⟨l, by omega, j, by rw [c, List.length_cons]; omega, b⟩ : ∃ l < n + 1, ∃ j : List Bool, j.length + l + 1 = n + 1 + i.length ∧ Col P "nt" (nodeIn P leaf p l) ((tree P f l (false :: j)).l ++ (tree P f l (true :: j)).l))
      unfold nodeIn at e; split at e
      · exact k _ (l_inj1 (l_inj e).2)
      · exact k _ (l_inj e).1
    · exact .inr ⟨n, by omega, i, by omega, e⟩
/-! Domain rule: kinds under one key differ in length -/
theorem kinds {dom a b} (h : H P dom a = H P dom b) (l : a.length ≠ b.length) : Col P dom a b := ⟨fun e => l (e ▸ rfl), h⟩
theorem filler_no_key {ak uw x : Dg} (h : H P "pl" (ak.l ++ uw.l) = H P "pl" x.l) : Col P "pl" (ak.l ++ uw.l) x.l := kinds h (by simp [D.l])
theorem empty_no_leaf {A : Act} (h : A.lam P = H P "leaf" []) : Col P "leaf" (A.lamIn P) [] := kinds h (by simp [Act.lamIn, D.l])
/-- the policy tree of height n over the leaves f, index i -/
def ptree (P : Par) (f : Nat → Dg) : Nat → Nat → Dg
  | 0, i => f i
  | n+1, i => H P (pnS n) ((ptree P f n (2 * i)).l ++ (ptree P f n (2 * i + 1)).l)
def kIn (P : Par) (A : Act) (l : Nat) : List K := if A.bit l then (A.sib l).l ++ (A.knode P l).l else (A.knode P l).l ++ (A.sib l).l
theorem key_step {A : Act} {f n i} (h : A.knode P (n + 1) = ptree P f (n + 1) i) : A.knode P n = ptree P f n (2 * i + (A.bit n).toNat) ∨
    Col P (pnS n) (kIn P A n) ((ptree P f n (2 * i)).l ++ (ptree P f n (2 * i + 1)).l) := by
  refine (col_or (a := kIn P A n) h).imp_left fun e => ?_
  unfold kIn at e; revert e; cases A.bit n <;> intro e
  · exact (l_inj e).1
  · exact l_inj1 (l_inj e).2
/-- a key path to the root of a policy tree starts at leaf idx, or one level collides -/
theorem key_leaf {A : Act} {f} (h : A.knode P 4 = ptree P f 4 0) : H P "pl" (A.ak.l ++ A.uw.l) = f A.idx ∨
    ∃ n < 4, ∃ i, Col P (pnS n) (kIn P A n) ((ptree P f n (2 * i)).l ++ (ptree P f n (2 * i + 1)).l) := by
  rcases key_step h with h | h; swap; · exact .inr ⟨_, by omega, _, h⟩
  rcases key_step h with h | h; swap; · exact .inr ⟨_, by omega, _, h⟩
  rcases key_step h with h | h; swap; · exact .inr ⟨_, by omega, _, h⟩
  rcases key_step h with h | h; swap; · exact .inr ⟨_, by omega, _, h⟩
  exact .inl (h.trans (congrArg f (by unfold Act.idx; omega)))
end Cell
#print axioms Cell.key_leaf
#print axioms Cell.filler_no_key
#print axioms Cell.empty_no_leaf
#print axioms Cell.com_bind
#print axioms Cell.nf_lam
#print axioms Cell.lam_fix
#print axioms Cell.member_leaf
#print axioms Cell.Accept.native
#print axioms Cell.Run.tile
#print axioms Cell.cells_run
#print axioms Cell.Run.balance
#print axioms Cell.Run.quorum
