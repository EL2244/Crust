import SealedCellSteps.AuthSoundness
/-! The self-authorised cell E_r. -/
set_option linter.deprecated false
namespace SealedCell
open TowerField Leaf
variable (E : Env)
def lkQ (u o : K) (s : Mask) : Qy := comQ E "lk" ⟨u, o, 0, 0⟩ s
structure EStmt where
  (first last : Bool)
  (pos out : K)
  (rt nf0 nf1 cm0 cm1 lkIn lkOut : Dg)
  m : Fin 3 → Dg
def EStmt.Q (x : EStmt) : Qy := ("st", [n64 (3 + 2 ^ 8 * x.first.toNat + 2 ^ 9 * x.last.toNat + 2 ^ 32 * x.pos.toNat), x.out, 0, 0] ++ x.rt.l ++ x.cm0.l ++ x.cm1.l ++
  (x.m 0).l ++ x.lkIn.l ++ x.lkOut.l ++ (x.m 1).l ++ (x.m 2).l ++ [0, 0, 0, 0] ++ x.nf0.l ++ x.nf1.l)
structure EWit where
  (a0 a1 : Act)
  (u0 u1 u2 g1 g2 mu : K)
  (s1 s2 sIn sOut : Mask)
  k : Fin 3
  (a b : Bool)
  /-- signer rows (the field act is not read), run lengths, picks -/
  row : Nat → Sg
  n : Nat → Nat
  (j0 j1 : Nat)
def EWit.msgQ (w : EWit) (x : EStmt) : Qy := SealedCell.msgQ (x.m w.k) w.mu.toNat
def rowQ (g : Sg) : List Qy := com2Q E "pol" (polM E g.t g.kr) g.spol ++ [plQ g.kd g.uw] ++ climbQ E pn (ev E (plQ g.kd g.uw)) g.path 4
structure ERel (r : Nat) (x : EStmt) (w : EWit) : Prop where
  pos : x.pos.toNat < 2 ^ 32
  start : if x.first then w.u0 = 0x4000000000000000 - x.out ∧ x.lkIn = ev E (fgQ (ev E (cvQ E w.g1 w.s1)) (ev E (cvQ E w.g2 w.s2))) ∧
      w.g1.toNat ≤ w.a0.v'.toNat ∧ w.g2.toNat ≤ w.a0.v'.toNat else x.lkIn = ev E (lkQ E w.u0 (if w.a then w.mu else 0) w.sIn)
  act0 : Step E x.rt x.nf0 x.cm0 w.a0 w.u0 w.u1
  act1 : Step E x.rt x.nf1 x.cm1 w.a1 w.u1 w.u2
  fin : if x.last then w.u2 = 0x4000000000000000 else x.lkOut = ev E (lkQ E w.u2 (if w.b then w.mu else 0) w.sOut)
  own : w.mu &&& x.pos = x.pos
  lo : w.a = false → w.mu &&& (x.pos - 1) = 0
  hi : w.b = false → w.mu ^^^ (w.mu &&& (x.pos - 1)) ^^^ x.pos = 0
  ends : (x.first → w.a = false) ∧ (x.last → w.b = false)
  rows : ∀ j < r, climb E pn (ev E (plQ (w.row j).kd (w.row j).uw)) (w.row j).path 4 = (w.row j).kr ∧ E.Vf (w.row j).kd (ev E (w.msgQ x)) (w.row j).sig
  chain : w.n 0 = 1 ∧ ∀ j, j + 1 < r → if (w.row (j + 1)).nw then w.n (j + 1) = 1 else
    (w.row (j + 1)).pol E = (w.row j).pol E ∧ idxOf (w.row j).path 4 < idxOf (w.row (j + 1)).path 4 ∧ w.n (j + 1) = w.n j + 1
  pick0 : w.j0 < r ∧ w.a0.n.pol = (w.row w.j0).pol E ∧ (w.row w.j0).t.toNat = w.n w.j0
  pick1 : w.j1 < r ∧ w.a1.n.pol = (w.row w.j1).pol E ∧ (w.row w.j1).t.toNat = w.n w.j1
def EQ (r : Nat) (x : EStmt) (w : EWit) : List Qy := [x.Q] ++ w.a0.Q E x.nf0 ++ w.a1.Q E x.nf1 ++ (w.msgQ x :: (List.range r).flatMap fun j => rowQ E (w.row j)) ++
  (if x.first then [fgQ (ev E (cvQ E w.g1 w.s1)) (ev E (cvQ E w.g2 w.s2)), cvQ E w.g1 w.s1, cvQ E w.g2 w.s2] else [lkQ E w.u0 (if w.a then w.mu else 0) w.sIn]) ++
  (if x.last then [] else [lkQ E w.u2 (if w.b then w.mu else 0) w.sOut])
def ObjE (Q : Qy → Prop) (r : Nat) (y : Dg) : Prop := (∃ x w, ERel E r x w ∧ All Q (EQ E r x w) ∧ y = ev E x.Q) ∨ Td E Q
variable {E} {Q : Qy → Prop} {r : Nat}
theorem EStmt.inj {x y : EStmt} (p : x.pos.toNat < 2 ^ 32) (q : y.pos.toNat < 2 ^ 32) (e : x.Q.2 = y.Q.2) : x = y := by
  obtain ⟨f, l, s, o, a1, a2, a3, a4, a5, a6, a7, m⟩ := x; obtain ⟨f', l', s', o', b1, b2, b3, b4, b5, b6, b7, m'⟩ := y
  simp only [EStmt.Q, List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq] at e p q
  obtain ⟨k, rfl, -, -, e⟩ := e
  have e1 := l_inj e; have e2 := l_inj e1.2; have e3 := l_inj e2.2; have e4 := l_inj e3.2; have e5 := l_inj e4.2; have e6 := l_inj e5.2; have e7 := l_inj e6.2
  have e8 := l_inj e7.2; have e9 := l_inj2 (by simpa using e8.2 : a2.l ++ a3.l = b2.l ++ b3.l)
  have em : m = m' := funext fun k => match k with | 0 => e4.1 | 1 => e7.1 | 2 => e8.1
  have h1 := f.toNat_le; have h2 := l.toNat_le; have h3 := f'.toNat_le; have h4 := l'.toNat_le
  have k := n64_inj (by omega) (by omega) k
  have es : s = s' := BitVec.eq_of_toNat_eq (by omega)
  have ef : f.toNat = f'.toNat ∧ l.toNat = l'.toNat := by omega
  rw [e1.1, e2.1, e3.1, e5.1, e6.1, e9.1, e9.2, em, es]
  revert ef; cases f <;> cases l <;> cases f' <;> cases l' <;> simp
theorem ObjE.inv (J : Inj E Q) {x : EStmt} (p : x.pos.toNat < 2 ^ 32) (q : Q x.Q) (o : ObjE E Q r (ev E x.Q)) : ∃ w, ERel E r x w ∧ All Q (EQ E r x w) := by
  obtain ⟨y, w, a, b, e⟩ := o.resolve_right J.td
  cases EStmt.inj p a.pos (J.inj q (b _ (by simp [EQ])) rfl e); exact ⟨w, a, b⟩
theorem lk_inj (J : Inj E Q) {a b c d s t} (p : Q (lkQ E a b s)) (q : Q (lkQ E c d t)) (e : ev E (lkQ E a b s) = ev E (lkQ E c d t)) : a = c ∧ b = d :=
  ⟨congrArg D.a (J.com p q e), congrArg D.b (J.com p q e)⟩
/-- the run that ends at row j holds n_j distinct signers of one key tree -/
theorem ERel.run (J : Inj E Q) {x w} (R : ERel E r x w) (q : ∀ j < r, All Q (rowQ E (w.row j))) : ∀ j < r, 1 ≤ w.n j ∧ ∃ I : List Nat, I.length = w.n j ∧ I.Pairwise (· < ·) ∧
    ∀ i ∈ I, i < idxOf (w.row j).path 4 + 1 ∧ Signed E Q (w.row j).kr (ev E (w.msgQ x)) i := by
  have q' : ∀ j < r, _ := fun j l => by have := q j l; simp only [All, rowQ, List.forall_mem_append, List.forall_mem_singleton] at this; exact this
  have s : ∀ j < r, Signed E Q (w.row j).kr (ev E (w.msgQ x)) (idxOf (w.row j).path 4) := fun j l => ⟨_, _, _, _, rfl, (R.rows j l).1, (q' j l).1.2, (q' j l).2, (R.rows j l).2⟩
  have one : ∀ j < r, w.n j = 1 → 1 ≤ w.n j ∧ ∃ I : List Nat, I.length = w.n j ∧ I.Pairwise (· < ·) ∧
      ∀ i ∈ I, i < idxOf (w.row j).path 4 + 1 ∧ Signed E Q (w.row j).kr (ev E (w.msgQ x)) i := fun j l e =>
    ⟨by omega, [_], e.symm, by simp, List.forall_mem_singleton.2 ⟨by omega, s j l⟩⟩
  intro j
  induction j with
  | zero => exact fun l => one 0 l R.chain.1
  | succ j ih =>
    intro l; have c := R.chain.2 j l
    split at c
    · exact one _ l c
    · obtain ⟨n1, I, i1, i2, i3⟩ := ih (by omega)
      have e := J.com2 (q' _ l).1.1 (q' j (by omega)).1.1 c.1
      simp only [polM, List.cons_append, List.nil_append, List.cons.injEq, true_and] at e
      refine ⟨by omega, I ++ [_], by simp; omega, List.pairwise_append.2 ⟨i2, by simp, fun a m b n => ?_⟩,
        List.forall_mem_append.2 ⟨fun i m => ⟨by have := (i3 i m).1; omega, l_inj1 e.2 ▸ (i3 i m).2⟩, List.forall_mem_singleton.2 ⟨by omega, s _ l⟩⟩⟩
      cases List.mem_singleton.1 n; have := (i3 a m).1; omega
theorem ERel.met (J : Inj E Q) {x w} (R : ERel E r x w) (q : All Q (EQ E r x w)) :
    Q (w.msgQ x) ∧ Met E Q (ev E (w.msgQ x)) w.a0.n.pol ∧ Met E Q (ev E (w.msgQ x)) w.a1.n.pol := by
  simp only [All, EQ, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_flatMap, List.mem_range] at q
  have q1 := q.1.1.2
  have k : ∀ j p, j < r ∧ p = (w.row j).pol E ∧ (w.row j).t.toNat = w.n j → Met E Q (ev E (w.msgQ x)) p := fun j p ⟨l, e, t⟩ =>
    have ⟨n1, I, i1, i2, i3⟩ := R.run J q1.2 j l
    ⟨_, _, _, _, I, fun y m => q1.2 j l y (List.mem_append_left _ (List.mem_append_left _ m)), e, by omega, by omega, i2, i3⟩
  exact ⟨q1.1, k _ _ R.pick0, k _ _ R.pick1⟩
theorem pow_bits : ∀ i < 32, ∀ j < 64, (n64 (2 ^ i)).getLsbD j = decide (j = i) ∧ (n64 (2 ^ i) - 1).getLsbD j = decide (j < i) := by decide +kernel
theorem ERel.bits {x w i} (R : ERel E r x w) (l : i < 32) (e : x.pos = n64 (2 ^ i)) :
    w.mu.getLsbD i ∧ ∀ j, w.mu.getLsbD j → (j < i → w.a) ∧ (i < j → w.b) := by
  have o := congrArg (·.getLsbD i) R.own
  simp only [e, BitVec.getLsbD_and, (pow_bits i l i (by omega)).1, decide_true, Bool.and_true] at o
  refine ⟨o, fun j b => ?_⟩
  have j64 := BitVec.lt_of_getLsbD b; have p := pow_bits i l j j64
  refine ⟨fun c => Classical.byContradiction fun n => ?_, fun c => Classical.byContradiction fun n => ?_⟩
  · have := congrArg (·.getLsbD j) (R.lo (by simpa using n))
    simp only [e, BitVec.getLsbD_and, p.2, b, c] at this; simp at this
  · have := congrArg (·.getLsbD j) (R.hi (by simpa using n))
    simp only [e, BitVec.getLsbD_xor, BitVec.getLsbD_and, p.1, p.2, b, show ¬ j < i by omega, show ¬ j = i by omega] at this; simp at this
end SealedCell
