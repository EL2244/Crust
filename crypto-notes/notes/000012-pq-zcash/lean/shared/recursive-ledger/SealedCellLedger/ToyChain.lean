import SealedCellLedger.EndToEndCorollaries
/-! A small chain that meets the hypotheses of no_theft, loss and no_gain: a toy hash with no collision on the evaluated inputs, and a toy signature check cut down to the signatures of the run.
Two mints, then one transaction of two cells with two signer rows each: a 2-of-2 account in class 1 and a single account in class 0, bumped to rung 1. -/
set_option maxRecDepth 100000
set_option synthInstance.maxSize 4000
namespace SealedCell.CellToy
open TowerField Leaf
def dg (n : Nat) : Dg := ⟨n64 n, 0, 0, 0⟩
def mk (n : Nat) : Mask := (dg n, Z, Z)
/-- the message that each key signs in the run -/
def signed (kd : Dg) : Dg := ⟨if kd = dg 50 then 1405312291761270959 else 1091934541063101509, 0, 0, 1⟩
def E : Env := ⟨fun d m => ⟨n64 (m.foldl (fun a w => (a * a + 1000003 * w.toNat + 7) % 2305843009213693951) d.length), 0, 0, 1⟩, fun s => s.1, fun a b c l => (a, Cell.xorD b c, l),
  fun kd msg sig => msg = signed kd ∧ sig 0 = kd.a ^^^ msg.a, 1, 1⟩
def P : Par := ⟨fun _ => 1, fun t => if t = 0 then 1500 else 0, fun k => [1, 4, 8].getD k 0, fun _ => dg 77, fun k m h => ⟨n64 k, m.a, h.a, 0⟩, fun s => (s, s, s)⟩
def aA : Acct := ⟨2, 2, fun i => dg (10 + i), fun i => dg (20 + i), fun i => dg (30 + i), mk 1, 1, dg 100, mk 100⟩
def aB : Acct := ⟨1, 1, fun i => dg (50 + i), fun i => dg (60 + i), fun i => dg (70 + i), mk 2, 0, dg 200, mk 200⟩
def note (a : Acct) (x amt r : Nat) (md : Bool) : Note := ⟨a.pol E, dg x, dg (x + 1), dg (x + 2), dg (x + 3), 0, n64 amt, 0, n64 r, md, mk x, mk x, mk x⟩
def nA := note aA 100 1000 0 true
def nB := note aB 200 500 1 true
def cmOf (N : Note) := ev E (com2 E "cm" (N.cmIn E) N.srcm)
def mints := [(1000, cmOf nA), (500, cmOf nB)]
def lay (i : Nat) : Dg := if i = 0 then nA.lam E else nB.lam E
def act (N : Note) (p : Bool × Dg) (v x : Nat) : Act := ⟨N, fun _ => p, n64 v, dg x, dg (x + 1), mk x⟩
def top : K := 0x4000000000000000
def a0 : Act := { act nA (false, nB.lam E) 595 300 with pk' := ev E (com2 E "pk" (nA.pkM E) nA.sbl) }
def a1 := act (note aA 110 0 0 false) (false, Z) 400 310
def b0 := act nB (true, nA.lam E) 496 320
def b1 := act (note aB 210 0 0 false) (false, Z) 0 330
def oc (a : Act) := ev E (com2 E "cm" (cmM a.v' (a.n.nf E) a.rcm' a.pk') a.s')
def cl (a b : Act) (lk : Dg) : Cl := ⟨a.n.nf E, b.n.nf E, oc a, oc b, Z, lk⟩
def tx : Tx := ⟨⟨[cl a0 a1 (ev E (fgQ (ev E (cvQ E 9 (P.exg (dg 5)))) (ev E (cvQ E 27 (mk 6))))), cl b0 b1 (ev E (lkQ E (top - 4) 0 (mk 7)))], 8, 0, 0, 0, [], 0⟩, 1, dg 5, ev E (cvQ E 27 (mk 6))⟩
def cx (n : Nat) : Ctx := (List.range (n + 1)).map fun i => (tree E 1 lay 0, dg i)
def x := cx 18
def sg (a : Acct) (i : Nat) (nw : Bool) : Sg := ⟨true, nw, a.t, a.kr E, a.kd i, a.uw i,
  fun l => (l == 0 && i == 1, ktree E (fun i => ev E (a.leaf i)) l (if l = 0 then 1 - i else 2 ^ l)), fun _ => (a.kd i).a ^^^ (signed (a.kd i)).a, a.s⟩
def w0 : EWit := ⟨a0, a1, top - 9, top + 396, top - 4, 9, 27, 1, P.exg (dg 5), mk 6, mk 0, mk 7, 1, false, false, fun j => sg aA j (j == 0), (· + 1), 1, 1⟩
def w1 : EWit := ⟨b0, b1, top - 4, top, top, 0, 0, 2, mk 0, mk 0, mk 7, mk 0, 0, false, false, fun _ => sg aB 0 true, fun _ => 1, 0, 1⟩
def d0 := (tx.ds P x).headD ⟨true, true, 0, 0, Z, Z, Z, Z, Z, Z, Z, fun _ => Z⟩
def d1 := (tx.ds P x).tail.headD d0
def LL : List (List Qy) := [emptyQ :: (mintQ 0 0 mints ++ treeQ E 1 lay 0), EQ E 2 d0 w0, EQ E 2 d1 w1, tx.Q E P x, aA.qs E]
def Q (q : Qy) : Prop := q ∈ LL.flatten
theorem inQ (i : Nat) (h : i < LL.length := by decide) : All Q LL[i] := fun _ m => List.mem_flatten.2 ⟨_, List.getElem_mem h, m⟩
theorem chk : (LL.flatten.all fun p => LL.flatten.all fun q => (ev E p).a != (ev E q).a || p.2 == q.2) = true := by decide +kernel
theorem inj : Inj E Q := ⟨fun {p q} a b _ e => by
  have := List.all_eq_true.1 (List.all_eq_true.1 chk p a) q b; simpa [e] using this, fun _ _ e => absurd (congrArg D.d e) (by show ¬ (1 : K) = 0; decide)⟩
instance : Decidable (E.Vf a b c) := inferInstanceAs (Decidable (_ ∧ _))
instance : Decidable (Step E a b c d e f) := decidable_of_iff (_ ∧ _ ∧ _ ∧ _) ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun r => ⟨r.S1, r.S2, r.O, r.B⟩⟩
theorem r0 : ERel E 2 d0 w0 := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
  by decide +kernel, by decide +kernel, ⟨rfl, fun j l => by obtain rfl : j = 0 := by omega
                                                            decide +kernel⟩, by decide +kernel, by decide +kernel⟩
theorem r1 : ERel E 2 d1 w1 := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
  by decide +kernel, by decide +kernel, ⟨rfl, fun _ _ => rfl⟩, by decide +kernel, by decide +kernel⟩
theorem okTx : tx.OK E P Q 2 x :=
  ⟨by decide +kernel, by decide +kernel, List.forall_mem_cons.2 ⟨.inl ⟨d0, w0, r0, inQ 1, rfl⟩, List.forall_mem_singleton.2 (.inl ⟨d1, w1, r1, inQ 2, rfl⟩)⟩, fun _ c m => by cases m; decide +kernel, inQ 3⟩
theorem blocks : ∀ n < 64, ∃ s, Reach E P Q 2 s ∧ s.ctx = cx n ∧ s.filed = [] ∧ s.acc = [] ∧ s.fees = 0 ∧ ∀ i, lay i ∈ s.leaves
  | 0, _ =>
    have l : ∀ i, lay i ∈ [] ++ (mintQ 0 0 mints).map (ev E) := fun i => by unfold lay; split; exact .head _; exact .tail _ (.head _)
    ⟨_, .close (carry := 0) mints 0 lay (dg 0) .init (by decide) (by decide) (List.forall_mem_cons.2 ⟨by decide, List.forall_mem_singleton.2 (by decide)⟩) (by decide) (fun i => .inl (l i)) (inQ 0), rfl, rfl, rfl, rfl, l⟩
  | n + 1, h =>
    have ⟨s, r, c, f, a, z, l⟩ := blocks n (by omega)
    ⟨_, .close (carry := 0) [] 0 lay (dg (n + 1)) r (by rw [c, cx]; simp; omega) (by decide) nofun (by rw [z]; simp) (fun i => .inl (List.mem_append_left _ (l i)))
      (List.forall_mem_cons.2 ⟨inQ 0 (by decide) _ (.head _), fun q m => inQ 0 (by decide) q (.tail _ (List.mem_append_right _ m))⟩),
      by rw [c, cx, cx, List.range_succ (n := n + 1), List.map_append]; rfl, f, a, rfl, fun i => List.mem_append_left _ (l i)⟩
/-- the chain accepts the transaction -/
theorem paid : ∃ s, Reach E P Q 2 s ∧ s.acc = [(x, tx)] ∧ s.filed = nfs tx.cells :=
  have ⟨s, r, c, f, a, _⟩ := blocks 18 (by decide)
  ⟨_, .tx tx r (c ▸ okTx) (by decide +kernel) (by rw [f]; nofun), by rw [a, c]; rfl, (congrArg (· ++ nfs tx.cells) f).trans (List.nil_append _)⟩
def out (a : Act) (o : Bool) : Out := ⟨a.v', a.rcm', a.pk', a.s', o, dg 101, mk 100⟩
def pA (j := 0) : Press := ⟨aA.kd j, [aA], tx.toEff, 1, dg 4, 1, 1, fun _ => a0.n, fun _ => a1.n, fun _ => out a0 true, fun _ => out a1 false, 9, 27, aA⟩
instance : Decidable (Q q) := inferInstanceAs (Decidable (_ ∈ _))
instance : Decidable (Out.Is E Q a b c) := inferInstanceAs (Decidable (_ ∧ _))
instance : Decidable (Out.Own E Q a b) := by unfold Out.Own; infer_instance
theorem pOK (j) (l : j < 2) : (pA j).OK E P Q := have : (pA 0).OK E P Q := ⟨by decide +kernel, fun i c b e => by
    have : i = 0 := by have := bit_lt (n := 1) (by decide) b; omega
    subst this; cases e; decide +kernel, fun _ c m => by cases m; exact ⟨P.exg (dg 5), mk 6, by decide +kernel, rfl⟩, by decide +kernel,
    ⟨.head _, fun _ _ => (by decide +kernel : (out a0 true).Own E Q aA ∧ (out a1 false).Own E Q aA)⟩, by decide +kernel, ⟨aA, .head _, 0, by decide, rfl⟩, List.forall_mem_singleton.2 (inQ 4)⟩
  ⟨this.a1, this.a2, this.gate, this.rest, this.a3, this.a4, ⟨aA, .head _, j, l, rfl⟩, this.key.2⟩
theorem press_ok : (pA 0).OK E P Q := pOK 0 (by decide)
theorem hon (j) (l : j < 2) : Honest E P Q [pA 0, pA 1] (fun _ => False) (aA.kd j) x tx :=
  have v : ∀ j < 2, signed (aA.kd j) = ev E (msgQ ((pA 0).m P) 1) := by decide +kernel
  have b : ∀ k, (pA 0).m P = tx.m P x k → 1 = k ∧ dg 4 = (x.getD (tx.h - P.del k) (Z, Z)).2 := by decide +kernel
  ⟨fun _ _ e => .inl ⟨pA j, by rcases j with _ | _ | _ <;> simp <;> omega, rfl, pOK j l, e.1.trans (v j l)⟩,
   fun p m k e => by simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl <;> exact ⟨(b k e).1, rfl, (b k e).2⟩, fun _ => id⟩
/-- an honest key that has signed: the check accepts a signature under it -/
theorem honest : Honest E P Q [pA 0, pA 1] (fun _ => False) (aA.kd 1) x tx ∧ ∃ m s, E.Vf (aA.kd 1) m s := ⟨hon 1 (by decide), _, (sg aA 1 false).sig, rfl, rfl⟩
/-- the hypotheses of no_theft, for a note of 1000 under the 2-of-2 account, with one member leaked -/
theorem ex_theft : Inj E Q ∧ ∃ s, Reach E P Q 2 s ∧ Opens E Q nA ∧ nA.nf E ∈ s.filed ∧ nA.pol = aA.pol E ∧ All Q (aA.qs E) ∧ [0].length < aA.t.toNat ∧
    (∀ u ∈ s.acc, ∀ j < aA.n, j ∉ [0] → Honest E P Q [pA 0, pA 1] (fun _ => False) (aA.kd j) u.1 u.2) ∧ nA.val = 1000 :=
  have ⟨s, r, a, f⟩ := paid
  ⟨inj, s, r, by decide +kernel, by rw [f]; exact .head _, rfl, inQ 4, by decide, by rw [a]; exact List.forall_mem_singleton.2 fun j l _ => hon j l, by decide⟩
/-- the hypotheses of loss and no_gain, with one of the two cells pressed; the screen shows in 1000, kept 568, named 400, rest 5 -/
theorem ex_gain : Inj E Q ∧ tx.OK E P Q 2 x ∧ (∃ L, Cover E P Q x tx L ∧ [(1, 1)].Sublist L) ∧ (pA 0).OK E P Q ∧ (pA 0).On P x tx (1, 1) ∧ (pA 0).b = tx.unit P x ∧
    (pA 0).inn = 1000 ∧ (pA 0).kept = 568 ∧ (pA 0).named = 400 ∧ (pA 0).rest = 5 := by
  refine ⟨inj, okTx, ?_, press_ok, ⟨rfl, rfl, rfl, by decide +kernel⟩, rfl, by decide +kernel⟩
  obtain ⟨L, C⟩ := cover inj okTx
  obtain ⟨M, m, b⟩ := (C.cover 0).1 (by decide)
  obtain ⟨k, I, n, -, i, h⟩ := authority inj C m b (log := [pA 0, pA 1]) (att := fun _ => False) (a := aA) (leak := []) (N := nA) rfl (by decide +kernel) (.inl rfl) rfl (inQ 4) fun j l _ => hon j l
  obtain ⟨j, u, v⟩ := i (by decide)
  obtain ⟨p, mp, -, -, ⟨-, -, e, -⟩, -⟩ := (h j u).2 v
  have e : M.1 = 1 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at mp; rcases mp with rfl | rfl <;> exact e.symm
  exact ⟨_, C.relabel fun _ => 1, List.singleton_sublist.2 (List.mem_map.2 ⟨M, m, by rw [e]⟩)⟩
end SealedCell.CellToy
