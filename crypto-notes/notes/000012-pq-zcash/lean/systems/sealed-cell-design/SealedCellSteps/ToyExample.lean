import SealedCellSteps.EndToEnd
/-! The chain of Blake3Chain.lean in small, for variants of the model that need many evaluations: a toy hash with no collision on the evaluated inputs, and a toy signature check that accepts one fixed message for each key; two mints, then one sealed transaction of two cells:
a 2-of-2 account in class 1 (Au0, Au) and a single account in class 0 (NULL, Au), joined by J and an idle Au, bumped to rung 1. -/
set_option maxRecDepth 100000
set_option synthInstance.maxSize 4000
namespace SealedCell.SealedToy
open TowerField Leaf
def dg (n : Nat) : Dg := ⟨n64 n, 0, 0, 0⟩
def mk (n : Nat) : Mask := (dg n, Z, Z)
def E : Env := ⟨fun d m => ⟨n64 (m.foldl (fun a w => (a * a + 1000003 * w.toNat + 7) % 2305843009213693951) d.length), 0, 0, 1⟩, fun s => s.1, fun a b c l => (a, Cell.xorD b c, l),
  fun kd msg _ => msg = ⟨if kd = dg 50 then 1405312291761270959 else 1091934541063101509, 0, 0, 1⟩, 1, 1⟩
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
def w0 : PWit := ⟨{ act nA (false, nB.lam E) 595 300 with pk' := ev E (com2 E "pk" (nA.pkM E) nA.sbl) }, act (note aA 110 0 0 false) (false, Z) 400 310, top - 7, top + 398, top - 2, 7, 21, P.exg (dg 5), mk 6, mk 0, mk 7, mk 8⟩
def w1 : PWit := ⟨act nB (true, nA.lam E) 498 320, act (note aB 210 0 0 false) (false, Z) 0 330, top - 2, top, top, 0, 0, mk 0, mk 0, mk 7, mk 0, mk 9⟩
def oc (a : Act) := ev E (com2 E "cm" (cmM a.v' (a.n.nf E) a.rcm' a.pk') a.s')
def cl (w : PWit) (lk : Dg) : Cl := ⟨w.a0.n.nf E, w.a1.n.nf E, oc w.a0, oc w.a1, ev E (com2 E "rk" (w.a0.n.pol.l ++ w.a1.n.pol.l) w.srk), lk⟩
def tx : Tx := ⟨⟨[cl w0 (ev E (fgQ (ev E (cvQ E 7 w0.s1)) (ev E (cvQ E 21 w0.s2)))), cl w1 (ev E (cvQ E (top - 2) (mk 7)))], 8, 0, 0, 0, [], 0⟩, 1, dg 5, ev E (cvQ E 21 w0.s2)⟩
def st (n : Nat) : Led := { ctx := (List.range (n + 1)).map fun i => (tree E 1 lay 0, dg i), leaves := (mintQ 0 0 mints).map (ev E), pool := 1500 }
def x := (st 18).ctx
def sg (a : Acct) (i : Nat) (nw : Bool) (msg : Dg) : Sg := ⟨true, nw, a.t, a.kr E, a.kd i, a.uw i,
  fun l => (l == 0 && i == 1, ktree E (fun i => ev E (a.leaf i)) l (if l = 0 then 1 - i else 2 ^ l)), fun _ => (a.kd i).a ^^^ msg.a, a.s⟩
def mA := ev E (msgQ (tx.m P x 1) 1)
def mB := ev E (msgQ (tx.m P x 0) 2)
def ok (a : Acct) (n l : Nat) : Ok := ⟨n, l, ⟨a.pol E, Z, Z, Z⟩⟩
def uA : AWit := ⟨Z, ev E (okQ mA (ok aA 1 1)), mA, tx.m P x, 1, tx.rks, false, true, true, false, 0, 1, ok aA 1 1, ok aA 0 2, sg aA 1 false mA, fun _ => (aA.pol E, aA.pol E, mk 8)⟩
def uB : AWit := ⟨Z, Z, mB, tx.m P x, 0, tx.rks, false, false, true, false, 0, 2, .empty, ok aB 0 1, sg aB 0 true mB, fun _ => (aB.pol E, aB.pol E, mk 9)⟩
def uJ : JWit := ⟨Z, Z, uA.M E, uA.R E, 1, 2⟩
def uF : AWit := { uB with p := ev E (tx.bQ E P x), onp := true, cl := false, cov := 3, s' := .empty, g := { uB.g with act := false } }
def d0 := (tx.ds P x).headD ⟨true, true, 0, Z, Z, Z, Z, Z, Z, Z, Z⟩
def d1 := (tx.ds P x).tail.headD d0
def LL : List (List Qy) := [emptyQ :: (mintQ 0 0 mints ++ treeQ E 1 lay 0), emptyQ :: ([] ++ treeQ E 1 lay 0), PQ E d0 w0, PQ E d1 w1, au0Q E mA [(sg aA 0 true mA, ok aA 1 1)] (ok aA 1 1),
  uA.Q E, uB.Q E, uJ.Q E, uF.Q E, tx.Q E P x, (sealT E P [(x, tx)]).qs E, [auQ (ev E (tx.aQ E P x))], aA.qs E, aB.qs E]
def Q (q : Qy) : Prop := q ∈ LL.flatten
theorem inQ (i : Nat) (h : i < LL.length := by decide) : All Q LL[i] := fun _ m => List.mem_flatten.2 ⟨_, List.getElem_mem h, m⟩
theorem chk : (LL.flatten.all fun p => LL.flatten.all fun q => (ev E p).a != (ev E q).a || p.2 == q.2) = true := by decide +kernel
theorem inj : Inj E Q := ⟨fun {p q} a b _ e => by
  have := List.all_eq_true.1 (List.all_eq_true.1 chk p a) q b; simpa [e] using this, fun _ _ e => absurd (congrArg D.d e) (by show ¬ (1 : K) = 0; decide)⟩
deriving instance DecidableEq for Ok
instance : Decidable (E.Vf a b c) := inferInstanceAs (Decidable (_ = _))
instance : Decidable (SgRel E a b c d) := by unfold SgRel; infer_instance
instance : Decidable (Ok.rng a) := by unfold Ok.rng; infer_instance
instance : Decidable (Step E a b c d e f) := decidable_of_iff (_ ∧ _ ∧ _ ∧ _) ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun r => ⟨r.S1, r.S2, r.O, r.B⟩⟩
instance : Decidable (PRel E a b) := decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _) ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun r => ⟨r.start, r.act0, r.act1, r.rk, r.fin⟩⟩
theorem p0 : PRel E d0 w0 ∧ PRel E d1 w1 := by decide +kernel
theorem bits {m : Nat} {p : Nat → Prop} (l : m < 2 ^ 2) (h : ∀ i < 2, m.testBit i → p i) : ∀ i, m.testBit i → p i := fun i b => h i (bit_lt l b) b
theorem oA : ObjA E Q (ev E (uA.out E)) := .au (.au0 (l := [(sg aA 0 true mA, ok aA 1 1)]) ⟨by decide +kernel, rfl⟩ (inQ 4))
  ⟨fun _ => rfl, rfl, ⟨rfl, by decide⟩, by decide +kernel, fun _ => ⟨rfl, by decide, rfl, rfl, bits (by decide) (by decide +kernel)⟩⟩ (inQ 5)
theorem oB : ObjA E Q (ev E (uB.out E)) := .au .null ⟨nofun, rfl, rfl, by decide +kernel, fun _ => ⟨rfl, by decide, rfl, rfl, bits (by decide) (by decide +kernel)⟩⟩ (inQ 6)
theorem oF : ObjA E Q (ev E (tx.aQ E P x)) := ObjA.au (w := uF) (.j (w := uJ) oA oB ⟨rfl, rfl, by decide, by decide, rfl⟩ (inQ 7)) ⟨fun _ => rfl, ⟨rfl, by decide⟩, rfl, rfl, nofun⟩ (inQ 8)
theorem okTx : tx.OK E P Q (ObjA E Q) x :=
  ⟨by decide +kernel, by decide +kernel, .inr ⟨[(x, tx)], .head _, .sn (.sn (.p (.inl ⟨d0, _, p0.1, inQ 2, rfl⟩)) (.p (.inl ⟨d1, _, p0.2, inQ 3, rfl⟩)) (inQ 10 (by decide) _ (.tail _ (.head _))))
    (.au oF (inQ 11 (by decide) _ (.head _))) (inQ 10 (by decide) _ (.head _)), inQ 10, inQ 11 (by decide) _ (.head _)⟩, fun _ c m => by cases m; decide +kernel, inQ 9⟩
theorem layIn (N) (i) : lay i ∈ (mintQ 0 0 mints).map (ev E) ++ N ∨ lay i = ev E emptyQ := .inl (List.mem_append_left _ (by unfold lay; split; exact .head _; exact .tail _ (.head _)))
def out (a : Act) (o : Bool) : Out := ⟨a.v', a.rcm', a.pk', a.s', o, dg 101, mk 100⟩
def pA (j := 0) : Press := ⟨aA.kd j, [aA], tx.toEff, 1, dg 4, 1, 1, fun _ => w0.a0.n, fun _ => w0.a1.n, fun _ => out w0.a0 true, fun _ => out w0.a1 false, 7, 21, aA⟩
instance : Decidable (Q q) := inferInstanceAs (Decidable (_ ∈ _))
instance : Decidable (Out.Is E Q a b c) := inferInstanceAs (Decidable (_ ∧ _))
instance : Decidable (Out.Own E Q a b) := by unfold Out.Own; infer_instance
theorem pOK (j) (l : j < 2) : (pA j).OK E P Q := have : (pA 0).OK E P Q := ⟨by decide +kernel, fun i c b e => by
    have : i = 0 := by have := bit_lt (n := 1) (by decide) b; omega
    subst this; cases e; decide +kernel, fun _ c m => by cases m; exact ⟨w0.s1, w0.s2, by decide +kernel, rfl⟩, by decide +kernel,
    ⟨.head _, fun _ _ => (by decide +kernel : (out w0.a0 true).Own E Q aA ∧ (out w0.a1 false).Own E Q aA)⟩, by decide +kernel, ⟨aA, .head _, 0, by decide, rfl⟩, List.forall_mem_singleton.2 (inQ 12)⟩
  ⟨this.a1, this.a2, this.gate, this.rest, this.a3, this.a4, ⟨aA, .head _, j, l, rfl⟩, this.key.2⟩
theorem hon : ∀ j < 2, Honest E P Q [pA 0, pA 1] (fun _ => False) (aA.kd j) x tx := fun j l =>
  have v : ∀ j < 2, (⟨if aA.kd j = dg 50 then 1405312291761270959 else 1091934541063101509, 0, 0, 1⟩ : Dg) = ev E (msgQ ((pA 0).m P) 1) := by decide +kernel
  have b : ∀ k, (pA 0).m P = tx.m P x k → 1 = k ∧ dg 4 = (x.getD (tx.h - P.del k) (Z, Z)).2 := by decide +kernel
  ⟨fun _ _ e => .inl ⟨pA j, by rcases j with _ | _ | _ <;> simp <;> omega, rfl, pOK j l, e.trans (v j l)⟩,
   fun p m k e => by simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl <;> exact ⟨(b k e).1, rfl, (b k e).2⟩, fun _ => id⟩
end SealedCell.SealedToy
