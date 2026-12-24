import Ledger.Claims
/-! Runs at toy sizes with a concrete mixing function: honest payments pass and attacks are refused.
KernelNonVacuity proves that the calls of this chain are clean. -/
namespace PrunedLedger.ToySizeRuns
set_option maxRecDepth 100000
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
def P : Params := ⟨2, 100, 5, 2, 1, 6, 4, 4, 4⟩
theorem P_ok : P.Ok := by constructor <;> decide
def mix (x w : Nat) : Nat := ((x * 6364136223846793005 + w + 1442695040888963407) ^ 7) % (2 ^ 89 - 1)
def H : Hash Nat := fun t a => mix (a.foldl mix (mix t.ctorIdx a.length)) 17
def S : Scheme Nat := ⟨fun r => 7 * r + 1, fun r m => mix (7 * r + 1) m, fun a m s => s == mix a m⟩
theorem S_ok : S.Correct := fun _ _ => by simp [S]
def A := keys H S 1001
def B := keys H S 1002
def addr (K : Keys Nat) (k : Nat) : Nat := (K.full H k ⟨0, 0, 0, 0⟩).pk H
def pf (sk : Nat) (q : Req Nat) (z : Nat) (ch : WChain) (ℓ fee : Nat) : WForm :=
  pform P H S (keys H S sk) (sigKey H sk) q z [9] ch.pub ℓ fee
def rn (sk : Nat) (q : Req Nat) (z : Nat) : Run Nat := (plan P H (keys H S sk) q z id [9]).run
def outOf (R : Run Nat) (v : Nat) : Note Nat :=
  (((R.acts.find? fun a => !a.spend && a.N.v == v)).map (·.N)).getD ⟨0, 0, 0, 0⟩
abbrev Good (ch : WChain) : Prop := Wd P H ch ∧ WitS P H S ch

/-- a deposit of 60 on id 77: outputs 30, 20, 5 to A, change 5 less the fee -/
def q0 : Req Nat := ⟨[], [(addr A 0, 30), (addr A 1, 20), (addr A 0, 5)], addr A 2, 5, 3, -60, 77, [4], 9, [9]⟩
def Y0 := pf 1001 q0 1 [] 0 1
def c1 : WChain := [[Y0], [], [], [], [], []]
def n30 := outOf (rn 1001 q0 1) 30
def n20 := outOf (rn 1001 q0 1) 20
def n5 := outOf (rn 1001 q0 1) 5
/-- a payment over three cells, two epochs after birth -/
def q1 : Req Nat :=
  ⟨[(0, n30), (1, n20)], [(addr B 0, 25), (addr B 1, 10), (addr A 0, 7)], addr A 3, 6, 4, 2, 0, [], 5, [9]⟩
def Y1 := pf 1001 q1 2 c1 6 1
def c2 : WChain := c1 ++ [[Y1]]
example : Eq (α := Bool) true (q0.Ok P H A ∧ q1.Ok P H A ∧ (rn 1001 q0 1).Ok P H ∧ (rn 1001 q1 2).Ok P H) := by decide +kernel
example : Eq (α := Bool) true (Good c1 ∧ Good c2 ∧ Y1.eff.c = 3 ∧ Y1.e = 2 ∧ (Y1.spends.map (·.2.reads.length)) = [2, 2]) := by decide +kernel
example : Eq (α := Bool) true (pool c2.pub = 56 ∧ val (·.v) (unspent H c2) = 56) := by decide +kernel
example : Eq (α := Bool) true (Due P H A q1 (plan P H A q1 2 id [9]) c1.pub 6 1) := by decide +kernel
example : Eq (α := Bool) true (prove P H A (plan P H A q1 2 id [9]) (psig P H S A (sigKey H 1001) q1 2 [9]) c1.pub 6 1 = some Y1) := by decide +kernel
example : Eq (α := Bool) true (Accept P H A c1.pub 0 n30 ∧ ¬ Accept P H A c2.pub 0 n30 ∧ Accept P H B c2.pub 0 (outOf (rn 1001 q1 2) 25)) := by decide +kernel
example : Eq (α := Bool) true (NoForgery H S [rn 1001 q0 1, rn 1001 q1 2] A.avk Y1 ∧ ¬ NoForgery H S [rn 1001 q0 1] A.avk Y1) := by decide +kernel
/-! Proving again under the same signature. The first example says only that the version at a later
anchor is valid exactly if its reads fit the age cap K = 4, and not which of the two is the case.
The second exhibits a valid version with another anchor, epoch and fee. -/
example : Eq (α := Bool) true (Good (c1 ++ [[], [], [pf 1001 q1 2 (c1 ++ [[], []]) 8 4]]) = ((pf 1001 q1 2 (c1 ++ [[], []]) 8 4).vw.all
  fun w => (w.ev.map (·.reads.length)).sum ≤ 4)) := by decide +kernel
example : Eq (α := Bool) true (Good (c1.take 5 ++ [[pf 1001 q1 2 c1 4 4]]) ∧ (pf 1001 q1 2 c1 4 4).sw = Y1.sw ∧ (pf 1001 q1 2 c1 4 4).e = 1) := by decide +kernel
/-! sweep from the seed -/
example : Eq (α := Bool) true (Good (c2 ++ [[pf 1001 (sweep P 0 n5 (addr A 0) 7) 3 c2 7 0]])) := by decide +kernel

/-! ## Refused attacks -/
def q2 : Req Nat := sweep P 0 n30 (addr B 0) 12
/-! second spend: in the same block, the next blocks (N4), and after pruning (V8) -/
example : Eq (α := Bool) true (¬ N4 P (c1 ++ [[Y1, pf 1001 q2 5 c1 6 0]] : WChain).pub) := by decide +kernel
example : Eq (α := Bool) true (Good (c1 ++ [[pf 1001 q2 5 c1 6 0]]) ∧ ¬ N4 P (c2 ++ [[pf 1001 q2 5 c2 7 0]] : WChain).pub) := by decide +kernel
example : Eq (α := Bool) true ((List.range 5).all fun k => let c := c2 ++ List.replicate k []
  (List.range (c.length + 1)).all fun ℓ => ¬ WitV P H (c ++ [[pf 1001 q2 5 c ℓ 0]])) := by decide +kernel
example : Eq (α := Bool) true (let c := c2 ++ [[], [], []]; Rules P (c ++ [[pf 1001 q2 5 c 10 0]] : WChain).pub ∧
  ¬ V8 P H ((pf 1001 q2 5 c 10 0).inst P 0 0) ((pf 1001 q2 5 c 10 0).v 0)) := by decide +kernel
/-! replay of a deposit: only N6 refuses it -/
example : Eq (α := Bool) true (WitV P H (c1 ++ [[pf 1001 q0 1 c1 6 1]]) ∧ ¬ N6 (c1 ++ [[pf 1001 q0 1 c1 6 1]] : WChain).pub) := by decide +kernel
/-! inflation: the ring does not close -/
example : Eq (α := Bool) true (¬ WitV P H (c1 ++ [[pf 1001 { q1 with w := 7 } 2 c1 6 1]]) ∧ ¬ WitV P H (c1 ++ [[pf 1001 { q1 with vb := 3 } 2 c1 6 1]])) := by decide +kernel
/-! a note that was never made -/
example : Eq (α := Bool) true (¬ WitV P H (c1 ++ [[pf 1001 (sweep P 0 { n30 with v := 31 } 1 6) 5 c1 6 0]])) := by decide +kernel
/-! a ring without a ground, with or without a clearing cell -/
def q3 : Req Nat := ⟨[], [(addr B 0, 0)], addr B 0, 0, 0, 0, 0, [], 9, []⟩
example : Eq (α := Bool) true (¬ WitV P H (c1 ++ [[pf 1002 q3 5 c1 6 0]])) := by decide +kernel
example : Eq (α := Bool) true (¬ WitV P H (c1 ++ [[pf 1002 { q3 with outs := [(1, 0), (2, 0)] } 5 c1 6 0]])) := by decide +kernel
/-! wrong signature, wrong signer, other memo, fee over the cap, late epoch, stale anchor -/
example : Eq (α := Bool) true (¬ WitS P H S [[{ Y1 with sw := Y1.sw.map fun s => { s with sig := s.sig + 1 } }]]) := by decide +kernel
example : Eq (α := Bool) true (¬ WitS P H S [[{ Y1 with sw := Y1.sw.map fun s =>
  { s with avk := B.avk, sig := S.sign (sigKey H 1002) (msg H (Y1.eff.tx H) 0 3) } }]]) := by decide +kernel
example : Eq (α := Bool) true (¬ WitS P H S [[{ Y1 with eff := { Y1.eff with memo := [8] } }]]) := by decide +kernel
example : Eq (α := Bool) true (¬ WitV P H (c1 ++ [[pf 1001 q1 2 c1 6 5]]) ∧ ¬ WitV P H (c1 ++ [[pf 1001 { q1 with eb := 1 } 2 c1 6 1]])) := by decide +kernel
example : Eq (α := Bool) true (¬ WitV P H (c1 ++ [[pf 1001 q1 2 c1 4 1]])) := by decide +kernel
/-! the device refuses a false value, a foreign key, a cut range and each clause of its check -/
example : Eq (α := Bool) true (let R := rn 1001 q1 2
  ¬ Run.Ok P H { R with avk := B.avk } ∧ ¬ Run.Ok P H { R with hi := 2, cells := R.cells.take 2 } ∧
  ¬ Run.Ok P H { R with cells := R.cells.map fun c => { c with acts := c.acts.map fun a => { a with N := { a.N with v := 1 } } } }) := by decide +kernel
example : Eq (α := Bool) true (let R := rn 1001 { q1 with vb := 1 } 2; R.D1 P H ∧ ¬ R.D2) := by decide +kernel
example : Eq (α := Bool) true (let c : DCell Nat := { (default : DCell Nat) with acts := [⟨true, n5, 0⟩] }
  ¬ Run.D2 ⟨0, ⟨3, 9, 0, [], [], []⟩, 0, 1, [c]⟩ ∧ ¬ Run.D2 ⟨0, ⟨3, -1, 7, [], [], []⟩, 0, 1, [(default : DCell Nat)]⟩) := by decide +kernel
end PrunedLedger.ToySizeRuns
