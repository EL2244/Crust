import UnpinnedLevels.ExecutableRootVerifier
import RecursiveGate.VerifierSizes
import RecursiveGate.FastCompression
import RecursiveNode.Keys
/-! Check from the files that the key hashes: verifiers, the node's record and its test. -/
namespace RecursiveGate.RootCheck
open CompiledCircuits LedgerRules.BackendDecider LedgerRules.ChainCircuits LedgerRules.RecursiveRows RecursiveVerifier.NodeText
variable (key : W4) (k : ByteArray) (S : Array LedgerRules.BackendDecider.Sp)
def rowOf (i : Nat) : LedgerRules.BackendDecider.Sp := (S.find? (·.id = i)).getD ⟨0, 0, 0, 0, 0, #[], .empty⟩
/-- the verifier of an id at a rank -/
def vr (i rank : Nat) : Vr := let e := (rowOf S i).e; vrK k (kf2 (keys (encW key) (e[6]! / 2 ^ 32) rank)) e
def vfS (h : Orc) (V : Nat → Nat → Vr) (i rank : Nat) : Leaf.Dg → List UInt8 → Bool := let s := rowOf S i; vf h k (V i rank) (files S) (encW key) (dimB S s.ib) s.ib i rank
/-- header words; bytes of an object -/
def hw (i : Nat) : Nat := let s := rowOf S i; 10 + 3 * nA (files S) (dimB S s.ib) s.ib
def bytesOf (i : Nat) : Nat := 8 * (hw S i - 10 + (vr key k S i 0).y.2.ev.countP fun | .p _ => true | _ => false)
variable (top one many : Nat)
def rgy : Rgy := ⟨encW key, FrameRows.kA, hw S top, (rowOf S top).r1 - 2, bytesOf key k S one, bytesOf key k S top, top⟩
/-- the record g fits the row of id i at the rank r -/
def topB (g : Rgy) (i r : Nat) : Bool := let s := rowOf S i; S.any (·.id = i) && !s.wide && (g.key = encW key ∧ g.n = hw S i ∧ 128 < g.n ∧ g.n ≤ 256 ∧ s.ib ≠ 0 ∧ s.r0 ≤ r ∧ r = s.r1)
/-- the three ids; the forms differ in length -/
def rootB : Bool := let g := rgy key k S top one; topB key S g top (g.rk + 2) && topB key S g one (g.rk + 1) && topB key S g many (g.rk + 1) && (bytesOf key k S many = g.pool ∧ g.blk < g.pool)
/-- the same verifiers, three of them built once -/
def tab3 (V : Nat → Nat → Vr) (r : Nat) : List (Nat × Nat × Vr) := [(top, r + 2), (one, r + 1), (many, r + 1)].map fun x => (x.1, x.2, V x.1 x.2)
def look3 (t : List (Nat × Nat × Vr)) (V : Nat → Nat → Vr) (i r : Nat) : Vr := match t.find? fun x => x.1 = i ∧ x.2.1 = r with | some y => y.2.2 | none => V i r
theorem look3_eq (V r) : look3 (tab3 top one many V r) V = V := funext fun i => funext fun q => by
  unfold look3; split
  next y e => obtain ⟨_, -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some e); have := List.find?_some e; simp only [decide_eq_true_eq] at this; rw [← this.1, ← this.2]
  rfl
def checkT (h : Orc) (o : LedgerRules.Ops W4) (g : Rgy) (t : List (Nat × Nat × Vr)) (blk : Bool) (s e : List UInt8) : Bool := check h e o g one many (vfS key k S h (look3 t (vr key k S))) blk s
/-- CHECK: statement bytes s, object bytes e, pool or block form, real BLAKE3 -/
def Check (o : LedgerRules.Ops W4) : Bool → List UInt8 → List UInt8 → Bool := let g := rgy key k S top one; checkT key k S one many (xof cF) o g (tab3 top one many (vr key k S) g.rk)
end RecursiveGate.RootCheck
