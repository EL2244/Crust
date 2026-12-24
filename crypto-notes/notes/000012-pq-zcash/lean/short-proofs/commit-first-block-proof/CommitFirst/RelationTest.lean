import CommitFirst.DumpRelationDefinition
import LayoutCheckers.GateBitRowChecker
/-! An executable test of RelF on given cells (tables in the place of the recursions). -/
set_option autoImplicit false
namespace CommitFirst
open TowerField RowChecker CompiledCircuits LayoutChecks
variable (b : ByteArray) (d : Dp) (L : Array (List Nat)) (W : Nat → K)
def invPI : Array (List Nat) := bkt 17152 (fun i => 6400 + wd b (d.o + i)) (List.range 10432)
def memo {α : Type} (f : Nat → α) (a : Array α) (u : Nat) : α := match a[u]? with | some y => y | none => f u
def nv (a : Array Bool) (c : Nat) : Bool := if c ≤ 4096 then false else if c ≤ 21248 then let j := c - 4097
    xr ((L.getD j []).map fun i => (W (cw (i / 64))).getLsbD (i % 64)) ^^ (decide (44 ≤ j / 64 ∧ j / 64 < 71 ∧ vwd (j / 64) < 64) && (W (vwd (j / 64))).getLsbD (j % 64))
  else memo (fun _ => nodeF b d W c) a (c - 21249)
def nodesT : Nat → Array Bool
  | 0 => #[]
  | n + 1 => let a := nodesT n; let x := wd b (d.DG[0]! + n + 1); let g := fun i => if f3 x i < 21249 + n then nv b d L W a (f3 x i) else false
    a.push (g 0 ^^ g 1 ^^ g 2)
def rowT (a : Array Bool) (p : Nat) : Bool := let n := fun k => nv b d L W a (dg b d 0 k p); let k := n 3; ((n 0 ^^ k) && (n 1 ^^ k)) ^^ (n 2 ^^ k)
/-- all rows hold; o_0..7 -/
def instT : Bool × List K := let a := nodesT b d L W (min (wd b d.DG[0]!) 100000)
  ((List.range 11584).all fun p => !isRow p || !rowT b d L W a p, (List.range 8).map fun t => (BitVec.ofBoolListLE ((List.range 64).map fun z => rowT b d L W a (OPF t z))).cast (by simp))
def relT (B : DB) (Cn : Nat) (v x : Nat → K) : Bool := let d := B.d; let n := 2 ^ d.NI; let L := invPI b d
  let A1 := bkt n (· % 65536) d.RF; let A2 := bkt n (·.1 % 65536) d.CN; let A3 := bkt n (·[0]!) B.RB; let A := buckets d.kb (132 * n) d.rows
  let R := (Array.range n).map fun I => let f := WF { B with d := dI d A1 A2 I, RB := A3.getD I [] } Cn v I; instT b d L (memo f ((Array.range 256).map f))
  let w := fun j => if j < 2 ^ 30 then v j else (memo (fun I => instT b d L (WF B Cn v I)) R ((j - 2 ^ 30) / 8)).2.getD ((j - 2 ^ 30) % 8) 0
  v (1024 * Cn) = 1#64 && B.BT.all (fun q => v q[3]! = bitK ((v q[4]!).getLsbD q[5]!)) && R.all (·.1) &&
    (List.range n).all (fun I => (instB b B (fun k sl I => (A.getD (key d.kb k sl I) []).flatMap (atF d.kb k sl I)) I).all fun r => dotv w r.ps = lcv w r.c) &&
    (List.range 4).all fun i => lcv v (G d 3 i 0) = kT (x i)
end CommitFirst
