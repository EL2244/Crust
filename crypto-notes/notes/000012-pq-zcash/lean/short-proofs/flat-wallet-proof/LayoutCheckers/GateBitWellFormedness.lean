import LayoutCheckers.GateBitRowChecker
/-! What the verifier's sets, groups and pulls take for granted. Used in no proof. -/
namespace LayoutChecks
open CompiledCircuits
/-- r0 = first data row; nx public words -/
def wfB (B : DB) (Cn r0 : Nat) (nx := 4) : Bool := let d := B.d; let C := 2 ^ d.kb; let ys := List.range C
  let cell := fun x => x / 1024 < Cn ∧ r0 ≤ x % 1024 ∧ x % 1024 < d.RD; let vw := fun u => u ≠ 63 ∧ u < if B.sel then 68 else 64
  let lev := fun q : List Nat => (q[0]! + 1) % 2 ^ 32
  let gs := B.LW.zipIdx.flatMap fun q => ((List.range 3).filter (q.1[33 + ·]! ≠ 0)).flatMap fun t =>
    (List.range (cps B q.1)).map fun y => (q.1[30 + t]! + 1024 * y, lev q.1, q.2, decide (y = 0 ∧ q.1[2]! = 1))
  let gm := Std.HashMap.ofList gs; let bm := Std.HashMap.ofList (B.BT.map fun q => (q[3]!, q[4]!, q[5]!))
  let cpy := fun x => bm[x]?.any fun c => c.1 / 1024 % C = 0 ∧ ys.all fun y => bm[x + 1024 * y]? = some (c.1 + 1024 * y, c.2)
  let ent := fun (rep : Bool) (lt : Nat → Nat → Bool) (x sh : Nat) => (sh = 0 || rep && x / 1024 % C = 0) &&
    (cell x || x = 1024 * Cn && sh = 0 || (if sh = 0 then bm.contains x else cpy x) || gm[x]?.any fun g => lt g.1 g.2.1 && (sh = 0 || g.2.2))
  let rb := Std.HashMap.ofList (B.RB.map (·, ()))
  decide (d.NB ≤ 2 ^ d.NI ∧ d.RD ≤ 1024 ∧ Cn % C = 0 ∧ d.NB % C = 0 ∧ d.kb ≤ d.NI ∧ gm.size = gs.length ∧ bm.size = B.BT.length ∧ rb.size = B.RB.length) &&
  d.RF.all (fun x => cell (1024 * (x >>> 24 % 65536) + x >>> 40) ∧ vw (x / 65536 % 256) ∧ x % 65536 < d.NB) && d.CN.all (fun x => vw (x.1 / 65536) ∧ x.1 % 65536 < d.NB) &&
  (bkt d.NB (· % 65536) d.RF).all (·.Nodup) && (bkt d.NB (·.1 % 65536) d.CN).all (·.Nodup) &&
  gs.all (fun g => Cn < g.1 / 1024 ∧ g.1 < 2 ^ 27 ∧ !bm.contains g.1 ∧ (g.2.2.2 → g.1 / 1024 % C = 0)) &&
  B.BT.all (fun q => Cn < q[3]! / 1024 ∧ q[3]! < 2 ^ 27 ∧ cell q[4]! ∧ q[5]! < 60) &&
  B.RB.all (fun x => x[0]! < d.NB ∧ 44 ≤ x[4]! ∧ x[4]! < 71 ∧ x[1]! = vwd x[4]! ∧ vw x[1]! ∧ x[5]! = 0 ∧ bm.contains x[3]! ∧ (x[0]! % C = 0 ∧ x[3]! / 1024 % C = 0 ∧
    ys.all (fun y => rb.contains [x[0]! + y, x[1]!, x[2]!, x[3]! + 1024 * y, x[4]!, 0]) → cpy x[3]!)) &&
  B.LW.zipIdx.all (fun (q, i) => let f := fun lt j => j < B.RL.size && (B.RL.getD j []).all fun e => ent (q[2]! = 1) lt (1024 * (e.1 / 2048) + e.1 % 1024) (e.1 / 1024 % 2)
    decide (lev q < 4 ∧ q[2]! < 2 ∧ q[4]! ≤ 8 ∧ (lev q = 0 → q[4]! = 0)) && f (fun l j => l < lev q ∨ l = lev q ∧ j < i) q[29]! &&
    (List.range q[4]!).all fun k => q[5 + k]! < 8 && f (fun l _ => l < lev q) q[13 + k]! && f (fun l _ => l < lev q) q[21 + k]!) &&
  [0, 1, 2].all (fun l => ([1, 0].foldl (fun a p => ((B.LW.filter fun q => q[0]! = l ∧ q[2]! = p ∧ q[4]! ≠ 0).foldl (fun (a, s) q =>
    let n := ((List.range q[4]!).map fun k => let u := q[5 + k]!; u % 2 + u / 2 % 2 + u / 4).sum
    let (m, s) := if s + n > 63 then (a.1 + cps B q, 0) else (a.1, s)
    ((m, a.2 && q[1]! + cps B q = m && q[3]! = s && m ≤ 2 ^ d.NI), s + n)) (a, 63)).1) (0, true)).2) &&
  d.rows.all fun q => decide (q.I < 2 ^ d.NI ∧ (if q.kind < 3 then q.slot < (if q.kind < 2 then 38 else 44) else
    q.kind = 3 ∧ q.slot < nx ∧ q.I = 0 ∧ !q.rep ∧ q.e.all fun x => x.2.2.2.drop 1 = [0, 0]) ∧ (q.rep → q.I % C = 0)) &&
    q.e.all fun x => x.2.1 < 1024 && ent q.rep (fun _ _ => true) (1024 * x.1 + x.2.1) x.2.2.1
end LayoutChecks
