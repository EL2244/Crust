import LedgerSpec.PrunedValidator
import HostPrograms.Serialiser
import ExecutableRuns.HashInstances
/-! Random connects and disconnects, pruned against full; plants 1-5 weaken the pruned node. -/
open PrimeDesign PrimeDesign.PrunedValidator
def En : Env := ⟨RunHarness.toyH 0, fun _ _ _ _ => true⟩
def rn (i j : Nat) : Nat := (RunHarness.toyH 5 (.prf, [num i, num j])).toNat
def tx (c : Cfg) (seen : List (Nat × W)) (i j : Nat) : Tx := let w := num (1 + rn i (j + 1) % 60)
  ⟨⟨⟨if rn i (j + 2) % 3 = 0 then [⟨num (rn i (j + 3) % 400), 1, 0, []⟩] else [], [], [], 0, true, 0, [], num (i * 8 + j), []⟩, [], rn i (j + 5) % 2, w⟩,
    if rn i (j + 2) % 3 = 0 then [[]] else [], some ⟨(seen.getD (rn i (j + 4) % 14) default).2, ((name c .tg [w]).run En).getD 0, [], []⟩⟩
def run (c : Cfg) (d p seed : Nat) : String := Id.run do
  let al := fun (_ _ : W) (_ : Str) => true
  let some v0 := (forget c (histFile c) al []).run En | return "x"
  let some n0 := (start c).run En | return "x"
  let mut vs := [v0]; let mut n := n0; let mut k := 0; let mut st := (0, 0, 0, 0); let mut bad := 0; let mut mx := 0
  for t in [0:400] do
    let i := seed * 1000 + t; let v := vs.headD v0
    if rn i 0 % 7 = 0 then
      for _ in [0:min (if p = 5 then min (vs.length - 1) (d + 1) else k) (1 + rn i 9 % (d + 1))] do
        if c.ep (n.now.len - 1) < c.ep n.now.len then st := (st.1, st.2.1, st.2.2.1, st.2.2.2 + 1)
        let m := n.off
        n := if p = 2 then { m with log := n.log } else if p = 3 then { m with now.fr := n.now.fr }
          else if p = 4 then { m with now.lo := n.now.lo } else m
        vs := vs.tail; k := k - 1; st := (st.1, st.2.1, st.2.2.1 + 1, st.2.2.2)
    else
      let s := Wire.enc ((List.range (rn i 8 % 4)).map fun j => tx c v.st.seen i (10 * j + 10))
      match (onto c _ al v s).run En, (n.on c al d s).run En with
      | some w, some y =>
        if w.owed ≠ v.owed ++ y.2 ∨ w.st.a ≠ y.1.now.a ∨ w.ch.pool ≠ y.1.now.pool then bad := bad + 1
        vs := w :: vs; n := if p = 1 then { y.1 with log := y.1.log.take (2 * 2 ^ c.lgE) } else y.1
        k := min (k + 1) d; st := (st.1 + 1, st.2); mx := max mx n.log.length
      | none, none => st := (st.1, st.2.1 + 1, st.2.2)
      | _, _ => bad := bad + 1
  return s!"plant {p} seed {seed} dj {c.dj}: taken {st.1} refused {st.2.1} dropped {st.2.2.1} over seams {st.2.2.2} height {n.now.len} log<= {mx} MISMATCH {bad}"
def main : IO Unit := do
  for p in [0:6] do for s in [1:4] do for c in [Cfg.toy, { Cfg.toy with dj := 4 }] do IO.println (run c 3 p s)
