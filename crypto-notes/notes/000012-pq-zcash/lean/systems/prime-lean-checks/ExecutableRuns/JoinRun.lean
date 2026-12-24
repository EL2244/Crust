import LedgerSpec.PrunedValidator
import HostPrograms.Serialiser
import ExecutableRuns.HashInstances
/-! Join at every height on true, shifted and false data; then the next 12 offers against the full node. -/
open PrimeDesign PrimeDesign.PrunedValidator
def En : Env := ⟨RunHarness.toyH 0, fun _ _ _ _ => true⟩
def rn (i j : Nat) : Nat := (RunHarness.toyH 5 (.prf, [num i, num j])).toNat
def tx (c : Cfg) (seen : List (Nat × W)) (i j : Nat) : Tx := let w := num (1 + rn i (j + 1) % 60)
  ⟨⟨⟨if rn i (j + 2) % 3 = 0 then [⟨num (rn i (j + 3) % 400), 1, 0, []⟩] else [], [], [], 0, true, 0, [], num (i * 8 + j), []⟩, [], rn i (j + 5) % 2, w⟩,
    if rn i (j + 2) % 3 = 0 then [[]] else [], some ⟨(seen.getD (rn i (j + 4) % 14) default).2, ((name c .tg [w]).run En).getD 0, [], []⟩⟩
def run (c : Cfg) (seed : Nat) : String := Id.run do
  let al := fun (_ _ : W) (_ : Str) => true
  let some v0 := (forget c (histFile c) al []).run En | return "x"
  let offer := fun (v : View (histFile c)) i => Wire.enc ((List.range (rn i 8 % 3)).map fun j => tx c v.st.seen i (10 * j + 10))
  let mut v := v0; let mut r := Array.replicate 6 (0, 0, 0)
  for t in [0:120] do
    let some w := (onto c _ al v (offer v (seed * 1000 + t))).run En | continue
    v := w
    let s := (v.ch.len / 2 ^ c.lgE - 1) * 2 ^ c.lgE; let ls := (v.arch.drop s).map (·.map (·.2)); let g := ((v.st.seen.reverse.find? (·.1 = c.ep s)).getD default).2
    let sw := fun (l : List (List (List W))) i => (l.set i (l.getD (i + 1) [])).set (i + 1) (l.getD i [])
    let i := rn t 3 % ls.length
    let alt := [(g, ls), (g + 1, ls), (g, sw ls i), (g, ls.set i (ls.getD i []).tail), (g, ls.set i ([77] :: ls.getD i [])), (g, (ls.set i (ls.getD i [] ++ ls.getD (i + 1) [])).set (i + 1) [])]
    for (x, k) in alt.zipIdx do
      if k ≠ 0 ∧ x = (g, ls) then continue
      let mut y := (1, 0, 0)
      if let some n0 := (join c v.ch.len v.ch.pool x.1 x.2).run En then
        if n0.now.a = v.st.a then
          let mut n := n0; let mut u := v; y := (1, 1, 0)
          for j in [0:12] do
            let b := offer u (seed * 1000 + t * 50 + j + 500000)
            match (onto c _ al u b).run En, (n.on c al 3 b).run En with
            | some a, some z => if a.st.a ≠ z.1.now.a then y := (1, 1, 1)
                                u := a; n := z.1
            | none, none => pure ()
            | _, _ => y := (1, 1, 1)
      r := r.modify k fun q => (q.1 + y.1, q.2.1 + y.2.1, q.2.2 + y.2.2)
  return s!"seed {seed} height {v.ch.len} (tried, passed, wrong later): true, g, swap, drop, add, merge {r}"
def main : IO Unit := do for s in [1:4] do IO.println (run Cfg.toy s)
