import ExecutableRuns.WorldRun
import HostPrograms.WalletHost
import HostPrograms.BuilderHost
import HostPrograms.ArchiveHost
import HostPrograms.Serialiser
import HostPrograms.GroupPlan
/-! The live service run whole: ready / paid and two / joined with a host, on the honest chains at several heights. -/
open RunHarness PrimeDesign
def pairIn (E : Env) (l : Array Ev) : Bool := let a := tally E l.toList; a.2.2.2.1 + a.2.2.2.2.1 ≠ 0
def thenRun (E : Env) (nm : String) (p q : Pg Unit) (n : Nat) : IO Unit := do
  let (a, l) := logTR E p #[]
  if a.isNone then IO.println s!"{nm}: premise NOT met" else
  let (b, l') := logTR E q #[]
  IO.println s!"{nm}: premise met; result {b.isSome}; events {l.size} then {l'.size}, bound 2^{(l.size + n).log2} {decide (l'.size ≤ l.size + n)}; pair {pairIn E (l ++ l')}"
  (← IO.getStdout).flush
def live {Hi : Hist} (nm : String) (s : Sim Hi) (K : Host Hi) : IO Unit := do
  let k ← s.cast; let (ns, sp, _) ← s.honest k; let c := s.c
  let bound := fun (v : View Hi) => 2 ^ (c.cb + c.cd + 20) * ((v.arch.flatMap (·.flatMap (·.2))).length + v.ch.len + 2 ^ 16)
  let ord := fun (w : String) (a : Acct) (ds : List Seed) (l : List Note) (ins : List TIn) => do
    let v ← s.view.get; let tot := (l.map (·.v)).sum + (ins.map (·.amt)).sum
    let o ← s.to k.C (tot - 5); let f ← s.own a (min tot 5) .fee
    let g ← s.grp a ((← l.mapM s.sp) ++ (if tot = 0 then [] else [o]) ++ [f]) ins; let x := s.effOf [g] ins [] []; let (sg, ts) ← s.approve { G := g, seeds := ds } x
    let o : Order := ⟨[(g, sg)], x, min tot 2, ts.map (·.2), fun w e => toyH 3 (.prf, [w, num e]), fun o => ((v.ch.bodies.find? (s.e o.cm ∈ ·.2.words)).map (c.ep ·.1)).getD 0⟩
    thenRun s.E s!"{nm} ht {v.ch.len} {w}" (ready c Hi v [ds.head!] o) (paid c K v o [1, 2]) (bound v * g.items.length * (v.ch.len / 2 ^ c.lgE + 2))
  ord "old note" k.A [k.a] [ns[0]!] []; ord "2 of 3" k.Q [k.q1, k.q3] [ns[3]!] []; ord "input-free" k.A [k.a] [] [← s.coin k.a 50]; ord "no actions" k.A [k.a] [] []
  ord "spent note" k.A [k.a] [sp] []
  let (p, n1, _) ← s.simple k.a ns[1]! k.B 50 (← s.tip); let t0 ← s.tip; let i0 ← s.actionFree k t0; s.mine [p, ← s.actionFree k t0]
  for _ in [0, 1, 2, 3, 4] do
    ord "new note" k.B [k.b] [n1] []; s.mine [← s.actionFree k (← s.tip)]
    let a ← s.svc.lastOf t0.1; let q ← s.absorb (← s.actionFree k (t0.1, a)) (← s.actionFree k (t0.1, a)); let v ← s.view.get; let D := (← s.dag.get).toList
    for (w, ks) in [("all", sorted (i0.st.ws ++ q.st.ws)), ("part", q.st.ws.take 1), ("none", [])] do
      thenRun s.E s!"{nm} ht {v.ch.len} join {w}" (two c v D t0.1 (i0.st.i, t0.2, i0.st.ws) (q.st.i, a, q.st.ws) ks) (joined c K v D t0.1 (i0.st.i, t0.2, i0.st.ws) (q.st.i, a, q.st.ws) ks) (bound v)
  let t ← s.tip; let v ← s.view.get; let ci ← s.coin k.a 9; let x : Eff := ⟨[ci], [(6, 7)], [], 0, false, 0, [], 0, []⟩; let (_, ts) ← s.approve { G := ← s.grp k.A [] [ci], seeds := [k.a] } x
  let f := fun (p : Pend) => (⟨p.tx.1, p.tx.2, none⟩ : Tx); let l := [f (← s.actionFree k t), ⟨⟨x, [], 0, 0⟩, ts.map (·.2), none⟩, f (← s.simple k.a ns[0]! k.B 9 t).1, f (← s.simple k.b n1 k.A 9 t).1]
  let lot := fun l => (⟨t.1, t.2, l, [3]⟩ : Lot); let e' := t.1 - 1; let a' ← s.svc.lastOf e'; let old : Lot := ⟨e', a', [f (← s.actionFree k (e', a'))], [4, 5]⟩
  for (w, us) in [("none", []), ("1", [lot (l.take 1)]), ("4", [lot l]), ("2 + 2", [lot (l.take 2), lot (l.drop 2)]), ("clear, 2, old", [lot ((l.drop 1).take 1), lot (l.drop 2), old])] do
    thenRun s.E s!"{nm} ht {v.ch.len} pack {w}" (pile c v us) (packed c K v us) (bound v)
  let ga ← s.grp k.A [← s.sp ns[0]!, ← s.to k.C 100, { ← s.own k.A 65 .fee with fm := 1 }]; let gb ← s.grp k.B [← s.sp ns[2]!]; let gq ← s.grp k.Q [← s.sp ns[3]!, ← s.own k.Q 0]; let y := s.effOf [ga, gb, gq] [] [] []
  let o : Order := ⟨← [(ga, [k.a]), (gb, [k.b]), (gq, [k.q2, k.q3])].mapM fun g => do pure (g.1, (← s.approve { G := g.1, seeds := g.2 } y).1), y, 1, [], fun w e => toyH 3 (.prf, [w, num e]), fun o => ((v.ch.bodies.find? (s.e o.cm ∈ ·.2.words)).map (c.ep ·.1)).getD 0⟩
  thenRun s.E s!"{nm} ht {v.ch.len} three groups" (ready c Hi v [k.a, k.b, k.q2] o) (paid c K v o [1]) (bound v * 6 * 9)
  let sgn := fun (y : Nat × Str × W) => toySign y.1 y.2.1 y.2.2
  for (w, d, g, x, sn, fr) in [("joint", k.b, gb, { y with rks := [5] }, [(⟨false, ga.items[1]!.o, (s.blinds ga 1).1, (s.blinds ga 1).2.1⟩ : Act)], [s.farOf ga 0, s.farOf ga 2]), ("with fcw", k.a, ga, { y with rks := [5] }, [], [s.farOf gb 0]), ("clear", k.a, ⟨k.A, [], [ci.id]⟩, x, [], [])] do
    thenRun s.E s!"{nm} ht {v.ch.len} part {w}" (part d g x sn fr) (took (planK g) sgn d g x sn fr) (2 ^ 21)
  for ins in [[], [ci, ← s.coin k.a 4]] do
    let g : Group := ⟨k.A, [← s.sp ns[0]!, ← s.to k.B 70, ← s.own k.A 5 .fee], ins.map (·.id)⟩; let x : Eff := ⟨ins, [(6, 7)], [], 0, true, 5, [], 0, []⟩
    thenRun s.E s!"{nm} ht {v.ch.len} sweep {ins.length}" (mine k.a g x 2) (swept (planK g) (fun y => toySign y.1 y.2.1 y.2.2) k.a g x 2) (2 ^ 21)
  ord "old and new" k.B [k.b] [n1, ns[2]!] []
-- arguments: file (else builder), exact
def main (a : List String) : IO Unit := do
  let c := { Cfg.toy with X := a.contains "exact" }
  if a.contains "file" then live "file" (← simFile (envToy 1) c) (host c (hostFile c) ser) else
  live "builder" (← simBuilder (envToy 1) c).1 (host c (hostBuilder c) ser)
