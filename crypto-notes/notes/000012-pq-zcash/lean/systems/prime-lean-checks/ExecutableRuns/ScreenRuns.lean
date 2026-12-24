import HostPrograms.BundlePlan
import HostPrograms.WalletHost
import HostPrograms.ArchiveHost
import ExecutableRuns.HashInstances
/-! Runs of check, page, scan: BLAKE3 on tag and words, a toy KEM, all signatures pass, stamps by derivation. -/
open PrimeDesign
namespace ScreenRuns
def E : Env := ⟨RunHarness.b3H, fun _ _ _ _ => true⟩
def c : Cfg := { Cfg.toy with X := true }
def Q : Kem := ⟨2, fun a j => (a ^^^ j).toNat % 2, fun w => (w, w), fun k u => (k ^^^ u, u + 1), fun k x => some ((k ^^^ x) + 1)⟩
def dev (sd : W) : Dev := ⟨fun w => (Wire.le 32 w.toNat, w), 0, 1, 77, sd, 0, none⟩
def m {α : Type} (s : String) (p : Pg α) : IO α := match p.run E with | some a => pure a | none => throw (.userError s!"FAIL {s}")
def share (sds : List W) (t : Nat) (sd : W) : Dev := let g := fun s n => E.H (.wf, [s, n, 77, 900, 0, 1])
  { dev sd with label := 900, copy := some (t, sds.map fun s => (dev 0).kg (g s 19), sds.map (g · 21)) }
def line (d : Dev) (j : W) (v : Nat) : Pg Payee := do let k ← page Q (← load d).2 j; pure ⟨j, k.2.1, k.2.2.1, j + 1000, j + 2000, v, 33⟩
def eff (ins : List TIn) (outs : List (W × Nat)) (vb : Int) : Eff := ⟨ins, outs, [1], 0, true, vb, [], 0, []⟩
def plan (a : Ask) (v f e : Nat) : Pg Ask := do
  let y ← planS 4 Q ⟨(← load a.d).2, a.items, a.ins⟩ a.l v f e; pure { a with items := y.1, x := { a.x with rks := y.2.1, fcw := y.2.2.1, memo := y.2.2.2 } }
/-- A hostile host recomputes words and order after its edit. -/
def redo (a : Ask) : Pg Ask := do
  let G : Group := ⟨(← load a.d).2, a.items, a.ins⟩; let ys ← a.items.mapM G.fix
  let s := (ys.zip (← ys.mapM G.link)).mergeSort fun u v => v.2.1 || !u.2.1 && u.2.2 ≤ v.2.2
  pure { a with items := s.map (·.1), x := { a.x with rks := (s.filter (!·.2.1)).map (·.2.2), fcw := (s.map (·.2.2)).getLastD 0 } }
def mine (bs : List Str) (a : Ask) (fee e0 : Nat) : Pg (List Str × Body) := do
  let A := (← load a.d).2; let v ← validate c (histFile c) all bs
  let y ← pay0 c (hostFile c) ser v ⟨[(⟨A, a.items, a.ins⟩, (List.range A.t).map (·, []))], a.x, fee, a.x.ins.map fun _ => [], fun _ _ => 7, fun _ => e0⟩
  let got ← stamps c _ y.1; let v' ← block c _ (fun a Y _ => (a, Y) ∈ got) v (y.2 []); pure (bs ++ [y.2 []], (← get v'.ch.all.getLast?).2)
def shw (z : Screen) : String := s!"index {z.index.map (·.toNat)} avk {RunHarness.hex z.avk} M {RunHarness.hex z.M} paid {z.paid.map fun u => (RunHarness.hex u.1, u.2.1)} clear {z.clear.map (·.2)} own {z.own} away {z.away} last {z.last} name {RunHarness.hex z.name}"
def try_ (t : String) (p : Pg Ask) : IO Unit := IO.println s!"{t}: {match p.run E with | none => "host cannot link" | some a => (((check Q c a).run E).map fun z : Shown × Screen => shw z.2).getD "REFUSED"}"
def finds (ds : List Dev) (b : Body) (y : Nat) : IO (List (List Note)) := ds.mapM fun d => m "scan" do scan Q (← load d).2 b y
def sp (o : Note) (j : W) : Item := ⟨.spend, o, j, 0, 0, 0, 0⟩
def edit (a : Ask) (p : Item → Bool) (f : Item → Item) : Pg Ask := redo { a with items := a.items.map fun i => if p i then f i else i }
def main : IO Unit := do
  let dA := dev 1; let dB := dev 2; let dC := share [3, 4] 2; let A := (← m "load" (load dA)).2; let k ← m "tkey" (tkey dA A 0); let all4 := [dA, dB, dC 3, dev 9]
  let lB ← m "l" (line dB 5 30); let lC ← m "l" (line (dC 3) 6 20); let i1 : TIn := ⟨11, 100, k.1, k.2⟩; let vs := fun (l : List (List Note)) => l.map (·.map (·.v))
  IO.println s!"address B {(← m "a" (address Q dB 5)).2.2 |> RunHarness.hex}, C on two devices {(← [3, 4].mapM fun s => m "a" (address Q (dC s) 6)).map fun u => (RunHarness.hex u.2.1, RunHarness.hex u.2.2)}"
  let r1 : Ask := ⟨dA, [0], [], [11], eff [i1] [] (-100), [lB, lC], 0, none⟩; let a1 ← m "plan" (plan r1 45 5 4); try_ "honest: deposit" (pure a1)
  let (bs, b1) ← m "mine" (mine [[0]] a1 2 0); let f1 ← finds all4 b1 0; IO.println s!"mined; A, B, C, stranger find {vs f1}"
  let a2 ← m "plan" (plan ⟨dC 3, [], [sp (← m "n" (get f1[2]!.head?)) 6], [], eff [] [(55, 4)] 4, [← m "l" (line dB 7 10)], 0, none⟩ 3 3 4)
  try_ "honest: shared, device 1" (pure a2); try_ "honest: shared, device 2" (pure { a2 with d := dC 4 })
  let (bs, b2) ← m "mine" (mine bs a2 1 0); IO.println s!"mined; find {vs (← finds all4 b2 0)}"
  let ch ← m "ch" (get (a1.items.find? fun i => i.role = .out ∧ i.own ≠ none ∧ 0 < i.o.v)); let n1 ← m "n" (get f1[0]!.head?); let s1 := sp n1 (ch.own.getD 0)
  let r3 : Ask := ⟨dA, [], [s1], [], eff [] [] 0, [← m "l" (line dB 8 12)], 0, none⟩; let a3 ← m "plan" (plan r3 29 4 6); try_ "honest: old change spent" (pure a3)
  let (_, b3) ← m "mine" (mine (bs ++ .replicate 7 [0]) a3 4 0); IO.println s!"mined two epochs on; find {vs (← finds all4 b3 2)}"
  let x4 := { eff [i1] [] 0 with on := false, exp := 30 }; let a4 : Ask := ⟨dA, [0], [], [11], { x4 with outs := [(55, 60), (← m "b" (back dA A x4), 39)] }, [], 0, some 1⟩; try_ "honest: no bundle" (pure a4)
  for a in [a1, a2, a3, a4] do
    let z ← m "c" (check Q c a); let s ← m "p" (pass z.1.grp)
    IO.println s!"stream: pass: {z.2.M == E.H (.msg, [← m "m" a.x.m, s.1, z.2.avk])} {z.2.away == s.2 + amts a.x.ins - ((a.x.outs.map (·.2)).sum : Nat)}"
  let isCh := fun i : Item => decide (i.role = .out ∧ i.own ≠ none ∧ 0 < i.o.v); let isL := fun i : Item => decide (i.own = none); let isF := fun i : Item => decide (i.role = .fee)
  let isZ := fun i : Item => decide (i.o.v = 0 ∧ i.o.rcm = 0); let th := share [1, 66] 1 1
  IO.println s!"roster: own + thief: {((address Q th 5).run E).map fun u => (u.1, RunHarness.hex u.2.1)}; not in roster {((load (dC 1)).run E).isSome}; index 8 {((load { dA with label := 8 }).run E).isSome}; other text {((load { dC 3 with text := 78 }).run E).isSome}; parts swapped {((load { dC 3 with copy := (dC 3).copy.map fun y => (y.1, y.2.1, y.2.2.reverse) }).run E).isSome}; page at 2^128 {((page Q A (2 ^ 128)).run E).isSome}"
  try_ "roster: own note under that roster" (pure { a3 with d := th }); try_ "roster: coin under that roster" (plan { r1 with d := th } 45 5 4)
  for (t, f) in [("ek", fun u : Payee => { u with ek := 5 }), ("j", fun u => { u with j := 9 }), ("pk", fun u => { u with pk := 9 }), ("j high", fun u => { u with j := 2 ^ 128 })] do
    try_ s!"address: host's {t}" (plan { r3 with l := r3.l.map f } 29 4 6); try_ s!"address: host's {t} in the memo only" do pure { ← plan { r3 with l := r3.l.map f } 29 4 6 with l := r3.l }
  try_ "address: change at a shown address" (edit a3 isCh ({ · with own := some 5 })); try_ "address: fee note at a shown address" (edit a3 isF ({ · with own := some 5 }))
  try_ "address: zero at a shown address" (edit a3 isZ ({ · with own := some 5 })); try_ "address: foreign fee note" (edit a3 isF fun i => { i with own := none, o.pk := 9 })
  try_ "shape: no coin" (plan { r3 with items := [] } 0 0 6); try_ "shape: bound at the end" (plan r3 29 4 c.emax); try_ "shape: far bound" (plan r3 29 4 (c.emax - 1))
  try_ "shape: no bundle, no expiry" (pure { a4 with x.exp := 0 }); try_ "shape: foreign word" (pure { a3 with x.rks := a3.x.rks ++ [-1] }); try_ "shape: item hidden" (pure { a3 with items := a3.items.filter (!isL ·), l := [] })
  try_ "shape: order" (pure { a3 with items := a3.items.reverse }); try_ "shape: no bundle, foreign input" (pure { a4 with x.ins := a4.x.ins ++ [⟨12, 5, 1, [9]⟩] })
  try_ "sums: output with no line" (pure { a3 with l := [] }); try_ "sums: line with no output" (redo { a3 with items := a3.items.filter (!isL ·) ++ [outI ⟨0, 0, 0, 9⟩ ch.own] })
  try_ "sums: change cut by 20 to the miner" (plan { r3 with x.vb := 20 } 9 4 6); try_ "sums: same, to a clear output" (plan { r3 with x := eff [] [(66, 20)] 20 } 9 4 6)
  try_ "sums: cap 24" (plan r3 9 24 6); try_ "sums: foreign input 50" (plan { r1 with x.ins := [i1, ⟨12, 50, 1, [9]⟩] } 45 5 4); try_ "sums: own coin not listed" (redo { a1 with x.ins := [i1, { i1 with id := 12 }] })
  try_ "sums: more out than in" (plan r3 59 4 6); try_ "sums: foreign zero, no line" (edit a3 isZ fun i => { i with own := none, o.pk := 9 }); try_ "sums: expiry 14" (pure { a3 with x.exp := 14 })
  try_ "coins: thief's word marked own" (pure { a4 with own := some 0 }); try_ "coins: own word at another index" do pure { a4 with x.outs := [(55, 60), (← owner k, 39)] }
  for (t, i) in [("control", 99), ("policy 1 of 2", 33), ("height 2", 34)] do
    try_ s!"coins: {t}" do let k ← tkey dA A (← F 0 18 [11]); pure { a4 with x.outs := [(55, 60), (← owner (k.1, k.2.set i 2), 39)] }
  try_ "coins: shared account marks" do pure { a2 with own := some 0, x.outs := [(← back (dC 3) (← load (dC 3)).2 a2.x, 4)] }
  try_ "coins: foreign key listed own" (pure { a4 with x.ins := [{ i1 with key := k.2.set 34 9 }] }); try_ "coins: mark past the list" (pure { a4 with own := some 2 })
  let ws := (pack a3.x.memo).tail
  IO.println s!"memo: word changed, taken at {(List.range ws.length).filter fun i => ((check Q c { a3 with x.memo := spell (ws.modify i (· + 1)) }).run E).isSome} of {ws.length}"
  try_ "memo: empty" (pure { a3 with x.memo := [] }); try_ "memo: longer" (pure { a3 with x.memo := spell (ws ++ .replicate 7 0) })
  try_ "memo: change, other rcm" (edit a3 isCh ({ · with o.rcm := 5 })); try_ "memo: change, other index" (edit a3 isCh ({ · with own := some (2 ^ 200) })); try_ "memo: fee note, other rcm" (edit a3 isF ({ · with o.rcm := 5 }))
  try_ "memo: second kept note" (edit a3 isZ ({ · with o.v := 1 })); try_ "memo: text on screen only" (pure { a3 with l := a3.l.map ({ · with text := 34 }) }); try_ "memo: payee, other rcm" (edit a3 isL ({ · with o.rcm := 5 }))
  let tw ← m "tw" do let a ← plan r3 14 5 6; redo { a with items := a.items.filter (!isZ ·) ++ (a.items.filter isCh).map ({ · with theta := 99 }) }
  let late := fun a => mine (bs ++ .replicate 7 [0]) a 4 0; try_ "control: redo" (redo a3); try_ "memo: change twice, balanced" (pure tw); IO.println s!"  mined {((late tw).run E).isSome}"
  let (_, b5) ← m "mine" do late (← plan { r3 with l := r3.l.map ({ · with ek := 5 }) } 29 4 6)
  IO.println s!"address: host's ek, pressed against the fp shown, mined; find {vs (← finds all4 b5 2)}"
  try_ "retry: same note" (plan r3 28 5 6); try_ "retry: other note" (plan { r3 with items := [sp { n1 with rcm := 4 } (ch.own.getD 0)] } 29 4 6)
  try_ "retry: other branch" (plan { r3 with x.rest := [2] } 29 4 6); try_ "coins: coin past the list" (pure { a3 with coin := 1 })
end ScreenRuns
def main := ScreenRuns.main
