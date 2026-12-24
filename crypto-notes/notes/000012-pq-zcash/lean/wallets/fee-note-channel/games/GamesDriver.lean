import PaymentGames.SearchShard
import PaymentGames.LeakTest
import PaymentGames.DirectedTraces
import PaymentGames.TwoMemo
open Pay
def allNamed : List String := (names.filter (·.2 > 0)).map (·.1 ++ "@chain")
def par (g mu : String) : FeeParams := { bare := !g.contains 't', A := if g.contains 'a' then 1 else 0, L := if g.contains 'l' then 1 else 0, clear := g.contains 'c', draw := g.contains 'd', shuf := if g.contains 's' then 5 else 0, life := if g.contains 'x' then 2 else if g.contains '0' then 0 else 40, flight := if g.contains '1' then 1 else 2, vmin := if g.contains 'v' then 12 else 0, q := if g.contains 'q' then 2 else 3, named := if g.contains 'n' then allNamed else [], mu := if mu == "-" then [] else mu.splitOn "," }
def main (a : List String) : IO Unit := do
  match a with
  | g :: mu :: mode :: x :: only =>
    let D := fb (par g mu)
    IO.println s!"fb {g} {mu} {mode}"
    if mode == "cost" then return ← discard (costs (D T))
    if mode == "leak" then return ← discard (reportL (D T) x.toNat! only)
    if mode == "leakf" then return ← reportF (par g mu) true x.toNat! only
    if mode == "leaki" then return ← reportF (par g mu) false x.toNat! only
    if mode == "closed" then return ← closed (par g mu) x.toNat!
    if mode == "priv" then return ← fuzzF { par g mu with named := (only.drop 4).map (·.replace "_" " ") } x.toNat! only[0]!.toNat! only[1]!.toNat! only[2]!.toNat! (only[3]! == "1")
    if mode == "portable" then return ← GameTraces.portableSuite D only
    if mode == "traces" then return ← GameTraces.suite D only
    if mode == "scenes" then return ← GameTraces.scenes D
    if mode == "fuzz" then return ← fuzzSafe (D T) x.toNat! only[0]!.toNat! only[1]!.toNat! true
    if mode == "fuzzleak" then return ← fuzzPriv (D T) x.toNat! only[0]!.toNat! only[1]!.toNat! only[2]!.toNat! (only[3]! == "1")
    if mode == "fuzzfate" then return ← fuzzFate (D T) x.toNat! only[0]!.toNat! only[1]!.toNat! only[2]!.toNat! ((only.drop 3).map (·.replace "_" " "))
    if mode == "dir" then return ← DirectedTraces.main (g.contains 'c')
    if mode == "twomemo" then return ← IO.println (tm (D T))
    if mode == "shard" then (for f in only do shard (D T) f 0 1 none (x == "1")); return
    let v ← report (D T) (mode == "all" || mode == "ram") x.toNat! only { ram := mode == "ram", calm := mode == "calm" }
    IO.println s!"== fb {g} {mu} {mode} {only}: {outcome v} {v.map fun (s, p, _) => s!"{s} ({p})"}"
  | _ => IO.println "usage: run f[t a l c d s x 0 1 v q n] MUTANTS calm|intact|all|ram|leak|leakf|leaki|closed|priv|cost|traces|portable|scenes|fuzz|fuzzleak|fuzzfate|dir|twomemo|shard X [families]"
