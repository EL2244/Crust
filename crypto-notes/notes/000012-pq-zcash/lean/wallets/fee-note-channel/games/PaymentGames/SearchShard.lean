import PaymentGames.LeakFunction
/-! One shard of a search family: the first moves with index i mod n, each explored as Fam.run does,
    in one flat pool of tasks (explore itself nests them). -/
namespace Pay
variable {P : Proto T}
def follow (w : World P) (ms : List Move) : Tr (World P) :=
  if ms.length ≤ 5 then w.steps ms else .max ((ms.foldl (fun ws m => let l := ws.flatMap fun x => ((x.step m).flat 1).map (·.2)
    l.take 2 ++ (l.drop 2).reverse.take 2) [w]).map .leaf)
def nexts (F : Fam P) (d : Nat) (w : World P) : List (List Move) := (F.alpha w).filter fun ms => d > 1 || !(ms matches [.mine _ 0])
partial def seqx (F : Fam P) (d : Nat) (w : World P) : Val :=
  explore { F with alpha := fun _ => [] } d w ⊻
    if d == 0 then [] else sup (nexts F d w) fun ms => (follow w ms).val fun x => if dead x then [] else seqx F (d - 1) x
/-- the same value, the top lvl levels as tasks that never block -/
partial def parx (F : Fam P) (d lvl : Nat) (w : World P) : Task Val :=
  if lvl == 0 || d == 0 then Task.spawn fun _ => seqx F d w else
  (Task.spawn fun _ => (nexts F d w).map (follow w)).bind fun trs =>
    let h := Task.spawn fun _ => explore { F with alpha := fun _ => [] } d w
    let ts : List (Tr (Task Val)) := trs.map (·.bind fun x => .leaf (if dead x then Task.pure [] else parx F (d - 1) (lvl - 1) x))
    Task.mapList (fun _ => h.get ⊻ sup ts (·.val Task.get)) (h :: ts.flatMap fun t => (t.flat 1).map (·.2)) (sync := true)
def loses (v : Val) : Bool := !verdictTV (v.filter (!·.1.startsWith "form"))
def shard (P : Proto T) (fam : String) (i n : Nat) (dep : Option Nat := none) (first := false) : IO Unit := do
  let born := fam.endsWith "+"      -- the same family after one empty block, for a protocol that refuses a tip below the birthday
  let some F1 := (families P true 0 {} ++ familiesExtra P).find? (·.name == (if born then (fam.splitOn "+").head! else fam)) | IO.println "unknown family"
  let F0 := if born then { F1 with pre := .idle 1 :: F1.pre } else F1
  let F := { F0 with depth := dep.getD F0.depth }
  let t := (World.init P { F.cfg with E := max F.cfg.E (2 + P.L) }).steps F.pre
  let mut all : Val := []
  let out := fun (all v : Val) => do
    for (s, p, t) in v do
      if !all.any (fun (s', q, _) => s == s' && q ≥ p) then IO.println s!"FLAG {fam} | {s} | {p} | {traceS (t.take (t.length - 7))}"
    (← IO.getStdout).flush
  for (_, w) in (t.flat 1).take (if fam == "pay0" then 8 else 1) do
    IO.println s!"PRE {fam}: {w.top.vs.length} mined of {w.vers.size} versions, {w.addrs.size} addresses"
    if i == 0 then
      let v := explore { F with alpha := fun _ => [] } F.depth w
      out all v; all := all ⊻ v
    if F.depth > 0 then
      let al := (nexts F F.depth w).zipIdx
      let mine := al.filter (·.2 % n == i)
      IO.println s!"left {fam} {mine.length} of {al.length}"; (← IO.getStdout).flush
      let c := if F.depth > 2 then mine.length + 1 else 10      -- moves explored at once
      for part in (List.range (mine.length / c + 1)).map fun k => (mine.drop (k * c)).take c do
        let ts := part.map fun (ms, j) => (j, (Task.spawn fun _ => follow w ms).bind fun tr =>
          let t : Tr (Task Val) := tr.bind fun x => .leaf (if dead x then Task.pure [] else parx F (F.depth - 1) (if F.depth > 2 then 1 else 0) x)
          Task.mapList (fun (_ : List Val) => t.val Task.get) ((t.flat 1).map Prod.snd) (sync := true))
        for (j, k) in ts do
          let v := k.get
          out all v; all := all ⊻ v
          IO.println s!"DONE {fam} {j}"; (← IO.getStdout).flush
          if first && loses all then IO.Process.exit 0
  IO.println s!"END {fam} {i} depth {F.depth} {outcome all}"
end Pay
