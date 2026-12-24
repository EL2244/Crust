import Gen.P384
import Gen.P521
import Gen.P384Lanes
import Gen.P521Lanes
import Proof.Program.Sigs
/-! Prints Gen/Programs.lean: the programs that the lifting finds, and magnitudes under which it succeeds.  The proofs check both. -/
open HashToGroup HashToGroup.Program Isa NistP.Word Isa.Word

def short (x : Lean.Format) : String := ((toString x).splitOn ".").getLast!

structure Row where
  key : Key
  id : Nat
  f : Fn
  ins : List Kind
  outs : List Kind
  mi : List Nat
  mo : List Nat

/-- Raises the bounds on operands until every call is admitted. -/
partial def solve (wd : Kind → Nat) (cs : List (Cst × List W)) (ps : List (Nat × Key × Sig)) (rows : Array Row) : IO (Array Row) := do
  let mut rows := rows
  let mut changed := false
  for j in [0:rows.size] do
    let some r := rows[j]? | continue
    let mut t := fresh wd r.ins r.mi 0
    let mut i := r.f.nIn
    for s in r.f.body do
      let .app g args n := s | throw (.userError s!"{repr r.key}: not a call")
      if let some (k, sg) := ps.lookup g then
        let some a := resolveAll wd cs t sg.ins args | throw (.userError s!"{repr r.key}: operands of {repr k}")
        let some ms := sg.mag a.2 | throw (.userError s!"{repr r.key} {r.mi}: magnitudes {a.2} for {repr k}")
        t := t ++ fresh wd sg.outs ms i
      else
        let some q := rows.findIdx? (·.id == g) | throw (.userError s!"{repr r.key}: unknown call")
        let some c := rows[q]? | continue
        let some a := resolveAll wd cs t c.ins args | throw (.userError s!"{repr r.key}: operands of {repr c.key}")
        let mi := List.zipWith max c.mi a.2
        if mi != c.mi then changed := true; rows := rows.set! q { c with mi }
        t := t ++ fresh wd c.outs c.mo i
      i := i + n
    let some o := resolveAll wd cs t r.outs r.f.outs | throw (.userError s!"{repr r.key}: results")
    if o.2 != r.mo then changed := true; rows := rows.modify j ({ · with mo := o.2 })
  if changed then solve wd cs ps rows else pure rows

def entries (wd : Kind → Nat) (cs : List (Cst × List W)) (sh : List Shape) (t : Table) : IO (List (Entry Key Cst)) := do
  let rows := sh.filterMap fun (key, id, ps, ret) => do
    guard (sigs.lookup key).isNone
    let f ← (t[id]?).join
    let outs := (ps.filter (·.1)).flatMap (·.2) ++ if ret then [.mask] else []
    let choices := ps.foldr (fun (w, k) l => if w then l ++ l.map (k ++ ·) else l.map (k ++ ·)) [[]]
    let ins ← choices.find? (total wd · == f.nIn)
    let start := fun | Kind.fe => (if (short (repr key)).startsWith "pow" then 8 else 1) | .pair => 1 | .num => 1 | _ => 0
    pure { key, id, f, ins, outs, mi := ins.map start, mo := outs.map fun _ => 0 : Row }
  let rows ← solve wd cs (prims sh) rows.toArray
  let info := prims sh ++ rows.toList.map fun r => (r.id, r.key, ⟨r.ins, r.outs, upTo r.mi r.mo⟩)
  rows.toList.mapM fun r => do
    let some (p, mo) := lift wd cs info r.f r.ins r.outs r.mi | throw (.userError s!"{repr r.key}")
    pure ⟨r.id, r.key, r.ins, r.outs, r.mi, mo, p⟩

def ref : Ref Cst → Ref Cst → String
  | .r i, _ => s!".r {i}"
  | .c c, _ => s!".c .{short (repr c)}"
  | .n a, .n b => if a == b then s!".n {a}" else s!".n (w.pick {a} {b})"
  | .b a, .b b => if a == b then s!".b {a}" else s!".b (w.pick {a} {b})"
  | _, _ => "?"

def blank : Ref Cst → Ref Cst | .n _ => .n 0 | .b _ => .b false | r => r
def shape (p : Prog Key Cst) : Prog Key Cst := { p with body := p.body.map fun s => { s with args := s.args.map blank } }

def text (name : String) (p q : Prog Key Cst) : String := Id.run do
  let mut i := p.nIn
  let mut l := #[]
  for (s, u) in p.body.zip q.body do
    l := l.push s!"  /- {i} -/ ⟨.{short (repr s.key)}, [{", ".intercalate (List.zipWith ref s.args u.args)}], {s.nOut}⟩"
    i := i + s.nOut
  let w := if p == q then "" else " (w : Which)"
  s!"def {name}{w} : Prog Key Cst := ⟨{p.nIn}, [\n{",\n".intercalate l.toList}],\n  [{", ".intercalate (List.zipWith ref p.outs q.outs)}]⟩\n"

def main : IO Unit := do
  let a ← entries (width 6 48 72 12) consts384 shapes384 C384.code
  let b ← entries (width 9 66 98 18) consts521 shapes521 C521.code
  let a' ← entries (width 6 48 72 16) consts384 shapes384Lanes C384Lanes.code
  let b' ← entries (width 9 66 98 56) consts521 shapes521Lanes C521Lanes.code
  IO.println "-- Written by PrintPrograms.lean.\nimport Proof.Program.Sigs\nnamespace HashToGroup.Program.Gen\n"
  let find (l : List (Entry Key Cst)) (k : Key) := (l.find? (·.key == k)).map (·.prog)
  let name (k : Key) := short (repr k)
  -- the same in both builds of a curve, and, up to literals, on both curves
  let both (l l' : List (Entry Key Cst)) (k : Key) := find l k == find l' k
  let common (k : Key) := both a a' k && both b b' k && (find a k).map shape == (find b k).map shape &&
    (find a k == find b k || !(name k).startsWith "chain")
  let arg (k : Key) (w : String) := if find a k == find b k then name k else s!"{name k} {w}"
  let list (f ty : String) (l : List String) := IO.println s!"def {f} : List ({ty}) := [\n  {",\n  ".intercalate l}]\n"
  let keys := (a.map (·.key)).filter common
  for k in keys do
    if let (some p, some q) := (find a k, find b k) then IO.println (text (name k) p q)
  list "common (w : Which)" "Key × Prog Key Cst" (keys.map fun k => s!"(.{name k}, {arg k "w"})")
  for (c, l, l') in [("384", a, a'), ("521", b, b')] do
    let own := l.filter fun e => !common e.key && both l l' e.key
    for e in own do IO.println (text s!"{name e.key}_{c}" e.prog e.prog)
    list s!"own{c}" "Key × Prog Key Cst" (own.map fun e => s!"(.{name e.key}, {name e.key}_{c})")
    for (x, m) in [("", l), ("Lanes", l')] do
      let only := m.filter fun e => !both l l' e.key
      for e in only do IO.println (text s!"{name e.key}_only{c}{x}" e.prog e.prog)
      list s!"only{c}{x}" "Key × Prog Key Cst" (only.map fun e => s!"(.{name e.key}, {name e.key}_only{c}{x})")
      let kinds (y : List Kind) := y.map fun z => "." ++ short (repr z)
      list s!"entries{c}{x}" "Entry Key Cst" (m.map fun e =>
        let p := if common e.key then arg e.key s!".p{c}" else if both l l' e.key then s!"{name e.key}_{c}" else s!"{name e.key}_only{c}{x}"
        s!"⟨{e.id}, .{name e.key}, {kinds e.ins}, {kinds e.outs}, {e.mi}, {e.mo}, {p}⟩")
  IO.println "end HashToGroup.Program.Gen"
