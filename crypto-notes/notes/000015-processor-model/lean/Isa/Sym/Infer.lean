import Isa.Sym.Exec
import Std.Data.HashMap
import Std.Data.HashSet
/-!
# Finding jobs for the symbolic executor

Nothing here is trusted: `infer` guesses pointers, regions, alignments, inputs and the number of
steps of a segment, and `check` decides.
-/
namespace Isa.Sym
open Core X86

inductive Stop where
  | ret                      -- until the code returns to an address that was an input
  | at (i : Nat) (times : Nat := 1)   -- until instruction `i` is reached for the given time
  deriving Repr, Inhabited

/-- A word to be watched: a register, or the word at a register plus a displacement. -/
inductive Watch where
  | reg (l : Loc)
  | mem (r : Loc) (disp : Int)
  | cell (b k : Nat)   -- a cell of a base that the caller has fixed
  | all (r : Loc)      -- as a result: every word written through the base that the register points to
  deriving Repr, Inhabited

structure Req where
  entry : Nat
  stop : Stop := .ret
  regions : List Region := []              -- regions of the bases that are fixed by the caller
  aligns : List (Nat × Nat × Nat) := []
  pre : List (Place × Val) := []           -- fixed pointers and constants
  preAt : List (Watch × Val) := []         -- the same, for cells addressed by a register at entry
  alignAt : List (Loc × Nat × Nat) := []   -- alignment of the pointer in a register at entry
  ins : List Watch := []                   -- inputs that come first, in this order (at entry)
  outs : Option (List Watch) := none       -- results (addresses by the registers at entry); default: all
  only : Option (List Place) := none       -- without `outs`: keep these results only
  dead : List Watch := []                  -- of a join without `outs`: no results (nor are vector registers and flags then)
  pub : List Watch := []
  pubAll : Bool := false                   -- all arguments are public
  uses : List Use := []
  path : List Bool := []
  like : Option Contract := none           -- take pointers and constants from the end of this segment
  keepOnly : Bool := true                  -- .. only those that are not changed here
  strict : Bool := false                   -- fail where no contract fits, instead of running the code inline
  kernel : Bool := false                   -- add the hints that make a check in the kernel faster
  entries : Nat := 0
  stride : Nat := 0
  hull : Bool := false                     -- one region for each inferred base
  gap : Nat := 0                           -- join accessed ranges that are this close
  probes : List (Nat × List Watch) := []   -- words to report when an instruction is reached
  maxSteps : Nat := 20000000
  deriving Repr, Inhabited

structure Found where
  job : Job
  c : Contract
  fn : Fn
  probes : Array (Nat × Nat × List SV)     -- step, instruction, values
  like : Option Contract := none
  deriving Inhabited

def big : Nat := 2 ^ 32
def inBase : Nat := 2 ^ 40

def readsE : E → List Loc
  | .src (.loc l) => [l]
  | .op o a b c => if cancels o && sameE a b then readsE c else readsE a ++ readsE b ++ readsE c
  | .sel x alts => readsE x ++ alts.filterMap fun | .loc l => some l | _ => none
  | _ => []

def readsMicro (μ : Micro) : List Loc :=
  (match μ.acc with | some x => readsE x.addr ++ x.store.flatMap readsE | none => []) ++
  μ.sets.flatMap (readsE ·.2) ++ μ.leaks.flatMap readsE ++ μ.require.flatMap readsE ++
  (match μ.next with | .fall => [] | .jump t => readsE t | .branch c t => readsE c ++ readsE t)

def where_ (p : Program) (i : Nat) : String :=
  let l := p.labels.foldl (fun (b : String × Nat) x => if x.2 ≤ i && b.2 ≤ x.2 then x else b) ("", 0)
  s!"instruction {i} ({l.1}+{i - l.2}) {repr (p.code.getD i default)}"

def svAtoms : SV → List Nat
  | .n i => [i]
  | .cat l => l.filterMap fun s => match s.src with | .n i => some i | _ => none
  | .lazy _ a b c => (a ++ b ++ c).filterMap fun s => match s.src with | .n i => some i | _ => none
  | _ => []

/-- The inputs (numbers from `lim` on, or below `B.base`) that a value is computed from. -/
partial def roots (B : Bld) (v : SV) : List Nat := Id.run do
  let mut defs : Std.HashMap Nat Stmt := {}
  for (i, s) in B.rev do
    if s.width > 0 then defs := defs.insert i s
  let mut seen : Std.HashSet Nat := {}
  let mut todo := svAtoms v
  let mut res := []
  while !todo.isEmpty do
    let i := todo.head!
    todo := todo.tail!
    if seen.contains i then continue
    seen := seen.insert i
    match defs[i]? with
    | some s => todo := s.atoms.filterMap (fun | .n j => some j | _ => none) ++ todo
    | none => res := i :: res
  return res

def placeKey : Place → Nat
  | .reg l => l
  | .cell b k => (b + 1) * 2 ^ 40 + k

structure P1 where
  S : St
  ins : Array Place := #[]
  acc : Array (Nat × Nat × Nat × Bool) := #[]   -- base, lo, hi, store
  steps : Nat := 0
  applied : Array (Nat × Use) := #[]            -- steps at which a contract was applied
  hints : Std.HashMap Nat Val := {}
  seeded : Array (Place × Val) := #[]
  hard : Array Place := #[]                     -- cells first met by a partial store: inputs only if their old bytes are used

inductive Need where
  | ptr (pl : Place)
  | align (a : Nat × Nat × Nat)
  | const (pl : Place) (v : Val)
  | err (s : String)

def P1.newReg (x : P1) (l : Loc) : P1 :=
  if (x.S.regs.get l).isSome || l ≥ Loc.count then x else
  if let some v := x.hints[l]? then
    { x with S := { x.S with regs := x.S.regs.set l ((preVal 0 v).getD .poison) }, seeded := x.seeded.push (.reg l, v) }
  else
  { x with S := { x.S with regs := x.S.regs.set l (.n (inBase + x.ins.size)) }, ins := x.ins.push (.reg l) }

def P1.newCells (x : P1) (nData b lo hi : Nat) (hard := false) : P1 := Id.run do
  let mut x := x
  if b < nData then return x
  for k in [lo / 8 : (hi + 7) / 8] do
    if (x.S.mem.getCell b k).isNone then
      if let some v := x.hints[placeKey (.cell b k)]? then
        x := { x with S := { x.S with mem := x.S.mem.setCell b k ((preVal 0 v).getD .poison) },
                      seeded := x.seeded.push (.cell b k, v) }
        continue
      x := { x with S := { x.S with mem := x.S.mem.setCell b k (.n (inBase + x.ins.size)) }, ins := x.ins.push (.cell b k) }
      if hard then x := { x with hard := x.hard.push (.cell b k) }
  return x

def needPtr (x : P1) (v : SV) (B : Bld) (msg : String) : Need :=
  match (roots B v).filter (· ≥ inBase) with
  | [i] => .ptr x.ins[i - inBase]!
  | l => .err s!"{msg}: the address is {repr v}, computed from {repr (l.map fun i => x.ins[i - inBase]!)}"

def wantAlign (b : Nat) (off : Nat) (m r : Nat) : Nat × Nat × Nat := (b, m, (r + m - off % m) % m)

def prepMicro (g : Cfg) (fixedAl : Nat → Bool) (i : Nat) (μ : Micro) (x : P1) : Except Need P1 := do
  if (x.S.regs.get Loc.mxcsr).isNone && !x.hints.contains Loc.mxcsr && (readsMicro μ).contains Loc.mxcsr &&
      !(match μ.acc with | some a => (a.store.flatMap readsE).contains Loc.mxcsr | none => false) then
    throw (.const (.reg Loc.mxcsr) (.c 0x1fbf))
  let mut x := (readsMicro μ).foldl (fun x l => if isFlag l then x else x.newReg l) x
  if μ.acc.isNone && μ.sets.isEmpty then
    for e in μ.leaks do      -- a prefetch
      let (v, B) := evalE g i x.S.regs [] e x.S.B
      if (toAtom v B).isSome && !(v matches .c _) then throw (needPtr x v B "prefetch")
  if let some a := μ.acc then
    let (v, B) := evalE g i x.S.regs [] a.addr x.S.B
    match v with
    | .p b off =>
      if !alignOk g.al b off a.align then
        if fixedAl b then throw (.err s!"misaligned access at base {b} offset {off.toNat}")
        else throw (.align (wantAlign b off.toNat a.align 0))
      let o := off.toNat
      if a.size > 0 then
        if !accOk g.rs b o a.size (!a.store.isEmpty) then
          throw (.err s!"access outside the regions: base {b} offset {o} size {a.size} store {!a.store.isEmpty}")
        if a.load then x := x.newCells g.nData b o (o + a.size)
        if !a.store.isEmpty then
          if (o % 8 != 0 || a.size < 8) && !restOut g.rs b (o / 8) (o % 8) (min a.size (8 - o % 8)) then
            x := x.newCells g.nData b o (o + 1) true
          if (o + a.size) % 8 != 0 && o / 8 != (o + a.size) / 8 && !restOut g.rs b ((o + a.size) / 8) 0 ((o + a.size) % 8) then
            x := x.newCells g.nData b (o + a.size - 1) (o + a.size) true
        x := { x with acc := x.acc.push (b, o, o + a.size, !a.store.isEmpty) }
    | _ =>
      let own := (roots B v).filter (· ≥ inBase)
      match (if own.isEmpty then splitAddr g i x.S.regs x.S.B a.addr else none) with
      | some (b, off, ix, B) =>
        let ((q, s, k), _) := findIndex g ix B
        let o := (off + k).toNat
        let hi := o + s.toNat * (entriesOf g q - 1) + a.size
        if !accOk g.rs b o (hi - o) false then
          throw (.err s!"table outside the regions: base {b} offsets {o} .. {hi} (index {repr q} * {s.toNat} + {k.toNat})")
        for t in [0:entriesOf g q] do x := x.newCells g.nData b (o + s.toNat * t) (o + s.toNat * t + a.size)
        x := { x with acc := x.acc.push (b, o, hi, false) }
      | none => throw (needPtr x v B "no pointer")
  return x

def prepUse (g : Cfg) (fixedAl : Nat → Bool) (u : Use) (x : P1) : Except Need P1 := do
  let mut x := x
  for (pl, _) in u.c.pre do
    if let .reg l := pl then x := x.newReg l
  for _ in [0:3] do
    let μ := guessBases x.S g.nData u.c.pre (guessBases x.S g.nData u.c.pre [])
    for (pl, v) in u.c.pre do
      if let .cell b k := pl then
        if let some (b', d) := μ.get g.nData b then
          let n := (cellLen u.c.regions b k).getD 8
          x := x.newCells g.nData b' (d + 8 * k) (d + 8 * k + n)
      let cur := peek x.S g.nData μ pl
      match v, cur with
      | .ptr _ _, some (.p _ _) | .ptr _ _, some (.code _) | .ptr _ _, some (.cp _ _) => pure ()
      | .ptr _ _, some w => throw (needPtr x w x.S.B s!"pointer expected at {repr pl}")
      | .c k, some (.n i) =>
        if i ≥ inBase then throw (.const x.ins[i - inBase]! (.c k))
      | .code k, some (.n i) =>
        if i ≥ inBase then throw (.const x.ins[i - inBase]! (.code k))
      | _, _ => pure ()
  let μ := guessBases x.S g.nData u.c.pre (guessBases x.S g.nData u.c.pre [])
  for a in u.c.aligns do
    if let some (b', d) := μ.get g.nData a.1 then
      if !alignIn g.nData μ g.al a then
        if fixedAl b' then throw (.err s!"alignment {a} of the callee fails at base {b'} offset {d}")
        else throw (.align (wantAlign b' d a.2.1 a.2.2))
  for r in u.c.regions do
    match μ.region g.nData r with
    | some y =>
      x := { x with acc := (x.acc.push (y.base, y.lo, y.hi, y.w)).push (y.base, y.lo - r.lo, y.lo - r.lo, false) }
      if !regionIn g.nData μ g.rs r then throw (.err s!"region {repr r} of the callee, here {repr y}, is not inside a region")
    | none => throw (.err s!"base {r.base} of the callee was not found")
  for r in u.c.regions do
    for r' in u.c.regions do
      if !regionsApart g.nData μ r r' then throw (.err s!"regions {repr r} and {repr r'} of the callee overlap here")
  for (pl, _) in u.c.post do
    if let .cell b k := pl then
      if let some (b', d) := μ.get g.nData b then
        let n := (cellLen u.c.regions b k).getD 8
        if d % 8 != 0 || n != 8 then x := x.newCells g.nData b' (d + 8 * k) (d + 8 * k + n) true
  return x

def stopped (st : Stop) (rip : SV) (seen : Nat) : Bool × Nat :=
  match st, rip with
  | .ret, .code _ => (false, seen)
  | .ret, _ => (true, seen)
  | .at i t, .code j => if i == j then (seen + 1 ≥ t, seen + 1) else (false, seen)
  | .at _ _, _ => (true, seen)

partial def pass1 (p : Program) (g : Cfg) (rq : Req) (fixedAl : Nat → Bool) (x : P1) (seen : Nat) : Except Need P1 := do
  let .code i := x.S.rip | throw (.err s!"jump to {repr x.S.rip}")
  let tag (e : Need) : Need := match e with
    | .err s => .err s!"step {x.steps}, {where_ p i}: {s}"
    | e => e
  if x.steps > rq.maxSteps then throw (tag (.err "too many steps"))
  let loose (u : Use) : Bool :=
    let μ := guessBases x.S g.nData u.c.pre (guessBases x.S g.nData u.c.pre [])
    pairsAll (fun r r' => (μ.region g.nData r).isNone || (μ.region g.nData r').isNone || regionsApart g.nData μ r r')
      u.c.regions &&
    u.c.pre.all fun (pl, v) =>
      match v, peek x.S g.nData μ pl with
      | .ptr b o, some (.p b' o') => mapPtr g.nData μ b o == some (.p b' o')
      | .c a, some (.c b) => a == b
      | .code a, some (.code b) => a == b
      | .c _, some (.n k) | .code _, some (.n k) => k ≥ inBase
      | .c _, none | .code _, none => true
      | .c _, _ | .code _, _ => false
      | _, _ => true
  let x ← match (findUse g x.S i).orElse fun _ => ((g.uses.get i).getD []).find? loose with
    | some u => (prepUse g fixedAl u x).mapError tag
    | none =>
      match (g.code.get i).bind sem with
      | some μ => (prepMicro g fixedAl i μ x).mapError tag
      | none => throw (tag (.err "no meaning for this instruction"))
  if rq.strict && (findUse g x.S i).isNone && (g.uses.get i).isSome then
    throw (tag (.err "none of the contracts for this entry fits"))
  match stepS g x.S with
  | none =>
    -- a branch on a comparison of pointers that are not known to be pointers yet fails here
    if let some u := findUse g x.S i then
      let μ := guessBases x.S g.nData u.c.pre (guessBases x.S g.nData u.c.pre [])
      let bad := u.c.pre.filterMap fun (pl, v) =>
        match v, fetch g u.c μ x.S.regs x.S.mem x.S.B pl with
        | _, none => some s!"{repr pl}: not readable"
        | .inp k, some (w, B) => if k < u.nArg && (toAtom w B).isNone then some s!"{repr pl} holds {repr w}" else none
        | _, _ => none
      throw (tag (.err s!"the contract of function {u.f} does not apply: {bad}"))
    throw (tag (.err "the step failed (branch on data, leak of a secret or unknown value, or a precondition)"))
  | some S =>
    let x := match findUse g x.S i with
      | some u => { x with applied := x.applied.push (x.steps, u) }
      | none => x
    let x := { x with S, steps := x.steps + 1 }
    let (b, seen) := stopped rq.stop S.rip seen
    if b then return x else pass1 p g rq fixedAl x seen

def mergeRanges (gap : Nat) (l : Array (Nat × Nat)) : List (Nat × Nat) := Id.run do
  let l := l.qsort fun a b => a.1 < b.1
  let mut res : Array (Nat × Nat) := #[]
  for (lo, hi) in l do
    if let some (a, b) := res.back? then
      if lo ≤ b + gap then res := res.pop.push (a, max b hi) else res := res.push (lo, hi)
    else res := res.push (lo, hi)
  return res.toList

def watchPlace (pre : List (Place × Val)) : Watch → Except String Place
  | .reg l => pure (.reg l)
  | .cell b k => pure (.cell b k)
  | .all _ => throw "* is for results"
  | .mem r d =>
    match pre.lookup (.reg r) with
    | some (.ptr b off) =>
      let o := (off + BitVec.ofInt 64 d).toNat
      if o % 8 == 0 then pure (.cell b (o / 8)) else throw s!"watched word at offset {o} is not a cell"
    | _ => throw s!"register {r} is not a pointer at entry"

def watchVal (S : St) : Watch → SV
  | .reg l => getReg S.regs l
  | .cell b k => (S.mem.getCell b k).getD .poison
  | .all _ => .poison
  | .mem r d =>
    match getReg S.regs r with
    | .p b off => match S.mem.loadWord b (off + BitVec.ofInt 64 d).toNat 8 S.B with
      | some (v, _) => v
      | none => .poison
    | _ => .poison

partial def runProbes (p : Program) (g : Cfg) (pr : Std.HashMap Nat (List Watch)) (n k : Nat) (S : St) (G : Guard)
    (acc : Array (Nat × Nat × List SV)) : Except String (St × Guard × Array (Nat × Nat × List SV)) :=
  let acc := match S.rip with
    | .code i => match pr[i]? with
      | some ws => acc.push (k, i, ws.map (watchVal S))
      | none => acc
    | _ => acc
  if k == n then pure (S, G, acc) else
  match stepG g S G with
  | none => throw (s!"step {k}, " ++ (match S.rip with | .code i => where_ p i | v => toString (repr v)) ++
      if (stepS g S).isSome then ": stack discipline (red zone, stale word, or call and return do not match)" else "")
  | some (S, G) => runProbes p g pr n (k + 1) S G acc

/-- Why a contract that was applied in the first pass does not fit now. -/
def whyNot (g : Cfg) (applied : Array (Nat × Use)) (S : St) : String := Id.run do
  let mut S := S
  let mut k := 0
  for (n, u) in applied do
    let some S' := runS g (n - k) S | return "a step fails"
    S := S'; k := n
    if findUse g S u.c.entry != some u then
      let μ := guessBases S g.nData u.c.pre (guessBases S g.nData u.c.pre [])
      let a := u.c.pre.filter fun e => !constsMatch S g.nData μ [e]
      let b := u.c.regions.filter fun r => !regionIn g.nData μ g.rs r
      let c := u.c.regions.flatMap fun r => (u.c.regions.filter fun r' => !regionsApart g.nData μ r r').map (r, ·)
      let d := u.c.aligns.filter fun x => !alignIn g.nData μ g.al x
      return s!"step {n}, function {u.f}, bases {μ}: preconditions {repr (a.map fun e => (e, peek S g.nData μ e.1))}; regions not inside {repr (b.map (μ.region g.nData))}; overlapping {repr (c.take 2)}; alignments {d} of {g.c.aligns}"
  return "all contracts fit"

/-- Nodes that the given nodes, the calls and the assumptions depend on. -/
def liveSet (B : Bld) (start : List Nat) : Std.HashSet Nat := Id.run do
  let mut live : Std.HashSet Nat := Std.HashSet.ofList start
  for (i, s) in B.rev do
    let keep := match s with
      | .app .. | .assert _ => true
      | _ => live.contains i
    if keep then
      for a in s.atoms do
        if let .n j := a then live := live.insert j
  return live

/-- The results of function `f` that `fn` uses. -/
def usedOuts (fn : Fn) (f : Nat) : List Nat := Id.run do
  let mut pos := fn.nIn
  let mut rev := []
  for s in fn.body do
    rev := (pos, s) :: rev
    pos := pos + s.width
  let mut live : Std.HashSet Nat := Std.HashSet.ofList (fn.outs.filterMap fun | .n i => some i | _ => none)
  let mut res : Std.HashSet Nat := {}
  for (i, s) in rev do
    let keep := match s with
      | .app .. | .assert _ => true
      | _ => live.contains i
    if keep then
      for a in s.atoms do
        if let .n j := a then live := live.insert j
    if let .app g _ k := s then
      if g == f then
        for j in [0:k] do
          if live.contains (i + j) then res := res.insert j
  return res.toList

/-- The flags that are set and never read, as in `Job.dead`. -/
partial def deadFlags (g : Cfg) (n : Nat) (S : St) (last : Array (Option Nat)) (set live : Std.HashSet Nat)
    (neutral := false) : Nat :=
  let mark (live : Std.HashSet Nat) (ls : List Loc) := ls.foldl (fun live l =>
    if isFlag l then match last[l - 16]! with | some k => live.insert k | none => live else live) live
  if n == 0 then
    let live := mark live [16, 17, 18, 19]
    set.fold (fun d k => if live.contains k then d else d ||| (1 <<< k)) 0
  else
    let i := match S.rip with | .code i => i | _ => 0
    match stepS g S with
    | none => 0
    | some S' =>
    match (g.uses.get i).isSome && (findUse g S i).isSome, (g.code.get i).bind sem with
    | false, some μ =>
      let live := mark live (if (g.uses.get i).isSome then [16, 17, 18, 19] else readsMicro μ)
      let ws := (μ.sets.map (·.1)).filter isFlag
      -- flags whose evaluation adds statements stay, if the result must not change
      let live := if !neutral || ws.isEmpty then live else
        match stepMicro { g with dead := 15 <<< (4 * i) } i μ S with
        | some T => if T.B.next == S'.B.next then live else ws.foldl (fun s l => s.insert (4 * i + (l - 16))) live
        | none => live
      let last := ws.foldl (fun a l => a.set! (l - 16) (some (4 * i + (l - 16)))) last
      let last := (μ.undef.filter isFlag).foldl (fun a l => a.set! (l - 16) none) last
      deadFlags g (n - 1) S' last (ws.foldl (fun s l => s.insert (4 * i + (l - 16))) set) live neutral
    | _, _ => deadFlags g (n - 1) S' last set (mark live [16, 17, 18, 19]) neutral

def kernelHints (p : Program) (j : Job) (neutral := false) : Job := Id.run do
  let some S := j.init p | return j
  let j := { j with dead := deadFlags (j.cfg p) j.steps S #[none, none, none, none] {} {} neutral }
  let some (S, _) := (j.init p).bind (fun S => runG (j.cfg p) j.steps S (.init j S)) | return j
  let some (_, B) := outAtoms S j.outs S.B | return j
  return { j with want := some ((Std.HashSet.ofList B.hits).toArray.qsort (· < ·)).toList }

/-- Hints that leave the contract and the function as they are. -/
def neutralHints (p : Program) (j : Job) : Job :=
  let k := kernelHints p j true
  if check p k == check p j then k else j

partial def infer (p : Program) (rq : Req) : Except String Found := do
  let nData := p.data.length
  let fixedBases := rq.regions.map (·.base) ++ (rq.pre.map (·.2) ++ rq.preAt.map (·.2)).filterMap (fun | .ptr b _ => some b | _ => none)
  let first0 := fixedBases.foldl (fun m b => max m (b + 1)) nData
  -- the bases of the segment that this one follows come next, moved up
  let lk := rq.like.getD default
  let known := (lk.pre.filter fun e => (lk.post.lookup e.1).isNone) ++ lk.post
  let nLike := known.foldl (fun m e => match e.2 with | .ptr b _ => max m (b + 1 - nData) | _ => m) 0
  let up (b : Nat) := if b < nData then b else first0 + (b - nData)
  let mut hints : Std.HashMap Nat Val := Std.HashMap.ofList (known.filterMap fun (pl, v) =>
    let pl := match pl with | .cell b k => Place.cell (up b) (k + big / 8) | pl => pl
    match v with
    | .ptr b o => some (placeKey pl, .ptr (up b) (if b < nData then o else o + BitVec.ofNat 64 big))
    | .c _ | .code _ => some (placeKey pl, v)
    | _ => none)
  let first := first0 + nLike
  let fixedAl := fun b => b < nData || rq.aligns.any (·.1 == b)
  -- first pass, repeated until nothing more is needed
  let mut ptrs : Array Place := #[]
  let mut consts : List (Place × Val) := []
  let mut als : List (Nat × Nat × Nat) := lk.aligns.filterMap fun a =>
    if a.1 - nData < nLike then some (up a.1, a.2.1, (a.2.2 + a.2.1 - big % a.2.1) % a.2.1) else none
  let mut start : List Loc := rq.ins.filterMap fun | .reg l => if isFlag l then some l else none | _ => none
  for w in rq.ins ++ rq.outs.getD [] ++ rq.pub ++ rq.preAt.map (·.1) ++ rq.alignAt.map (.mem ·.1 0) do
    let (some r) := (match w with | .mem r _ | .all r => some r | _ => none) | continue
    if hints.contains r then start := r :: start
    else if (rq.pre.lookup (.reg r)).isNone && !ptrs.contains (.reg r) then ptrs := ptrs.push (.reg r)
  for (w, v) in rq.preAt do
    let at0 := rq.pre ++ start.filterMap (fun r => hints[r]?.map (Place.reg r, ·)) ++
      ptrs.toList.mapIdx fun i pl => (pl, Val.ptr (first + i) (BitVec.ofNat 64 big))
    consts := consts ++ [(← watchPlace at0 w, v)]
  for (r, m, k) in rq.alignAt do
    let at0 := rq.pre ++ start.filterMap (fun r => hints[r]?.map (Place.reg r, ·)) ++
      ptrs.toList.mapIdx fun i pl => (pl, Val.ptr (first + i) (BitVec.ofNat 64 big))
    if let some (.ptr b o) := at0.lookup (.reg r) then als := wantAlign b o.toNat m k :: als.filter (·.1 != b)
  for w in rq.ins do
    let at0 := rq.pre ++ start.filterMap (fun r => hints[r]?.map (Place.reg r, ·)) ++
      ptrs.toList.mapIdx fun i pl => (pl, Val.ptr (first + i) (BitVec.ofNat 64 big))
    if let .ok pl := watchPlace at0 w then hints := hints.erase (placeKey pl)
  let mut res : Option P1 := none
  let openBases := (fixedBases.filter fun b => b ≥ nData && !rq.regions.any (·.base == b)).eraseDups
  for _ in [0:400] do
    let pre := rq.pre ++ consts ++ ptrs.toList.mapIdx fun i pl => (pl, Val.ptr (first + i) (BitVec.ofNat 64 big))
    let regions := rq.regions ++ (openBases ++ (List.range (nLike + ptrs.size)).map (first0 + ·)).map fun b =>
      (⟨b, 0, inBase, true⟩ : Region)
    let j : Job := { entry := rq.entry, regions, aligns := rq.aligns ++ als, pre, nArg := 0, pub := [], outs := [],
                     steps := 0, uses := rq.uses, path := rq.path, entries := rq.entries, stride := rq.stride }
    let some S := j.init p | throw "bad precondition"
    match pass1 p (j.cfg p) rq fixedAl (start.foldl P1.newReg { S, hints }) 0 with
    | .ok x =>
      let changed := x.seeded.filter fun (pl, v) => rq.keepOnly && pl != .reg 4 && valueAt x.S pl != preVal 0 v
      if changed.isEmpty then res := some x; break
      for (pl, v) in changed do
        hints := hints.erase (placeKey pl)
        if let (.reg r, .ptr ..) := (pl, v) then
          if start.contains r && !ptrs.contains pl then ptrs := ptrs.push pl
    | .error (.err s) => throw s
    | .error (.ptr pl) => ptrs := ptrs.push pl
    | .error (.const pl v) => consts := (pl, v) :: consts
    | .error (.align a) =>
      if als.any fun y => y.1 == a.1 && y.2.1 ≥ a.2.1 then throw s!"alignments of base {a.1} disagree: {als}, {a}"
      als := a :: als.filter (·.1 != a.1)
  let some x := res | throw "no fixed point"
  -- move the inferred bases to their lowest access
  let shift (b : Nat) : Nat :=
    if b < first0 then 0 else
    let lo := x.acc.foldl (fun m a => if a.1 == b then min m a.2.1 else m) (2 * inBase)
    if lo == 2 * inBase then big else lo / 8 * 8
  let shifts := (Array.range (first + ptrs.size)).map shift
  let sh (b : Nat) := shifts[b]!
  let mv : Place → Place
    | .cell b k => .cell b (k - sh b / 8)
    | pl => pl
  let mut regions := rq.regions
  for b in openBases ++ (List.range (nLike + ptrs.size)).map (first0 + ·) do
    let mine := x.acc.filter fun a => a.1 == b && a.2.1 < a.2.2.1
    let ws := (mine.filter (·.2.2.2)).map fun a => (a.2.1 - sh b, a.2.2.1 - sh b)
    let all := mine.map fun a => (a.2.1 - sh b, a.2.2.1 - sh b)
    if rq.hull then
      regions := regions ++ (mergeRanges (2 ^ 64) all).map fun r => ⟨b, r.1, r.2, !ws.isEmpty⟩
    else
      let wr := mergeRanges rq.gap ws
      let rd := (mergeRanges rq.gap all).filter fun r => !wr.contains r
      regions := regions ++ wr.map (fun r => ⟨b, r.1, r.2, true⟩) ++ rd.map fun r => ⟨b, r.1, r.2, false⟩
  let mvVal : Val → Val
    | .ptr b o => .ptr b (o - BitVec.ofNat 64 (sh b))
    | v => v
  let fixed := rq.pre ++ (consts ++ x.seeded.toList).map (fun e => (mv e.1, mvVal e.2)) ++
    ptrs.toList.mapIdx fun i pl => (mv pl, Val.ptr (first + i) (BitVec.ofNat 64 (big - sh (first + i))
      - BitVec.ofNat 64 (sh (first + i) - big)))
  let aligns := rq.aligns ++ (als.filter fun a => fixed.any fun e => match e.2 with | .ptr b _ => b == a.1 | _ => false).map
    fun a => (a.1, a.2.1, (a.2.2 + sh a.1) % a.2.1)
  let firstIns ← rq.ins.mapM (watchPlace fixed)
  let pubs ← rq.pub.mapM (watchPlace fixed)
  let key : Place → Nat
    | .reg l => l
    | .cell b k => (b + 1) * 2 ^ 40 + k
  let sorted (l : List Place) := (l.toArray.qsort fun a b => key a < key b).toList
  let found := sorted (x.ins.toList.map mv)
  let hard : Std.HashSet Nat := Std.HashSet.ofList (x.hard.toList.map (key ∘ mv))
  let all := firstIns ++ found.filter (!firstIns.contains ·)
  -- second pass: which inputs are computed with
  let j2 : Job := { entry := rq.entry, regions, aligns, pre := fixed ++ all.mapIdx (fun i pl => (pl, .inp i)),
                    nArg := all.length, pub := [], outs := [], steps := x.steps, uses := rq.uses, path := rq.path, entries := rq.entries, stride := rq.stride }
  let some S0 := j2.init p | throw "bad precondition (2)"
  let g2 := j2.cfg p
  let (S, G2) ← match runProbes p g2 {} x.steps 0 S0 (.init j2 S0) #[] with
    | .ok r => pure (r.1, r.2.1)
    | .error k => throw s!"second pass failed at {k}: {whyNot g2 x.applied S0}"
  if (match x.S.rip, S.rip with | .code a, .code b => a != b | .code _, _ | _, .code _ => true | _, _ => false) then
    throw s!"the second pass ended at {repr S.rip}: {whyNot g2 x.applied S0}"
  let isData (v : SV) : Bool := match v with
    | .n i => i ≥ all.length
    | .cat _ | .lazy .. => true
    | _ => false
  let isDataOrIn (v : SV) : Bool := match v with
    | .n _ | .cat _ | .lazy .. | .c _ => true
    | _ => false
  let outs ← match rq.outs with
    | some l => List.flatten <$> l.mapM fun
      | .all r => match fixed.lookup (.reg r) with
        | some (.ptr b _) =>
          let ks := (S.mem.written.filter fun x => x.1 == b && ((S.mem.getCell b x.2).map isDataOrIn).getD false).map (·.2)
          pure ((ks.toArray.qsort (· < ·)).toList.map (Place.cell b))
        | _ => throw s!"register {r} is not a pointer at entry"
      | w => do pure [← watchPlace fixed w]
    | none => pure (sorted ((touched S).filter fun pl =>
        (match rq.only with
         | some l => l.contains pl
         | none => match pl with | .reg l => !isFlag l | _ => true) && ((valueAt S pl).map fun v => isData v && !G2.hide S pl v).getD false))
  let roots0 := outs.flatMap (fun pl => ((valueAt S pl).map svAtoms).getD []) ++
    S.leaks.filterMap fun | .n i => some i | _ => none
  let live := liveSet S.B roots0
  let moved : Std.HashSet Nat := Std.HashSet.ofList (svAtoms S.rip ++ (touched S).filterMap fun pl =>
    match valueAt S pl with | some (.n i) => some i | _ => none)
  let idx := all.zipIdx
  let isArg (pl : Place) (i : Nat) := i < firstIns.length || live.contains i || pubs.contains pl
  let args := idx.filter fun (pl, i) => isArg pl i
  let pass := idx.filter fun (pl, i) => !isArg pl i &&
    (match pl with
     | .cell .. => !hard.contains (key pl)
     | .reg _ => moved.contains i)
  let order := (args ++ pass).map (·.1)
  let job : Job := { j2 with pre := fixed ++ order.mapIdx (fun i pl => (pl, .inp i)), nArg := args.length,
                             pub := if rq.pubAll then List.range args.length else pubs.map (order.idxOf ·), outs }
  let job := if rq.kernel then kernelHints p job else job
  let some S0 := job.init p | throw "bad precondition (3)"
  let (S, G, probes) ← match runProbes p (job.cfg p) (Std.HashMap.ofList rq.probes) x.steps 0 S0 (.init job S0) #[] with
    | .ok r => pure r
    | .error k => throw s!"third pass failed at {k}"
  if (match x.S.rip, S.rip with | .code a, .code b => a != b | .code _, _ | _, .code _ => true | _, _ => false) then
    throw s!"the third pass ended at {repr S.rip}"
  match job.finish S (G.hide S) with
  | some (c, fn) =>
    if !c.wellFormed p then throw "the contract is not well formed (see WellFormed.lean)"
    if !G.final S c then throw "stack discipline: at the end, an open call is not in the contract or a result lay below the red zone"
    return { job, c, fn, probes, like := rq.like }
  | none =>
    let bad := outs.filter fun pl => match valueAt S pl with
      | some (.c _) | some (.n _) | some (.cat _) | some (.lazy ..) => false
      | _ => true
    throw s!"the final check failed; results without a value: {repr bad}; observed: {repr S.leaks}"

end Isa.Sym
