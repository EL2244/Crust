import Isa.AbiJobs
import Isa.Sym.Infer
/-!
# Finding the jobs of a System V function

Nothing here is trusted: `inferEntry` guesses the stack size, the alignment, the point at which all inputs have
been read and the two jobs; `Entry.check` decides.
-/
namespace Isa
open Core X86 Sym

/-- What a replay of the whole function shows. -/
structure Seen where
  lowest : Nat
  mask : Option (Nat × Nat × Nat) := none    -- modulus, stack pointer before the alignment, lowest byte written before
  cut : Nat × Nat := (0, 0)                  -- instruction after the last access to an input, and which visit
  written : Nat

partial def replay (g : Cfg) (isIn : Nat → Bool) (n : Nat) (S : St) (visits : Std.HashMap Nat Nat) (s : Seen) : Seen :=
  if n == 0 then s else
  let i := match S.rip with | .code i => i | _ => 0
  let acc : List (Nat × Nat × Bool) := match findUse g S i with
    | some u =>
      let μ := guessBases S g.nData u.c.pre (guessBases S g.nData u.c.pre [])
      u.c.regions.filterMap fun r => (μ.region g.nData r).map fun x => (x.base, x.lo, x.w)
    | none => match ((g.code.get i).bind sem).bind (·.acc) with
      | some a => match evalE g i S.regs [] a.addr S.B with
        | (.p b o, _) => if a.size > 0 then [(b, o.toNat, !a.store.isEmpty)] else []
        | _ => []
      | none => []
  let mine := acc.filter (·.1 == g.nData)
  let s := { s with lowest := mine.foldl (fun m (a : Nat × Nat × Bool) => min m a.2.1) s.lowest,
                    written := mine.foldl (fun m (a : Nat × Nat × Bool) => if a.2.2 then min m a.2.1 else m) s.written }
  let s := match s.mask, findUse g S i, g.code.get i, S.regs.get rsp with
    | none, none, some { mn := .s .and, ops := [.r 4 64, .imm v], .. }, some (.p _ o) =>
      { s with mask := some ((-v).toNat, o.toNat, s.written) }
    | _, _, _, _ => s
  match stepS g S with
  | none => s
  | some S =>
    let j := match S.rip with | .code j => j | _ => 0
    let k := visits.getD j 0 + 1
    replay g isIn (n - 1) S (visits.insert j k) (if acc.any (isIn ·.1) then { s with cut := (j, k) } else s)

/-- The instructions that are reachable from `entry`. -/
partial def reachable (p : Program) (entry : Nat) : List Micro := Id.run do
  let code := p.code.toArray
  let mut seen : Std.HashSet Nat := {}
  let mut res := []
  let mut todo := [entry]
  while !todo.isEmpty do
    let i := todo.head!
    todo := todo.tail!
    if seen.contains i then continue
    seen := seen.insert i
    let some ins := code[i]? | continue
    let some μ := sem ins | continue
    res := μ :: res
    todo := ins.ops.filterMap (fun | .label (.code j) => some j | .mem { sym := some (.code j), .. } => some j | _ => none) ++ todo
    if ins.mn != .s .ret && ins.mn != .s .jmp then todo := (i + 1) :: todo
  return res

/-- The registers that none of them assigns. -/
def untouched (p : Program) (entry : Nat) : List Loc :=
  let set := Std.HashSet.ofList ((reachable p entry).flatMap fun μ => μ.sets.map (·.1) ++ μ.undef)
  (List.range Loc.count).filter fun l => !set.contains l && !calleeSaved.contains l

/-- The value of MXCSR that a function expects which depends on it and does not set it. -/
def expectedMx (p : Program) (entry : Nat) : Option W :=
  let l := reachable p entry
  if l.any (fun μ => (readsMicro μ ++ μ.require.flatMap readsE).contains Loc.mxcsr) &&
    !l.any (·.sets.any (·.1 == Loc.mxcsr)) then some 0x1fbf else none

def cellsOf (r size : Nat) : List Watch := (List.range ((size + 7) / 8)).map fun (k : Nat) => .mem r (8 * k)

def found (p : Program) (job : Job) : Except String Found :=
  match check p job with
  | some (c, fn) => pure { job, c, fn, probes := #[] }
  | none => throw "the check of an adjusted job failed"

/-- Why `abiCheck` refuses. -/
def explain (g : Sig) (nD : Nat) (c1 c2 : Contract) : String :=
  let k1 := c1.after (g.atCall nD)
  let k2 := c2.after k1
  let dirty := ((c1.post ++ c2.post).map (·.1)).eraseDups.filter fun P => P.own nD && P != .reg rax && !(k2 P).clean nD
  let lost := g.saved.filter fun l => !(k2 (.reg l) == g.atCall nD (.reg l) || k2 (.reg l) == .low (.reg l) 0)
  s!"not cleared ({dirty.length}): {repr (dirty.take 12)}; not restored: {lost}; rsp: {repr (k2 (.reg rsp))}; " ++
  s!"return: {repr (c2.known k1 c2.exit)}; outputs: {repr ((g.cells nD true c2.post).map fun x => x.1.filter (!·.pure))}"

def inferEntry (p : Program) (entry : Nat) (args : List Arg) (alias clears status : Bool) (uses : List Use)
    (cut : Option (Nat × Nat) := none) (mxv : Option W := none) (least : Nat := 0) (keep : Bool := true) (k0 : Option W := none) (lost : List Loc := []) :
    Except String (Entry × Found × Found) := do
  let mxv := if clears then mxv else mxv.orElse fun _ => expectedMx p entry
  let nD := p.data.length
  let ia := args.zipIdx
  let inCells := (ia.filter (!·.1.out)).flatMap fun a => cellsOf (argReg a.2) a.1.size
  let st := if status then [Watch.reg rax] else []
  -- the whole function on a large stack
  let S0 := 2 ^ 18
  let g0 : Sig := ⟨entry, args, S0, false, clears, mxv, [], k0, lost⟩
  let x0 ← (infer p { entry, regions := g0.regions2 nD, aligns := [(nD, 4096, 8)], pre := g0.pre1 nD, uses,
                      ins := if mxv.isSome then [] else [.reg Loc.mxcsr], only := some [] }).mapError ("whole function: " ++ ·)
  let some I := x0.job.init p | throw "bad start"
  let seen := replay (x0.job.cfg p) (fun b => b > nD && !(args.getD (b - nD - 1) default).out) x0.job.steps I {}
    { lowest := S0, written := S0 }
  let seen := { seen with cut := cut.getD seen.cut }
  let (m, x, top) := seen.mask.getD (16, 8, 0)
  let m := max m 16
  let r0 := ((List.range (m / 16)).map (16 * · + 8)).foldl (fun b r => if (r + x) % m > (b + x) % m then r else b) 8
  let top := min top (max x (top + 8 - (r0 + x) % m))
  let more := (r0 + x) % m - (8 + x) % m
  let stack := max (max least 8) ((S0 - (if seen.lowest < top then seen.lowest - more else seen.lowest) + 7) / 8 * 8)
  let g : Sig := ⟨entry, args, stack, alias, clears, mxv, if clears || !keep then [] else untouched p entry, k0, lost⟩
  let aligns := [(nD, m, (r0 + m - stack % m) % m)]
  let mx := if mxv.isSome || x0.c.post.contains (.reg Loc.mxcsr, .inp 0) then [] else [Watch.reg Loc.mxcsr]
  let done (x1 x2 : Found) : Except String (Entry × Found × Found) := do
    let x1 := { x1 with job := { x1.job with once := alias } }
    let x2 := { x2 with job := { x2.job with once := alias } }
    let e : Entry := ⟨g, m, r0, top - (S0 - stack), x1.job, x2.job⟩
    if !keep then return (e, x1, x2)
    if !abiCheck g nD m r0 x1.c x2.c then throw (explain g nD x1.c x2.c)
    let w := wiring g nD x1.c x2.c x2.fn.nIn
    for i in [0 : m / 16] do
      if !e.checkAt p x1.fn x2.fn w (16 * i + 8) then throw s!"the check fails for rsp = {16 * i + 8} mod {m} (is a byte of a buffer read or written twice?)"
    return (e, x1, x2)
  if !alias then
    let places ← inCells.mapM (watchPlace (g.pre1 nD))
    let x1 ← found p { entry, regions := g.regions1 nD, aligns, nArg := places.length, pub := [], outs := [], steps := 0,
                       pre := g.pre1 nD ++ places.mapIdx (fun i pl => (pl, .inp i)), uses := [] }
    let outCells := (ia.filter (·.1.out)).flatMap fun a => cellsOf (argReg a.2) a.1.size
    let x2 ← (infer p { entry, regions := g.regions2 nD, aligns, pre := g.pre1 nD, ins := inCells ++ mx,
                        outs := some (outCells ++ st), uses }).mapError ("function: " ++ ·)
    done x1 x2
  else
    let rq1 : Req := { entry, stop := .at seen.cut.1 seen.cut.2, regions := g.regions1 nD, aligns, pre := g.pre1 nD,
                       ins := inCells ++ mx, only := some [], uses }
    let y1 ← (infer p rq1).mapError ("up to the last access to an input (an output is written before?): " ++ ·)
    let lows := y1.c.post.filterMap fun | (pl, .low _ hi) => some (pl, hi) | _ => none
    let fixed := y1.c.post.filter fun | (_, .c _) | (_, .ptr ..) | (_, .code _) => true | _ => false
    let outs := (ia.filter (·.1.out)).zipIdx
    let spare := outs.map fun (a, k) => (Place.reg (21 + k), Val.ptr (nD + 1 + a.2) 0)
    let y2 ← (infer p { entry := seen.cut.1, regions := g.regions2 nD, aligns,
                        pre := fixed ++ spare ++ lows.map fun (pl, hi) => (pl, .c (lowWith 0x1f80 hi)),
                        outs := some (outs.flatMap (fun (a, k) => cellsOf (21 + k) a.1.size) ++ st), uses }).mapError
      ("after the last access to an input: " ++ ·)
    let n := y2.job.nArg
    let pre := y2.job.pre.filterMap fun
      | (pl, .inp i) => some (pl, .inp (if i < n then i else i + lows.length))
      | e => if spare.contains e || lows.any (·.1 == e.1) then none else some e
    let x2 ← found p { y2.job with
      nArg := n + lows.length
      pre := pre ++ lows.zipIdx.flatMap fun ((pl, hi), k) => [(pl, .inp (n + k)), (pl, .low (n + k) hi)] }
    let x1 ← infer p { rq1 with only := some (y2.job.pre.filterMap fun | (pl, .inp i) => if i < n then some pl else none | _ => none) }
    done x1 x2

def Entry.text (name : String) (e : Entry) : String :=
  let b (x : Bool) := if x then "1" else "0"
  s!"abi {name} {e.sig.entry} {e.sig.stack} {b e.sig.alias} {b e.sig.clears}{match e.sig.mx with | some v => s!":{v.toNat}" | none => ""} {e.m} {e.r0} {e.top} " ++
    " ".intercalate (e.sig.args.map fun a => (if a.out then "out:" else "in:") ++ toString a.size) ++
    String.join (e.sig.kept.map fun l => s!" keep:{l}") ++ String.join (e.sig.k0.toList.map fun k => s!" keep:k0:{k.toNat}") ++
    String.join (e.sig.lost.map fun l => s!" keep:lose:{l}") ++ "\n"

def parseArg (s : String) : Except String Arg :=
  match s.splitOn ":" with
  | [k, n] => match n.toNat? with
    | some n => pure ⟨n, k == "out"⟩
    | none => throw s!"argument {s}"
  | _ => throw s!"argument {s}"

end Isa
