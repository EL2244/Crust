import Isa.A64.AbiJobs
import Isa.AbiInfer
/-!
# Finding the jobs of an AArch64 function

The x86 inference (`AbiInfer.lean`) with this standard's places: sp is a multiple of 16 at the call, the frame is
aligned by `and sp, xN, #-m`, and nothing lies above sp at entry.  Nothing here is trusted: `A64.check` decides.
-/
namespace Isa.A64
open Isa Core X86 Sym

/-- What a replay of the whole function shows (the stack pointer is `spLoc`; the frame is aligned by an and into sp). -/
partial def replay (g : Cfg) (isIn : Nat → Bool) (n : Nat) (S : St) (visits : Std.HashMap Nat Nat) (s : Seen) : Seen :=
  if n == 0 then s else
  let i := match S.rip with | .code i => i | _ => 0
  let acc : List (Nat × Nat × Bool) := match findUse g S i with
    | some u =>
      let μ := guessBases S g.nData u.c.pre (guessBases S g.nData u.c.pre [])
      u.c.regions.filterMap fun r => (μ.region g.nData r).map fun x => (x.base, x.lo, x.w)
    | none => match ((g.code.get i).bind Core.sem).bind (·.acc) with
      | some a => match evalE g i S.regs [] a.addr S.B with
        | (.p b o, _) => if a.size > 0 then [(b, o.toNat, !a.store.isEmpty)] else []
        | _ => []
      | none => []
  let mine := acc.filter (·.1 == g.nData)
  let s := { s with lowest := mine.foldl (fun m (a : Nat × Nat × Bool) => min m a.2.1) s.lowest,
                    written := mine.foldl (fun m (a : Nat × Nat × Bool) => if a.2.2 then min m a.2.1 else m) s.written }
  let s := match s.mask, findUse g S i, g.code.get i with
    | none, none, some { mn := .a (.logic .and false false true 32 n (.imm v)), .. } =>
      match (if n == 32 then S.regs.get spLoc else if n < 31 then S.regs.get (xLoc n) else none) with
      | some (.p _ o) => { s with mask := some ((-v).toNat, o.toNat, s.written) }
      | _ => s
    | _, _, _ => s
  match stepS g S with
  | none => s
  | some S =>
    let j := match S.rip with | .code j => j | _ => 0
    let k := visits.getD j 0 + 1
    replay g isIn (n - 1) S (visits.insert j k) (if acc.any (isIn ·.1) then { s with cut := (j, k) } else s)

/-- The instructions that are reachable from `entry` (after `ret`, `b` and `udf` nothing follows). -/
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
    let some μ := Core.sem ins | continue
    res := μ :: res
    todo := ins.ops.filterMap (fun | .label (.code j) => some j | .mem { sym := some (.code j), .. } => some j | _ => none) ++ todo
    if !(ins.mn == .a .ret || ins.mn == .a .b || ins.mn == .a .udf) then todo := (i + 1) :: todo
  return res

/-- The registers outside this standard's saved list that no instruction reachable from the entry assigns. -/
def untouched (p : Program) (entry : Nat) : List Loc :=
  let set := Std.HashSet.ofList ((reachable p entry).flatMap fun μ => μ.sets.map (·.1) ++ μ.undef)
  (List.range Loc.count).filter fun l => !set.contains l && !calleeSaved.contains l

/-- FPCR = 0 where floating point is reached and FPCR is not set. -/
def expectedFpcr (p : Program) (entry : Nat) : Option W :=
  let l := reachable p entry
  if l.any (fun μ => (readsMicro μ ++ μ.require.flatMap readsE).contains fpcrLoc) &&
    !l.any (·.sets.any (·.1 == fpcrLoc)) then some 0 else none

/-- Why `abiCheck` refuses. -/
def explain (g : Sig) (nD : Nat) (c1 c2 : Contract) : String :=
  let k1 := c1.after (atCall g nD)
  let k2 := c2.after k1
  let dirty := ((c1.post ++ c2.post).map (·.1)).eraseDups.filter fun P => P.own nD && P != .reg ret && !(k2 P).clean nD
  let lost := (calleeSaved ++ g.kept).filter fun l => !(k2 (.reg l) == atCall g nD (.reg l))
  s!"not cleared ({dirty.length}): {repr (dirty.take 12)}; not restored: {lost}; sp: {repr (k2 (.reg spLoc))}; " ++
  s!"return: {repr (c2.known k1 c2.exit)}; outputs: {repr ((g.cells nD true c2.post).map fun x => x.1.filter (!·.pure))}"

def inferEntry (p : Program) (entry : Nat) (args : List Arg) (alias clears status : Bool) (uses : List Use)
    (cut : Option (Nat × Nat) := none) (mxv : Option W := none) (least : Nat := 0) (keep : Bool := true) :
    Except String (Entry × Found × Found) := do
  let mxv := if clears then mxv else mxv.orElse fun _ => expectedFpcr p entry
  let nD := p.data.length
  let ia := args.zipIdx
  let inCells := (ia.filter (!·.1.out)).flatMap fun a => cellsOf (argReg a.2) a.1.size
  let st := if status then [Watch.reg ret] else []
  -- the whole function on a large stack
  let S0 := 2 ^ 18
  let g0 : Sig := ⟨entry, args, S0, false, clears, mxv, [], none, []⟩
  let x0 ← (infer p { entry, regions := regions2 g0 nD, aligns := [(nD, 4096, 0)], pre := pre1 g0 nD, uses,
                      ins := if mxv.isSome then [] else [.reg fpcrLoc], only := some [] }).mapError ("whole function: " ++ ·)
  let some I := x0.job.init p | throw "bad start"
  let seen := replay (x0.job.cfg p) (fun b => b > nD && !(args.getD (b - nD - 1) default).out) x0.job.steps I {}
    { lowest := S0, written := S0 }
  let seen := { seen with cut := cut.getD seen.cut }
  let (m, x, top) := seen.mask.getD (16, 0, 0)
  let m := max m 16
  let r0 := ((List.range (m / 16)).map (16 * ·)).foldl (fun b r => if (r + x) % m > (b + x) % m then r else b) 0
  let top := min top (max x (top - (r0 + x) % m))
  let more := (r0 + x) % m - x % m
  let stack := max (max least 16) ((S0 - (if seen.lowest < top then seen.lowest - more else seen.lowest) + 15) / 16 * 16)
  let g : Sig := ⟨entry, args, stack, alias, clears, mxv, if clears || !keep then [] else untouched p entry, none, []⟩
  let aligns := [(nD, m, (r0 + m - stack % m) % m)]
  let mx := if mxv.isSome || x0.c.post.contains (.reg fpcrLoc, .inp 0) then [] else [Watch.reg fpcrLoc]
  let done (x1 x2 : Found) : Except String (Entry × Found × Found) := do
    let x1 := { x1 with job := { x1.job with once := alias } }
    let x2 := { x2 with job := { x2.job with once := alias } }
    let e : Entry := ⟨g, m, r0, top - (S0 - stack), x1.job, x2.job⟩
    if !keep then return (e, x1, x2)
    if !abiCheck g nD m r0 x1.c x2.c then throw (explain g nD x1.c x2.c)
    let w := wiring g nD x1.c x2.c x2.fn.nIn
    for i in [0 : m / 16] do
      if !checkAt p e x1.fn x2.fn w (16 * i) then throw s!"the check fails for sp = {16 * i} mod {m} (is a byte of a buffer read or written twice?)"
    return (e, x1, x2)
  if !alias then
    let places ← inCells.mapM (watchPlace (pre1 g nD))
    let x1 ← found p { entry, regions := regions1 g nD, aligns, nArg := places.length, pub := [], outs := [], steps := 0,
                       pre := pre1 g nD ++ places.mapIdx (fun i pl => (pl, .inp i)), uses := [] }
    let outCells := (ia.filter (·.1.out)).flatMap fun a => cellsOf (argReg a.2) a.1.size
    let x2 ← (infer p { entry, regions := regions2 g nD, aligns, pre := pre1 g nD, ins := inCells ++ mx,
                        outs := some (outCells ++ st), uses }).mapError ("function: " ++ ·)
    done x1 x2
  else
    let rq1 : Req := { entry, stop := .at seen.cut.1 seen.cut.2, regions := regions1 g nD, aligns, pre := pre1 g nD,
                       ins := inCells ++ mx, only := some [], uses }
    let y1 ← (infer p rq1).mapError ("up to the last access to an input (an output is written before?): " ++ ·)
    let fixed := y1.c.post.filter fun | (_, .c _) | (_, .ptr ..) | (_, .code _) => true | _ => false
    let outs := (ia.filter (·.1.out)).zipIdx
    let spare := outs.map fun (a, k) => (Place.reg (21 + k), Val.ptr (nD + 1 + a.2) 0)
    let y2 ← (infer p { entry := seen.cut.1, regions := regions2 g nD, aligns, pre := fixed ++ spare,
                        outs := some (outs.flatMap (fun (a, k) => cellsOf (21 + k) a.1.size) ++ st), uses }).mapError
      ("after the last access to an input: " ++ ·)
    let pre := y2.job.pre.filter fun e => !spare.contains e
    let x2 ← found p { y2.job with pre }
    let x1 ← infer p { rq1 with only := some (y2.job.pre.filterMap fun | (pl, .inp i) => if i < y2.job.nArg then some pl else none | _ => none) }
    done x1 x2

def Entry.text64 (name : String) (e : Entry) : String := "abi64" ++ ((e.text name).drop 3).toString

end Isa.A64
