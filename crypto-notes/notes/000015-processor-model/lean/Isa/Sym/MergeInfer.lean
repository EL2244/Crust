import Isa.Sym.Infer
import Isa.Sym.Merge
/-!
# Finding one contract for both outcomes of a branch

Nothing here is trusted: `check` and `joinOk` decide.
-/
namespace Isa.Sym
open Core X86

structure Joined where
  a : Found
  b : Found
  t : Fn
  e : Fn
  m : Fn
  c : Contract

/-- Where the bases of a job go: new base and shift in bytes. -/
abbrev Moves := List (Nat × Nat × Nat)

def Moves.place (μ : Moves) : Place → Option Place
  | .cell b k => (μ.lookup b).map fun (b', d) => .cell b' (k + d / 8)
  | pl => some pl

def Moves.val (μ : Moves) : Val → Val
  | .ptr b o => match μ.lookup b with
    | some (b', d) => .ptr b' (o + BitVec.ofNat 64 d)
    | none => .ptr b o
  | v => v

def Moves.job (μ : Moves) (j : Job) : Job :=
  let base (b : Nat) := (μ.lookup b).getD (b, 0)
  { j with regions := j.regions.map fun r => let (b, d) := base r.base; ⟨b, r.lo + d, r.hi + d, r.w⟩
           aligns := j.aligns.map fun a => let (b, d) := base a.1; (b, a.2.1, (a.2.2 + a.2.1 - d % a.2.1) % a.2.1)
           pre := j.pre.map fun e => ((μ.place e.1).getD e.1, μ.val e.2)
           outs := j.outs.map fun pl => (μ.place pl).getD pl }

/-- Gives the same number and origin to bases that the same place points to. -/
def commonBases (nD : Nat) (a b : Job) : Moves × Moves := Id.run do
  let ptrs (j : Job) := j.pre.filterMap fun | (pl, .ptr x o) => if x ≥ nD then some (pl, x, o.toInt) else none | _ => none
  let mut ma : Moves := []
  let mut mb : Moves := []
  let mut next := nD
  for _ in [0:4] do
    for (pl, x, o) in ptrs a do
      if (ma.lookup x).isSome then continue
      let some pl' := ma.place pl | continue
      match (ptrs b).find? fun (ql, y, _) => (mb.lookup y).isNone && mb.place ql == some pl' with
      | some (_, y, o') => ma := (x, next, (max o o' - o).toNat) :: ma; mb := (y, next, (max o o' - o').toNat) :: mb; next := next + 1
      | none => pure ()
  for (_, x, _) in ptrs a do
    if (ma.lookup x).isNone then ma := (x, next, 0) :: ma; next := next + 1
  for (_, y, _) in ptrs b do
    if (mb.lookup y).isNone then mb := (y, next, 0) :: mb; next := next + 1
  return (ma, mb)

def unionRegions (l : List Region) : List Region :=
  (l.map (·.base)).eraseDups.flatMap fun b =>
    let mine := l.filter (·.base == b)
    let wr := mergeRanges 0 ((mine.filter (·.w)).map fun r => (r.lo, r.hi)).toArray
    let rd := (mergeRanges 0 (mine.map fun r => (r.lo, r.hi)).toArray).filter (!wr.contains ·)
    wr.map (fun r => ⟨b, r.1, r.2, true⟩) ++ rd.map fun r => ⟨b, r.1, r.2, false⟩

def inferJoin (p : Program) (rq : Req) (t e : Nat) : Except String Joined := do
  let nD := p.data.length
  let xa ← match infer p { rq with path := [true], pubAll := true } with
    | .ok x => pure x
    | .error _ =>     -- the results may lie where this outcome touches nothing
      ((fun x => { x with job := { x.job with outs := [] } }) <$>
        infer p { rq with path := [true], pubAll := true, outs := none }).mapError ("taken: " ++ ·)
  let xb ← (infer p { rq with path := [false], pubAll := true }).mapError ("not taken: " ++ ·)
  let (ma, mb) := if rq.regions.isEmpty then commonBases nD xa.job xb.job else ([], [])
  let (ja, jb) := (ma.job xa.job, mb.job xb.job)
  let fixed := ((ja.pre ++ jb.pre).filter (fun e => !(e.2 matches .inp _))).eraseDups
  let ins (j : Job) (arg : Bool) := j.pre.filterMap fun
    | (pl, .inp i) => if (i < j.nArg) == arg then some pl else none
    | _ => none
  let regions := unionRegions (ja.regions ++ jb.regions)
  let als := ja.aligns ++ jb.aligns
  let aligns := (als.filter fun a => als.all fun y => y.1 != a.1 || y.2.1 ≤ a.2.1).eraseDups
  let free (l : List Place) := l.eraseDups.filter fun pl => (fixed.lookup pl).isNone
  let mk (j : Job) (args pass outs : List Place) : Job :=
    { j with regions, aligns, pre := fixed ++ (args ++ pass).mapIdx (fun i pl => (pl, .inp i)), nArg := args.length,
             pub := List.range args.length, outs }
  let args0 := free (ins ja true ++ ins jb true)
  let pass0 := (free (ins ja false ++ ins jb false)).filter (!args0.contains ·)
  let run (j : Job) : Except String (Contract × Fn) :=
    match check p j with
    | some r => pure r
    | none => throw "the check with the common contract failed"
  -- what each outcome leaves in the places that are results of either
  let (ca, _) ← run (mk ja args0 pass0 [])
  let (cb, _) ← run (mk jb args0 pass0 [])
  let all0 := args0 ++ pass0
  let isPtr (v : Option Val) := match v with | some (.ptr ..) | some (.code _) => true | _ => false
  let dead := rq.dead.filterMap fun x => (watchPlace fixed x).toOption
  let live (pl : Place) := rq.dead.isEmpty || !dead.contains pl && match pl, fixed.lookup (.reg rsp) with
    | .reg l, _ => l < 16
    | .cell b k, some (.ptr b' o) => b != b' || o.toNat ≤ 8 * k
    | _, _ => true
  let copies := if rq.dead.isEmpty then [] else (ca.post ++ cb.post).filterMap fun e =>
    if (e.2 matches .inp _ | .c _) && ca.post.lookup e.1 != cb.post.lookup e.1 then some e.1 else none
  let outs := ((ja.outs ++ jb.outs ++ copies).eraseDups.filter live).filter fun pl =>
    rq.outs.isSome || !(isPtr (ca.post.lookup pl) || isPtr (cb.post.lookup pl) || (fixed.lookup pl).isSome)
  let need := outs.flatMap fun pl => [ca, cb].flatMap fun c => match c.post.lookup pl with
    | none => [pl]
    | some (.inp i) => [all0[i]!]
    | _ => []
  let args := (args0 ++ free need).eraseDups
  let pass := pass0.filter (!args.contains ·)
  let fin (j : Job) (outs : List Place) := check p (mk j args pass outs)
  let outs := if rq.outs.isSome then outs else outs.filter fun pl => (fin ja [pl]).isSome && (fin jb [pl]).isSome
  let (ja, jb) := (mk ja args pass outs, mk jb args pass outs)
  let (ca, fa) ← run ja
  let (cb, fb) ← run jb
  let post := ((ca.post ++ cb.post).map (·.1)).eraseDups.map fun pl =>
    match ca.post.lookup pl, cb.post.lookup pl with
    | some v, some w => (pl, if v == w then v else .any)
    | _, _ => (pl, .any)
  let c := { ca with post }
  let some a := branchOf fa fb | throw "the outcomes are not those of one branch (a second branch needs its own join)"
  let r : Joined := ⟨{ xa with job := ja, c := ca, fn := fa }, { xb with job := jb, c := cb, fn := fb },
    thenFn fa a, elseFn fb, joinFn fa.nIn fa.outs.length t e, c⟩
  if !joinOk ca cb c fa fb r.t r.e r.m t e then
    throw s!"the outcomes do not join; exits {repr ca.exit} and {repr cb.exit}"
  return r

end Isa.Sym
