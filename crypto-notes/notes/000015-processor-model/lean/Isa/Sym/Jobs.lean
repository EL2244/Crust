import Isa.AbiInfer
import Isa.Layer
import Isa.Routine
import Isa.RelocFind
import Isa.Sym.MergeInfer
import Isa.Text
/-!
# Job files

A job file lists segments of a program and what is fixed of each; the rest is inferred (`Infer.lean`).
Nothing here is trusted.

```
first N                     -- number of the next segment's function (default: 0, 1, ..)
seg NAME LABEL[+N]          -- a segment and its entry; LABEL-N counts back (`filler`s don't count); @X, @X#2: the first, second note `cut X`
  stop ret | stop LABEL[+N] [TIMES]
  region B0 LO HI w|r       -- B0, B1, ..: bases chosen by the file (after the data blocks)
  align B0 MODULUS RESIDUE  -- or of the pointer in a register: align rsp 64 0
  ptr PLACE B0 OFFSET       -- PLACE: a register, B0:K (cell K of base B0) or [rsp+8]; the base may be a data label
  const PLACE VALUE
  code PLACE LABEL
  in WORDS / out WORDS / pub WORDS / pub all
  out auto                  -- the results that the callers in this file use
  use NAME ..               -- earlier segments, applied by their contracts
  after NAME                -- pointers and constants that are read here are as at the end of that segment
  like NAME                 -- the same, for those only that this segment leaves as they are (and rsp)
  path 0 1 ..               -- outcomes of branches on public data
  strict                    -- fail where none of the contracts for an entry fits (default: run the code inline)
  kernel                    -- add the hints that make a check in the kernel faster
  entries N                 -- of tables that are read at pointer + public index (default: by the width of the index)
  stride N                  -- of these tables (default: by the way the index was computed)
  hull / gap N
  probe LABEL[+N] WORDS
end
import NAME X.con SEG FILE ..  -- the contract SEG of X.con, which is about the program of the files, as segment NAME
layer NAME LABEL STACK|- void|status MXCSR|- ARG ..  -- the contract of a System V function (`Sig.contract`), assumed
routine NAME LABEL void|status MXCSR|- ARG ..  -- the same with words in registers (w) and buffers read and written (io:N)
  dead WORDS                -- in a merge without `out`: these are no results
havoc NAME SEG              -- the contract of SEG with the words of its regions as results, assumed
quiet NAME SEG              -- the contract of SEG without its public inputs, assumed
entry NAME LABEL ARG ..     -- a System V function; ARG: in:BYTES or out:BYTES; gives segments NAME_1, NAME_2
  apart                     -- outputs don't overlap inputs
  keeps                     -- registers and stack are not cleared
  public                    -- for `abi_public`: no further registers are kept, and the whole is checked there
  void                      -- no result in rax
  lose N ..                 -- the registers with these numbers are not kept
  const mxcsr VALUE         -- expected at the call
  gap N                     -- at least N bytes of stack
  stop LABEL[+N] [TIMES]    -- where NAME_1 ends; default: after the last access to an input
  use NAME ..
end
merge NAME LABEL .. end     -- as seg, for both outcomes of its one branch on data: NAME_1 (taken), NAME_0 and their
                               join NAME (with the helper functions NAME_t, NAME_f); all arguments are public
```
WORDS: `rax`, `k1`, `cf`, `v3.1` (lane 1 of vector register 3), `v3x4` (lanes 0..3), `[rsi-128]`,
`[rsi-128]x9` (nine words), `[rsi]x10:32` (ten words, 32 bytes apart), `[B1+48]x6` (by a base of the file); addresses by the registers at entry
(for probes: at the probe); as a result also `*rdi`: every word written through the base of that register.
-/
namespace Isa.Sym
open Core X86

def regNames : List (String × Loc) :=
  ["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15",
   "cf", "zf", "sf", "of", "mxcsr"].zipIdx ++ (List.range 8).map (fun i => (s!"k{i}", Loc.k i)) ++
  -- AArch64: x0 .. x30, the stack pointer, FPCR and FPSR (A64/Sem.lean)
  (List.range 31).map (fun i => (s!"x{i}", A64.xLoc i)) ++ [("sp", A64.spLoc), ("fpcr", A64.fpcrLoc), ("fpsr", A64.fpsrLoc)]

def locName (l : Loc) : String :=
  if l ≥ 32 then s!"v{(l - 32) / 8}.{(l - 32) % 8}" else ((regNames.find? (·.2 == l)).map (·.1)).getD s!"loc{l}"

def num (s : String) : Except String Int := parseInt s.toList

def nat (s : String) : Except String Nat := (·.toNat) <$> num s

def parseLoc (s : String) : Except String Loc :=
  match regNames.lookup s with
  | some l => pure l
  | none =>
    if let some l := (s.dropPrefix? "loc").bind (·.toString.toNat?) then pure l else
    match (s.drop 1).toString.splitOn "." with
    | [a, b] => if s.startsWith "v" then do pure (Loc.v (← nat a) (← nat b)) else throw s!"register {s}"
    | _ => throw s!"register {s}"

def parseWords (nD : Nat) (s : String) : Except String (List Watch) := do
  if s.startsWith "*" then pure [.all (← parseLoc (s.drop 1).toString)] else
  if s.startsWith "[" then
    let [a, rest] := (s.drop 1).toString.splitOn "]" | throw s!"words {s}"
    let r := String.ofList (a.toList.takeWhile Char.isAlphanum)
    let d := (a.drop r.length).toString
    let d ← if d.isEmpty then pure 0 else if d.startsWith "+" then num (d.drop 1).toString else num d
    let (n, st) ← match (rest.drop 1).toString.splitOn ":" with
      | [""] => pure (1, (8 : Int))
      | [n] => do pure (← nat n, 8)
      | [n, st] => do pure (← nat n, ← num st)
      | _ => throw s!"words {s}"
    if r.startsWith "B" then
      let b ← nat (r.drop 1).toString
      return (List.range n).map fun (i : Nat) => .cell (nD + b) ((d + st * i) / 8).toNat
    let r ← parseLoc r
    pure ((List.range n).map fun (i : Nat) => .mem r (d + st * i))
  else
    match s.splitOn "x" with
    | [a, n] =>
      if s.startsWith "v" then do
        let v ← nat (a.drop 1).toString
        pure ((List.range (← nat n)).map fun i => .reg (Loc.v v i))
      else do pure [.reg (← parseLoc s)]
    | _ => do pure [.reg (← parseLoc s)]

/-- A filler instruction: a no-op (but at the entry of a function), a fence, a prefetch of a symbol,
or the zero for the index of the load from the stack that follows. -/
def filler (A : Array Instr) (entries : Std.HashSet Nat) (i : Nat) : Bool :=
  match A[i]? with
  | some { mn := .s .nop, ops, .. } => !(ops.isEmpty && entries.contains i)
  | some { mn := .s .lfence, .. } => true
  | some { mn := .s .mov, ops := [.r n 32, .imm v], .. } => v == 0 && match A[i + 1]? with
    | some { mn := .s m, ops := [.r k _, .mem a], .. } => (m == .mov || m == .movzx) && k == n && a.base == some 4 && a.index == some (n, 1)
    | _ => false
  | some { mn := .v m, ops := [.mem a], .. } =>
    (m == .prefetcht0 || m == .prefetcht1 || m == .prefetcht2 || m == .prefetchnta) && a.base.isNone && a.index.isNone
  | _ => false

/-- The place `d` instructions from place `i`; fillers don't count, and the N instructions after a note `for N A | B` count as A and B. -/
def stepOver (p : Program) (i : Nat) (d : Int) (notes : List (Nat × String) := []) : Nat := Id.run do
  if d == 0 then return i
  let A := p.code.toArray
  let f := filler A (.ofList (p.labels.filterMap fun l => if l.1.startsWith "L" || l.1.contains ':' then none else some l.2))
  let mut w : Std.HashMap Nat Nat := {}
  for (k, t) in notes do
    let "for" :: n :: old := (t.splitOn " ").filter (!·.isEmpty) | continue
    let (n, m) := (n.toNat!, if old.isEmpty then 0 else old.count "|" + 1)
    let mine := ((List.range' k (n + 8)).filter fun j => !f j || A[j]!.mn == .s .mov).take n
    for (j, r) in mine.zipIdx do w := w.insert j (if r == 0 then m + 1 - max 1 (min n m) else if r < m then 1 else 0)
    if m == 0 then w := w.insert mine.head! 0
  let l := if d < 0 then (List.range i).reverse else List.range' i (A.size - i)
  let k := ((l.flatMap fun j => List.replicate (w.getD j (if f j then 0 else 1)) j)[if d < 0 then d.natAbs - 1 else d.natAbs]?).getD A.size
  return if k > 0 && k != i && f (k - 1) && A[k - 1]!.mn == .s .mov && !w.contains k then k - 1 else k

def findLabel (P : Parsed) (s : String) : Except String Nat := do
  let (n, d) ← match s.splitOn "+", s.splitOn "-" with
    | [n, d], _ => do pure (n, ← num d)
    | _, [n, d] => do pure (n, - (← num d))
    | _, _ => pure (s, (0 : Int))
  let note : Option Nat :=
    if n.startsWith "@" then
      let (nm, k) := match (n.drop 1).toString.splitOn "#" with
        | [a, k] => (a, k.toNat!)
        | _ => ((n.drop 1).toString, 1)
      ((P.notes.filter fun e => ((e.2.splitOn " ").filter (!·.isEmpty)).take 2 == ["cut", nm])[k - 1]?).map (·.1)
    else none
  match note <|> P.prog.labels.lookup n <|> P.prog.labels.lookup ("fast" ++ n) <|> P.prog.labels.lookup ("fastp_" ++ n) <|>
      P.prog.labels.lookup ("." ++ n) with
  | some i => pure (stepOver P.prog i d P.notes)
  | none => match n.toNat? with
    | some i => pure (i + d).toNat
    | none => throw s!"label {s}"

def parseBase (P : Parsed) (s : String) : Except String (Nat × Nat) :=
  match P.dataLabels.lookup s <|> P.dataLabels.lookup ("fast" ++ s) <|> P.dataLabels.lookup ("fastp_" ++ s) <|>
      P.dataLabels.lookup ("." ++ s) with
  | some x => pure x
  | none => if s.startsWith "B" then do pure (P.prog.data.length + (← nat (s.drop 1).toString), 0) else throw s!"base {s}"

def parsePlace (P : Parsed) (s : String) : Except String Place :=
  match s.splitOn ":" with
  | [b, k] => do pure (.cell (← parseBase P b).1 (← nat k))
  | _ => .reg <$> parseLoc s

def Found.use (x : Found) (f : Nat) : Use := ⟨f, x.c, x.fn.nIn, x.fn.outs.length⟩

def Req.fix (P : Parsed) (rq : Req) (pl : String) (v : Val) : Except String Req := do
  if pl.startsWith "[" then pure { rq with preAt := rq.preAt ++ (← parseWords P.prog.data.length pl).map (·, v) }
  else pure { rq with pre := rq.pre ++ [(← parsePlace P pl, v)] }

def Req.line (P : Parsed) (done : Array (String × Use)) (rq : Req) : List String → Except String Req
  | ["stop", "ret"] => pure { rq with stop := .ret }
  | ["stop", l] => do pure { rq with stop := .at (← findLabel P l) }
  | ["stop", l, t] => do pure { rq with stop := .at (← findLabel P l) (← nat t) }
  | ["region", b, lo, hi, w] => do
    pure { rq with regions := rq.regions ++ [⟨(← parseBase P b).1, ← nat lo, ← nat hi, w == "w"⟩] }
  | ["align", b, m, r] => do
    if let some l := regNames.lookup b then return { rq with alignAt := rq.alignAt ++ [(l, ← nat m, ← nat r)] }
    pure { rq with aligns := rq.aligns ++ [((← parseBase P b).1, ← nat m, ← nat r)] }
  | ["ptr", pl, b, o] => do
    let (b, d) ← parseBase P b
    rq.fix P pl (.ptr b (BitVec.ofInt 64 (d + (← num o))))
  | ["const", pl, v] => do rq.fix P pl (.c (BitVec.ofInt 64 (← num v)))
  | ["code", pl, l] => do rq.fix P pl (.code (← findLabel P l))
  | "in" :: ws => do pure { rq with ins := rq.ins ++ (← ws.mapM (parseWords P.prog.data.length)).flatten }
  | "out" :: ws => do pure { rq with outs := some (rq.outs.getD [] ++ (← ws.mapM (parseWords P.prog.data.length)).flatten) }
  | ["pub", "all"] => pure { rq with pubAll := true }
  | "dead" :: ws => do pure { rq with dead := rq.dead ++ (← ws.mapM (parseWords P.prog.data.length)).flatten }
  | "pub" :: ws => do pure { rq with pub := rq.pub ++ (← ws.mapM (parseWords P.prog.data.length)).flatten }
  | "use" :: ns => do
    let us ← ns.mapM fun n => match done.find? (·.1 == n) with
      | some u => pure u.2
      | none => throw s!"segment {n}"
    pure { rq with uses := rq.uses ++ us }
  | [w, n] =>
    if w == "like" || w == "after" then
      match done.find? (·.1 == n) with
      | some u => pure { rq with like := some u.2.c, keepOnly := w == "like" }
      | none => throw s!"segment {n}"
    else if w == "entries" then do pure { rq with entries := ← nat n }
    else if w == "stride" then do pure { rq with stride := ← nat n }
    else if w == "gap" then do pure { rq with gap := ← nat n }
    else if w == "path" then pure { rq with path := rq.path ++ [n != "0"] }
    else throw s!"line not understood: {w} {n}"
  | "path" :: l => pure { rq with path := rq.path ++ l.map (· != "0") }
  | ["strict"] => pure { rq with strict := true }
  | ["kernel"] => pure { rq with kernel := true }
  | ["hull"] => pure { rq with hull := true }
  | "probe" :: l :: ws => do pure { rq with probes := rq.probes ++ [(← findLabel P l, (← ws.mapM (parseWords P.prog.data.length)).flatten)] }
  | l => throw s!"line not understood: {l}"

/-- The annotation "stack N" at the start of a function. -/
def noteStack (P : Parsed) (entry : Nat) : Nat :=
  (P.notes.findSome? fun (i, t) => match (t.splitOn " ").filter (!·.isEmpty) with
    | ["stack", n] => if entry ≤ i && i ≤ entry + 1 then n.trimAscii.toString.toNat? else none
    | _ => none).getD 0

structure Seg where
  name : String
  f : Nat
  auto : Bool
  x : Found
  abi : String := ""     -- for the second part of an entry: the line that describes it
  ext : Bool := false    -- imported: only the contract and the numbers of inputs and results count
  deriving Inhabited

def runOnce (P : Parsed) (text : String) (only : String → Option (List Place))
    (old : Array Seg) (imports : List (String × Found) := []) (keep := false) :
    ExceptT String (StateM (Array String)) (Array Seg) := do
  set (#[] : Array String)
  let mut done : Array Seg := #[]
  let mut cur : Option (String × Req × Bool) := none
  let mut next := 0
  let mut join := false
  let mut ent : Option (List Arg × List String) := none
  for line in text.splitOn "\n" do
    let ws := (((line.splitOn "--").head!.splitOn " ").map (·.trimAscii.toString)).filter (!·.isEmpty)
    match ws, cur with
    | [], _ => pure ()
    | ["first", n], none => next ← nat n
    | "import" :: n :: _, none =>
      let some x := imports.lookup n | throw s!"import {n} was not read"
      done := done.push ⟨n, next, false, x, "", true⟩; next := next + 1
    | ["quiet", n, old], none =>
      let some d := done.find? (·.name == old) | throw s!"quiet {old}"
      done := done.push { d with name := n, ext := true, abi := "", x := { d.x with c := { d.x.c with pub := [] } } }
    | ["havoc", n, old], none =>
      let some d := done.find? (·.name == old) | throw s!"havoc {old}"
      let cells := d.x.c.regions.flatMap fun r => (List.range ((r.hi - r.lo) / 8)).map fun k => Place.cell r.base (r.lo / 8 + k)
      done := done.push ⟨n, next, false, ⟨{ (default : Job) with nArg := 0 }, d.x.c.havoc cells, ⟨0, [], cells.map fun _ => .c 0⟩, #[], none⟩, "", true⟩
      next := next + 1
    | "routine" :: n :: l :: r :: mx :: as, none =>
      let e ← findLabel P l
      let ps ← as.mapM fun a => match a.splitOn ":" with
        | ["w"] => pure Param.word
        | [k, m] => do pure (.buffer (← nat m) (k != "out") (k != "in"))
        | _ => throw s!"argument {a}"
      let c := routine P.prog.data.length e (noteStack P e) (← if mx == "-" then pure (expectedMx P.prog e) else (fun v => some (BitVec.ofNat 64 v)) <$> nat mx) ps (r == "status")
      let k := (ps.map Param.inputs).sum
      done := done.push ⟨n, next, false, ⟨{ (default : Job) with nArg := k }, c,
        ⟨k, [], (c.post.filter (·.2 matches .out _)).map fun _ => .c 0⟩, #[], none⟩, "", true⟩
      next := next + 1
    | "layer" :: n :: l :: st :: r :: mx :: as, none =>
      let e ← findLabel P l
      let bare := as.contains "bare"
      let as := as.filter (· != "bare")
      let g : Sig := ⟨e, ← (as.mapM parseArg : Except String _), ← (if st == "-" then pure (noteStack P e) else nat st : Except String Nat), false, false,
        ← if mx == "-" then pure (expectedMx P.prog e) else (fun v => some (BitVec.ofNat 64 v)) <$> nat mx, if bare then [] else untouched P.prog e, none, []⟩
      let nD := P.prog.data.length
      let k := (g.places nD false).length
      let outs := List.replicate ((g.places nD true).length + if r == "status" then 1 else 0) (Atom.c 0)
      done := done.push ⟨n, next, false, ⟨{ (default : Job) with nArg := k }, g.contract nD (r == "status"),
        ⟨k, [], outs⟩, #[], none⟩, "", true⟩
      next := next + 1
    | ["seg", n, l], none => cur := some (n, { entry := ← findLabel P l, only := only n }, false)
    | ["merge", n, l], none => cur := some (n, { entry := ← findLabel P l }, false); join := true
    | "entry" :: n :: l :: as, none =>
      cur := some (n, { entry := ← findLabel P l }, false); ent := some (← (as.mapM parseArg : Except String _), [])
    | ["apart"], some _ | ["keeps"], some _ | ["void"], some _ | ["public"], some _ | "lose" :: _, some _ => ent := ent.map fun e => (e.1, ws ++ e.2)
    | ["end"], some (n, rq, auto) =>
      if join then
        let r ← ExceptT.mk (pure ((inferJoin P.prog rq (next + 2) (next + 3)).mapError (s!"merge {n}: " ++ ·)))
        let aux (fn : Fn) : Found := { r.a with job := { r.a.job with uses := [] }, c := default, fn, probes := #[] }
        done := done ++ #[⟨n ++ "_1", next, false, r.a, "", false⟩, ⟨n ++ "_0", next + 1, false, r.b, "", false⟩,
          ⟨n ++ "_t", next + 2, false, aux r.t, "aux\n", false⟩, ⟨n ++ "_f", next + 3, false, aux r.e, "aux\n", false⟩,
          ⟨n, next + 4, false, { aux r.m with c := r.c }, "join\n", false⟩]
        cur := none; join := false; next := next + 5
        continue
      if let some (as, o) := ent then
        match inferEntry P.prog rq.entry as (!o.contains "apart") (!o.contains "keeps") (!o.contains "void") rq.uses
          (match rq.stop with | .at i t => some (i, t) | .ret => none)
          (match rq.pre.lookup (.reg Loc.mxcsr) with | some (.c v) => some v | _ => none)
          (if o.contains "keeps" then max rq.gap (noteStack P rq.entry) else rq.gap) (!o.contains "public")
          (match rq.pre.lookup (.reg (Loc.k 0)) with | some (.c v) => some v | _ => none) (o.filterMap (·.toNat?)) with
        | .ok (e, x1, x2) =>
          done := (done.push ⟨n ++ "_1", next, false, x1, "", false⟩).push ⟨n ++ "_2", next + 1, false, x2, e.text n, false⟩
          cur := none; ent := none; next := next + 2
          continue
        | .error e =>
          if !keep then throw s!"entry {n}: {e}"
          modify (·.push s!"entry {n}: {e}")
          cur := none; ent := none; next := next + 2
          continue
      let same := old.find? fun o => o.name == n && o.x.job.uses == rq.uses && o.x.like == rq.like &&
        (match rq.only with | some l => o.x.job.outs.all l.contains | none => true)
      match (match same with | some o => pure o.x | none => infer P.prog rq) with
      | .ok x => done := done.push ⟨n, next, auto, x, "", false⟩; cur := none; next := next + 1
      | .error e =>
        if !keep then throw s!"segment {n}: {e}"
        modify (·.push s!"segment {n}: {e}")
        cur := none; next := next + 1
    | ["out", "auto"], some (n, rq, _) => cur := some (n, rq, true)
    | l, some (n, rq, auto) =>
      match rq.line P (done.map fun d => (d.name, d.x.use d.f)) l with
      | .ok rq => cur := some (n, rq, auto)
      | .error e =>
        if !keep then throw s!"{n}: {e}"
        cur := some (n, { rq with entry := P.prog.code.length }, auto)   -- fails at its end
        modify (·.push s!"{n}: {e}")
    | l, none => throw s!"line outside a segment: {l}"
  return done

/-- Runs the segments of a job file in order; results that no caller uses are dropped from `out auto` segments. -/
def runJobsM (P : Parsed) (text : String) (imports : List (String × Found)) (keep : Bool) :
    ExceptT String (StateM (Array String)) (Array Seg) := do
  let mut done ← runOnce P text (fun _ => none) #[] imports keep
  for _ in [0:20] do
    let cur := done
    let only (n : String) : Option (List Place) := do
      let d ← cur.find? (·.name == n)
      if !d.auto then none
      let js := cur.toList.flatMap fun e => if e.x.job.uses.any (·.f == d.f) then usedOuts e.x.fn d.f else []
      pure (js.eraseDups.filterMap (d.x.job.outs[·]?))
    if cur.all fun d => match only d.name with | some l => l.length == d.x.job.outs.length | none => true then break
    done ← runOnce P text only cur imports keep
  return done

def runJobs (P : Parsed) (text : String) (imports : List (String × Found) := []) : Except String (Array Seg) :=
  ((runJobsM P text imports false).run #[]).1

def placeText (nD : Nat) : Place → String
  | .reg l => locName l
  | .cell b k => if b < nD then s!"D{b}:{k}" else s!"B{b - nD}:{k}"

def valText (nD : Nat) : Val → String
  | .c v => s!"0x{String.ofList (Nat.toDigits 16 v.toNat)}"
  | .ptr b o => (if b < nD then s!"D{b}" else s!"B{b - nD}") ++ s!"+{o.toNat}"
  | .code i => s!"code{i}"
  | .inp i => s!"in{i}"
  | .out j => s!"out{j}"
  | .any => "any"
  | .low i hi => s!"low{i}_{hi.toNat}"

def svText : SV → String
  | .c v => s!"0x{String.ofList (Nat.toDigits 16 v.toNat)}"
  | .n i => s!"n{i}"
  | .cat l => "cat(" ++ ",".intercalate (l.map fun s =>
      (match s.src with | .n i => s!"n{i}" | .c v => s!"0x{String.ofList (Nat.toDigits 16 v.toNat)}") ++ s!":{s.lo}:{s.len}") ++ ")"
  | .p b o => s!"ptr{b}+{o.toNat}"
  | .code i => s!"code{i}"
  | .cp i o => s!"code{i}+{o.toNat}"
  | .pass i => s!"pass{i}"
  | .lazy .. => "lazy"
  | .poison => "poison"

def Seg.text (d : Seg) (nD : Nat) (all : Array Seg) : String :=
  let x := d.x
  let es (l : List (Place × Val)) := " ".intercalate (l.map fun e => placeText nD e.1 ++ "=" ++ valText nD e.2)
  let uses := x.job.uses.map fun u => (((all.find? fun d => d.f == u.f && d.x.c == u.c) <|> all.find? (·.f == u.f)).map (·.name)).getD "?"
  s!"contract {d.name} {d.f} entry {x.c.entry} steps {x.job.steps} args {x.fn.nIn} nodes {x.fn.body.length} data {nD}\n" ++
  " regions " ++ " ".intercalate (x.c.regions.map fun r => s!"B{r.base - nD}:{r.lo}:{r.hi}:" ++ if r.w then "w" else "r") ++
  "\n aligns " ++ " ".intercalate (x.c.aligns.map fun a => s!"B{a.1 - nD}:{a.2.1}:{a.2.2}") ++
  s!"\n pre {es x.c.pre}\n post {es x.c.post}\n exit {valText nD x.c.exit}\n pub " ++
  " ".intercalate (x.c.pub.map toString) ++ "\n uses " ++ " ".intercalate uses ++ "\n path " ++
  " ".intercalate (x.job.path.map fun b => if b then "1" else "0") ++
  (if x.job.entries == 0 then "" else s!"\n entries {x.job.entries}") ++
  (if x.job.stride == 0 then "" else s!"\n stride {x.job.stride}") ++
  (if x.job.once then "\n once" else "") ++
  (match x.job.want with
   | some l => s!"\n dead {x.job.dead}\n want " ++ " ".intercalate (l.map toString)
   | none => "") ++ (if d.ext then "\n extern" else "") ++
  "\nend\n" ++ d.abi

def Seg.probeText (d : Seg) : String :=
  String.join (d.x.probes.toList.map fun (k, i, vs) => s!"probe {d.name} {k} {i} " ++ " ".intercalate (vs.map svText) ++ "\n")

/-! ## Reading contracts back -/

structure Read where
  name : String
  f : Nat
  nD : Nat
  job : Job
  c : Contract
  uses : List String := []
  ext : Bool := false
  kind : String := ""      -- "aux", "join": parts of a merge
  deriving Inhabited

def readBase (nD : Nat) (s : String) : Except String Nat := do
  let n ← nat (s.drop 1).toString
  pure (if s.startsWith "D" then n else nD + n)

def readVal (nD : Nat) (s : String) : Except String Val :=
  if s == "any" then pure .any
  else if s.startsWith "low" then
    match (s.drop 3).toString.splitOn "_" with
    | [i, h] => do pure (.low (← nat i) (BitVec.ofNat 64 (← nat h)))
    | _ => throw s!"value {s}"
  else if s.startsWith "0x" then (fun v => .c (BitVec.ofInt 64 v)) <$> num s
  else if s.startsWith "code" then .code <$> nat (s.drop 4).toString
  else if s.startsWith "in" then .inp <$> nat (s.drop 2).toString
  else if s.startsWith "out" then .out <$> nat (s.drop 3).toString
  else match s.splitOn "+" with
    | [b, o] => do pure (.ptr (← readBase nD b) (BitVec.ofNat 64 (← nat o)))
    | _ => throw s!"value {s}"

def readEntry (nD : Nat) (s : String) : Except String (Place × Val) :=
  match s.splitOn "=" with
  | [pl, v] => do
    let pl ← match pl.splitOn ":" with
      | [b, k] => do pure (Place.cell (← readBase nD b) (← nat k))
      | _ => .reg <$> parseLoc pl
    pure (pl, ← readVal nD v)
  | _ => throw s!"entry {s}"

def readContracts (text : String) : Except String (Array Read) := do
  let mut res := #[]
  let mut r : Read := default
  for line in text.splitOn "\n" do
    match (line.splitOn " ").filter (!·.isEmpty) with
    | [] => pure ()
    | ["contract", n, f, _, e, _, st, _, a, _, _, _, nD] =>
      r := { name := n, f := ← nat f, nD := ← nat nD, c := { (default : Contract) with entry := ← nat e },
             job := { (default : Job) with steps := ← nat st, nArg := ← nat a } }
    | "abi" :: _ => pure ()
    | ["aux"] => res := res.modify (res.size - 1) ({ · with kind := "aux" })
    | ["join"] => res := res.modify (res.size - 1) fun r =>
        { r with kind := "join", uses := ["_1", "_0", "_t", "_f"].map (r.name ++ ·) }
    | ["extern"] => r := { r with ext := true }
    | "regions" :: l =>
      let rs ← l.mapM fun s => match s.splitOn ":" with
        | [b, lo, hi, w] => do pure (⟨← readBase r.nD b, ← nat lo, ← nat hi, w == "w"⟩ : Region)
        | _ => throw s!"region {s}"
      r := { r with c := { r.c with regions := rs } }
    | "aligns" :: l =>
      let as ← l.mapM fun s => match s.splitOn ":" with
        | [b, m, k] => do pure (← readBase r.nD b, ← nat m, ← nat k)
        | _ => throw s!"alignment {s}"
      r := { r with c := { r.c with aligns := as } }
    | "pre" :: l => r := { r with c := { r.c with pre := ← l.mapM (readEntry r.nD) } }
    | "post" :: l => r := { r with c := { r.c with post := ← l.mapM (readEntry r.nD) } }
    | ["exit", v] => r := { r with c := { r.c with exit := ← readVal r.nD v } }
    | "pub" :: l => r := { r with c := { r.c with pub := ← l.mapM nat } }
    | "uses" :: l => r := { r with uses := l }
    | "path" :: l => r := { r with job := { r.job with path := l.map (· != "0") } }
    | ["entries", d] => r := { r with job := { r.job with entries := d.toNat! } }
    | ["stride", d] => r := { r with job := { r.job with stride := d.toNat! } }
    | ["once"] => r := { r with job := { r.job with once := true } }
    | ["dead", d] => r := { r with job := { r.job with dead := d.toNat! } }
    | "want" :: l => r := { r with job := { r.job with want := some (l.map String.toNat!) } }
    | ["end"] =>
      let c := r.c
      let outs := c.post.filterMap fun | (pl, .out _) => some pl | _ => none
      res := res.push { r with job := { r.job with entry := c.entry, regions := c.regions, aligns := c.aligns,
                                                   pre := c.pre, pub := c.pub, outs } }
    | l => throw s!"line not understood: {l.take 3}"
  return res

/-- Reads the contracts that a job file imports (paths relative to `dir`) and moves them to the numbers of `P`. -/
def readImports (P : Parsed) (text : String) (dir : System.FilePath) : IO (List (String × Found)) := do
  let mut res := []
  for line in text.splitOn "\n" do
    let "import" :: n :: con :: seg :: files :=
      (((line.splitOn "--").head!.splitOn " ").map (·.trimAscii.toString)).filter (!·.isEmpty) | continue
    let p ← Core.readFiles (files.map fun (f : String) => (dir / f).toString) false
    let rs ← IO.ofExcept (readContracts (← IO.FS.readFile (dir / con)))
    let some r := rs.find? (·.name == seg) | throw (IO.userError s!"no contract {seg} in {con}")
    let L ← IO.ofExcept (findReloc p.prog P.prog)
    if !L.ok p.prog P.prog then
      throw (IO.userError s!"import {n}: the files are not part of the program (the last file must not be imported): {repr L}")
    res := res ++ [(n, ⟨{ (default : Job) with nArg := r.job.nArg }, L.contract r.c,
      ⟨r.job.nArg, [], r.job.outs.map fun _ => .c 0⟩, #[], none⟩)]
  return res

end Isa.Sym
