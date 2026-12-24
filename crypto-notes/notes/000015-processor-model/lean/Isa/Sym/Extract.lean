import Lean
import Isa.Sym.Sound
import Isa.Sym.KernelCheck
import Isa.Sym.MergeSound
import Isa.Sym.Jobs
import Isa.Include
import Isa.Word.Text
/-!
# Certificates of the symbolic executor

`sym_extract N prog "file" (kernel)? ([A, B])?` reads `file.con` and `file.fn` (written by the
executor and checked against the code; a contract that a theorem names is part of its statement; without `file.fn` the
functions are computed) and defines for each segment `A`

* `N.A.c : Contract`, `N.A.fn : Fn`, `N.A.job : Job`, `N.A.use : Use`, `N.A.id : Nat`;
* `N.A.ok : check prog N.A.job = some (N.A.c, N.A.fn)`, by evaluation in the kernel;
* `N.A.valid` and `N.A.valid_use`: the contract is valid, given `Loaded env prog` and
  `Impl F g.id g.fn` for the segments `g` that are called (callees first; for `valid_use` also `A` itself).

For an imported segment there are `c`, `use` and `id` only, and callers assume `Use.Valid env prog F N.A.use`
(see `sym_link`).
The evaluation is done by the kernel if `x86_trie prog` has been run (once, where `prog` is defined) and either
`kernel` is given or the function has at most 60,000 statements.
Segments that are called but not selected must have been extracted under the same name `N` before.
-/
namespace Isa.Sym
open Core X86

/-- Function number `f` of `F` is `fn`. -/
def Impl (F : Calls) (f : Nat) (fn : Fn) : Prop :=
  (∀ x, F.fn f x = fn.eval F x) ∧ ∀ x, F.pre f x → fn.Pre F x

def checkEq (p : Program) (j : Job) (c : Contract) (fn : Fn) : Bool :=
  match check p j with
  | some r => decide (r.1 = c) && decide (r.2 = fn)
  | none => false

theorem checkEq_sound {p j c fn} (h : checkEq p j c fn = true) : check p j = some (c, fn) := by
  unfold checkEq at h
  split at h
  · rename_i r e
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [e, ← h.1, ← h.2]
  · cases h

/-- The statements that the executor finds (long bodies are computed instead of stored). -/
def bodyOf (p : Program) (j : Job) : List Stmt := ((check p j).map (·.2.body)).getD []

theorem uses_nil {env p F} : ∀ u ∈ ([] : List Use), u.Valid env p F := fun _ h => nomatch h

theorem uses_cons {env p F} {u : Use} {l : List Use} (h : u.Valid env p F) (t : ∀ v ∈ l, v.Valid env p F) :
    ∀ v ∈ u :: l, v.Valid env p F := fun v hv => by
  rcases List.mem_cons.1 hv with rfl | hv
  · exact h
  · exact t v hv

theorem Impl.use {env : Env} {p : Program} {j : Job} {c : Contract} {fn : Fn} {F : Calls} {f k : Nat}
    (hl : Loaded env p) (h : check p j = some (c, fn)) (hu : ∀ u ∈ j.uses, u.Valid env p F) (hf : Impl F f fn) :
    Use.Valid env p F ⟨f, c, fn.nIn, k⟩ := check_use hl h hu hf.1 hf.2

/-- Closes a goal `b = true` by evaluation. -/
macro "cert_decide" : tactic => `(tactic| decide +kernel)

open Lean Elab Command Meta

def natE (n : Nat) : Expr := mkRawNatLit n
def listE (ty : Expr) (l : List Expr) : Expr := Isa.Word.listExpr ty l
def pairE (a b x y : Expr) : Expr := mkApp4 (mkConst ``Prod.mk [0, 0]) a b x y
def prodT (a b : Expr) : Expr := mkApp2 (mkConst ``Prod [0, 0]) a b

def placeE : Place → Expr
  | .reg l => mkApp (mkConst ``Place.reg) (natE l)
  | .cell b k => mkApp2 (mkConst ``Place.cell) (natE b) (natE k)

def valE : Val → Expr
  | .c v => mkApp (mkConst ``Val.c) (Isa.Word.wordExpr v)
  | .ptr b o => mkApp2 (mkConst ``Val.ptr) (natE b) (Isa.Word.wordExpr o)
  | .code i => mkApp (mkConst ``Val.code) (natE i)
  | .inp i => mkApp (mkConst ``Val.inp) (natE i)
  | .out i => mkApp (mkConst ``Val.out) (natE i)
  | .any => mkConst ``Val.any
  | .low i hi => mkApp2 (mkConst ``Val.low) (natE i) (Isa.Word.wordExpr hi)

/-- Defines a list in pieces, each of which continues with the next. -/
def addChained (name : Name) (ty : Expr) (l : List Expr) : CoreM Expr := do
  let lty := mkApp (mkConst ``List [0]) ty
  let mut tail := mkApp (mkConst ``List.nil [0]) ty
  let cs := (chunks 128 l).zipIdx.reverse
  for (c, i) in cs do
    let nm := if i == 0 then name else name ++ Name.mkSimple s!"part{i}"
    addDef nm lty (Isa.Word.listExpr ty c tail)
    tail := mkConst nm
  if cs.isEmpty then addDef name lty tail
  pure (mkConst name)

/-- Defines `name : Fn`; long bodies are given as packed numbers only. -/
def addFnAuto (name : Name) (f : Fn) : CoreM Unit := do
  if f.body.length ≤ 2000 && (f.body.map (·.atoms.length)).sum ≤ 10000 then Isa.Word.addFn name f else
  let ty := mkConst ``Stmt
  let mut tail := mkApp (mkConst ``List.nil [0]) ty
  for (c, i) in (Isa.Word.pieces f.body).zipIdx.reverse do
    let nm := name ++ Name.mkSimple s!"part{i}"
    addDef nm (mkApp (mkConst ``List [0]) ty) (Isa.Word.packedStmts c tail)
    tail := mkConst nm
  addDef name (mkConst ``Fn) (mkApp3 (mkConst ``Fn.mk) (natE f.nIn) tail (Isa.Word.atomsExpr f.outs))

def addContract (name : Name) (c : Contract) : CoreM Unit := do
  let nat := mkConst ``Nat
  let pv := prodT (mkConst ``Place) (mkConst ``Val)
  let ent (e : Place × Val) := pairE (mkConst ``Place) (mkConst ``Val) (placeE e.1) (valE e.2)
  let rs ← addChained (name ++ `regions) (mkConst ``Region) (c.regions.map fun r =>
    mkApp4 (mkConst ``Region.mk) (natE r.base) (natE r.lo) (natE r.hi) (toExpr r.w))
  let al := listE (prodT nat (prodT nat nat)) (c.aligns.map fun a =>
    pairE nat (prodT nat nat) (natE a.1) (pairE nat nat (natE a.2.1) (natE a.2.2)))
  let pre ← addChained (name ++ `pre) pv (c.pre.map ent)
  let post ← addChained (name ++ `post) pv (c.post.map ent)
  addDef name (mkConst ``Contract) (mkAppN (mkConst ``Contract.mk)
    #[natE c.entry, rs, al, pre, post, valE c.exit, listE nat (c.pub.map natE)])

/-- Defines `name : Job`, with the regions and precondition of the contract `cName` and the given constants as uses. -/
def addJob (name cName : Name) (j : Job) (uses : List Name) : CoreM Unit := do
  let c := mkConst cName
  let pr (f : Name) := mkApp (mkConst f) c
  let outs ← addChained (name ++ `outs) (mkConst ``Place) (j.outs.map placeE)
  let lty := mkApp (mkConst ``List [0]) (mkConst ``Nat)
  let want ← match j.want with
    | none => pure (mkApp (mkConst ``Option.none [0]) lty)
    | some l => do pure (mkApp2 (mkConst ``Option.some [0]) lty (← addChained (name ++ `want) (mkConst ``Nat) (l.map natE)))
  addDef name (mkConst ``Job) (mkAppN (mkConst ``Job.mk)
    #[pr ``Contract.entry, pr ``Contract.regions, pr ``Contract.aligns, pr ``Contract.pre, natE j.nArg,
      pr ``Contract.pub, outs, natE j.steps, listE (mkConst ``Use) (uses.map mkConst), toExpr j.path,
      natE j.dead, natE j.entries, natE j.stride, toExpr j.once, want])

def addUse (name : Name) (f : Nat) (cName fnName : Name) (nOut : Nat) : CoreM Unit :=
  addDef name (mkConst ``Use) (mkApp4 (mkConst ``Use.mk) (natE f) (mkConst cName)
    (mkApp (mkConst ``Fn.nIn) (mkConst fnName)) (natE nOut))

def addDeep (d : Declaration) : CoreM Unit :=
  withOptions (fun o => maxHeartbeats.set (maxRecDepth.set o 10000000) 0) <|
    withTheReader Core.Context ({ · with maxRecDepth := 10000000, maxHeartbeats := 0 }) <| addDecl d

/-- Defines the subtrees of depth 8 separately. -/
partial def trieExpr (name : Name) (depth : Nat) : Trie Instr → StateT Nat CoreM Expr
  | .nil => pure (mkApp (mkConst ``Trie.nil) (mkConst ``Instr))
  | .node v l r => do
    let e := mkApp4 (mkConst ``Trie.node) (mkConst ``Instr) (toExpr v) (← trieExpr name (depth + 1) l) (← trieExpr name (depth + 1) r)
    if depth != 0 && depth != 8 then return e
    let k ← modifyGet fun k => (k, k + 1)
    let n := if depth == 0 then name else name ++ Name.mkSimple s!"part{k}"
    addDecl <| .defnDecl { name := n, levelParams := [], type := mkApp (mkConst ``Trie) (mkConst ``Instr), value := e,
                           hints := .abbrev, safety := .safe }
    modifyEnv (addNoncomputable · n)
    pure (mkConst n)

def addPlain (n : Name) (type value : Expr) : CoreM Expr := do
  addDeep <| .defnDecl { name := n, levelParams := [], type, value, hints := .abbrev, safety := .safe }
  modifyEnv (addNoncomputable · n)
  pure (mkConst n)

def addRefl (name : Name) (ty a b : Expr) : CoreM Unit :=
  addDeep <| .thmDecl { name, levelParams := [], type := mkApp3 (mkConst ``Eq [1]) ty a b,
                        value := mkApp2 (mkConst ``Eq.refl [1]) ty a }

def slicesE (l : List Slice) : Expr :=
  listE (mkConst ``Slice) (l.map fun s => mkApp3 (mkConst ``Slice.mk) (Isa.Word.atomExpr s.src) (natE s.lo) (natE s.len))

def svE : SV → Expr
  | .c v => mkApp (mkConst ``SV.c) (Isa.Word.wordExpr v)
  | .p b o => mkApp2 (mkConst ``SV.p) (natE b) (Isa.Word.wordExpr o)
  | .code i => mkApp (mkConst ``SV.code) (natE i)
  | .cp i o => mkApp2 (mkConst ``SV.cp) (natE i) (Isa.Word.wordExpr o)
  | .pass i => mkApp (mkConst ``SV.pass) (natE i)
  | .n i => mkApp (mkConst ``SV.n) (natE i)
  | .cat l => mkApp (mkConst ``SV.cat) (slicesE l)
  | .lazy o a b c => mkApp4 (mkConst ``SV.lazy) (toExpr o) (slicesE a) (slicesE b) (slicesE c)
  | .poison => mkConst ``SV.poison

def optE (ty : Expr) : Option Expr → Expr
  | none => mkApp (mkConst ``Option.none [0]) ty
  | some e => mkApp2 (mkConst ``Option.some [0]) ty e

/-- A trie as a term; `f` gets the key and the value. -/
partial def trieE {α} (ty : Expr) (f : Nat → α → Expr) (t : Trie α) (depth acc : Nat := 0) : Expr :=
  match t with
  | .nil => mkApp (mkConst ``Trie.nil) ty
  | .node v l r => mkApp4 (mkConst ``Trie.node) ty (optE ty (v.map (f (acc + 2 ^ depth - 1))))
      (trieE ty f l (depth + 1) acc) (trieE ty f r (depth + 1) (acc + 2 ^ depth))

def natT : Expr := mkConst ``Nat
def listT (a : Expr) : Expr := mkApp (mkConst ``List [0]) a
def cellT : Expr := prodT (mkConst ``Cell) (mkConst ``Bool)
def entryT : Expr := prodT natT (mkConst ``Stmt)

def cellsE (t : Trie (Cell × Bool)) : Expr :=
  trieE cellT (fun _ x => pairE (mkConst ``Cell) (mkConst ``Bool)
    (pairE (mkConst ``SV) (listT natT) (svE x.1.1) (listE natT (x.1.2.map natE))) (toExpr x.2)) t

def memE (p : Name) (nData : Nat) (m : SMem) : Expr :=
  mkApp2 (mkConst ``SMem.mk)
    (trieE (mkApp (mkConst ``Trie) cellT)
      (fun b t => if b < nData then mkConst (p ++ `mem ++ Name.mkSimple s!"block{b}") else cellsE t) m.cells)
    (listE (prodT natT natT) (m.written.map fun x => pairE natT natT (natE x.1) (natE x.2)))

/-- `x86_trie prog` defines `prog.trie` and `prog.mem`, the tables of the instructions and of the data as
literals, with `prog.trie_eq` and `prog.mem_eq`; certificates in the kernel use them. -/
elab "x86_trie " prog:ident : command => liftTermElabM do
  let p ← realizeGlobalConstNoOverloadWithInfo prog
  let v ← unsafe evalExpr Program (mkConst ``Program) (mkConst p)
  let t ← (trieExpr (p ++ `trie) 0 (Trie.ofList v.code)).run' 0
  addRefl (p ++ `trie_eq) (mkApp (mkConst ``Trie) (mkConst ``Instr)) t
    (mkApp2 (mkConst ``Trie.ofList) (mkConst ``Instr) (mkApp (mkConst ``Program.code) (mkConst p)))
  let m := SMem.init v.data
  for b in [0:v.data.length] do
    discard <| addPlain (p ++ `mem ++ Name.mkSimple s!"block{b}") (mkApp (mkConst ``Trie) cellT) (cellsE ((m.cells.get b).getD .nil))
  let e ← addPlain (p ++ `mem) (mkConst ``SMem) (memE p v.data.length m)
  addRefl (p ++ `mem_eq) (mkConst ``SMem) e (mkApp (mkConst ``SMem.init) (mkApp (mkConst ``Program.data) (mkConst p)))

/-- Runs about `budget` units of work; an applied contract counts by its size. -/
partial def runChunk (g : Cfg) (budget left : Nat) (S : St) (G : Guard) (n : Nat := 0) : Option (St × Guard × Nat) :=
  if left == 0 || budget == 0 then some (S, G, n) else
  let w := match S.rip with
    | .code i => match findUse g S i with
      | some u => 1 + (u.c.pre.length + u.c.post.length) / 6 * (1 + u.c.regions.length / 16)
      | none => 1
    | _ => 1
  let before := S.B.next
  match runG g 1 S G with
  | none => none
  | some (S, G) => runChunk g (budget - max w ((S.B.next - before) / 2)) (left - 1) S G (n + 1)

/-- A proof of `wfBody fn.nIn fn.body = true`, along the pieces in which the body is stored. -/
def proveWf (fn : Expr) : MetaM Expr := do
  let name := fn.constName! ++ `wf
  if (← getEnv).contains name then return mkConst name
  let f ← unsafe evalExpr Fn (mkConst ``Fn) fn
  let stmts := listT (mkConst ``Stmt)
  let part (k : Nat) := fn.constName! ++ Name.mkSimple s!"part{k}"
  let ps := if (← getEnv).contains (part 1) then Isa.Word.pieces f.body else #[f.body]
  -- cuts: (first node, rest of the body, number of statements up to the next cut)
  let mut cuts : Array (Nat × Expr × Nat) := #[(f.nIn, mkApp (mkConst ``Fn.body) fn, 0)]
  let mut i := f.nIn
  for h : k in [0:ps.size] do
    if cuts.back!.2.2 ≥ 2000 then cuts := cuts.push (i, mkConst (part k), 0)
    cuts := cuts.modify (cuts.size - 1) fun c => (c.1, c.2.1, c.2.2 + ps[k].length)
    i := i + (ps[k].map (·.width)).sum
  let mut next := (i, listE (mkConst ``Stmt) [])
  let mut prf := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  for (c, k) in cuts.zipIdx.reverse do
    let ty := prodT natT stmts
    let nm := if k == 0 then name else name ++ Name.mkSimple s!"from{k}"
    let at_ := if k == 0 then mkApp (mkConst ``Fn.nIn) fn else natE c.1
    addDeep <| .thmDecl
      { name := nm, levelParams := [], type := ← mkEq (mkApp2 (mkConst ``wfBody) at_ c.2.1) (mkConst ``Bool.true)
        value := mkAppN (mkConst ``wfTakeK) #[natE c.2.2, at_, c.2.1, natE next.1, next.2,
          mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Option [0]) ty) (optE ty (pairE natT stmts (natE next.1) next.2)), prf] }
    next := (c.1, c.2.1); prf := mkConst nm
  pure prf

/-- Proves `name : check p job = some (c, fn)` by evaluation in the kernel, in pieces
(needs `Sym.KernelCheck` and `x86_trie p`). -/
def proveInKernel (name p : Name) (job c fn : Expr) (budget : Nat := 1500) : MetaM Unit :=
    withTheReader Core.Context ({ · with maxHeartbeats := 0 }) do
  let pv ← unsafe evalExpr Program (mkConst ``Program) (mkConst p)
  let j ← unsafe evalExpr Job (mkConst ``Job) job
  let g := j.cfg pv
  let some S0 := j.init pv | throwError "the job does not start"
  let entryE (e : Nat × Stmt) := pairE natT (mkConst ``Stmt) (natE e.1) (Isa.Word.stmtExpr e.2)
  let raw (k : Nat) (S : St) (G : Guard) (rev hits : Expr) : CoreM Expr :=
    addPlain (name ++ Name.mkSimple s!"state{k}") (mkConst ``Raw) <| mkAppN (mkConst ``Raw.mk)
      #[trieE (mkConst ``SV) (fun _ => svE) S.regs, memE p pv.data.length S.mem, svE S.rip, natE S.B.base, natE S.B.next, rev,
        trieE (listT entryT) (fun _ l => listE entryT (l.map entryE)) S.B.memo,
        trieE (mkConst ``Stmt) (fun _ => Isa.Word.stmtExpr) S.B.flags,
        optE (listT natT) (S.B.want.map fun l => listE natT (l.map natE)), hits,
        listE (mkConst ``Atom) (S.leaks.map Isa.Word.atomExpr), toExpr S.path,
        mkApp7 (mkConst ``Guard.mk) (natE G.top) (natE G.fresh) (natE G.stale) (toExpr G.once) (natE G.used)
          (listE (prodT natT natT) (G.calls.map fun x => pairE natT natT (natE x.1) (natE x.2))) (toExpr G.done)]
  let ctx := #[mkConst (p ++ `trie), mkConst (p ++ `mem), mkConst p, job]
  let refl (ty x : Expr) := mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Option [0]) ty) (optE ty x)
  let reach (k n : Nat) (r proof : Expr) : CoreM Expr := do
    let nm := name ++ Name.mkSimple s!"reach{k}"
    addDeep <| .thmDecl { name := nm, levelParams := [], type := mkAppN (mkConst ``Reach) (ctx ++ #[natE n, r]), value := proof }
    pure (mkConst nm)
  let mut rev := listE entryT []
  let mut hits := listE natT []
  let mut G := Guard.init j S0
  let mut r ← raw 0 S0 G rev hits
  let mut H ← reach 0 0 r (mkAppN (mkConst `Isa.Sym.Reach.startK) (ctx ++ #[r, refl (mkConst ``Raw) r]))
  let mut S := S0
  let mut n := 0
  let mut k := 0
  while n < j.steps do
    let some (S', G', m) := runChunk g budget (j.steps - n) S G | throwError "a step fails"
    k := k + 1
    rev ← addPlain (name ++ Name.mkSimple s!"rev{k}") (listT entryT)
      (Isa.Word.listExpr entryT ((S'.B.rev.take (S'.B.rev.length - S.B.rev.length)).map entryE) rev)
    hits ← addPlain (name ++ Name.mkSimple s!"hits{k}") (listT natT)
      (Isa.Word.listExpr natT ((S'.B.hits.take (S'.B.hits.length - S.B.hits.length)).map natE) hits)
    let r' ← raw k S' G' rev hits
    H ← reach k (n + m) r' (mkAppN (mkConst `Isa.Sym.Reach.stepK)
      (ctx ++ #[natE n, natE m, r, r', H, refl (mkConst ``Raw) r']))
    S := S'; G := G'; r := r'; n := n + m
  let ty := prodT (mkConst ``Contract) (mkConst ``Fn)
  let x := pairE (mkConst ``Contract) (mkConst ``Fn) c fn
  addDeep <| .thmDecl
    { name, levelParams := [], type := ← mkEq (mkApp2 (mkConst ``check) (mkConst p) job) (optE ty x),
      value := mkAppN (mkConst `Isa.Sym.Reach.checkK)
        (ctx ++ #[r, c, fn, mkConst (p ++ `trie_eq), mkConst (p ++ `mem_eq), H, refl ty x, ← proveWf fn]) }

/-- The segments that `n` calls, directly or not, callees first. -/
partial def deps (rs : Array Read) (n : String) : List String :=
  match rs.find? (·.name == n) with
  | none => []
  | some r => (r.uses.flatMap fun u =>
      deps rs u ++ if r.kind == "join" && !rs.any (fun a => a.name == u && a.kind == "aux") then [] else [u]).eraseDups

/-- What is assumed of a segment that is called. -/
def calleeBinder (rs : Array Read) (id : String → String → Ident) (env prog F h : Ident) (g : String) :
    CommandElabM (TSyntax ``Parser.Term.bracketedBinder) :=
  let (gi, gf, gu) := (id g "id", id g "fn", id g "use")
  if rs.any (fun r => r.name == g && r.ext) then `(Parser.Term.bracketedBinderF| ($h : Use.Valid $env $prog $F $gu))
  else `(Parser.Term.bracketedBinderF| ($h : Impl $F $gi $gf))

register_option extract.phase : Nat := { defValue := 0, descr := "1: the definitions only, in the form for the kernel; 2: the theorems only, by cert_decide" }

syntax (name := symExtract) "sym_extract " ident ppSpace ident ppSpace str (&" kernel" <|> &" native")? (" [" ident,* "]")? : command

@[command_elab symExtract] def elabSymExtract : CommandElab := fun stx => do
  let base := (← getCurrNamespace) ++ stx[1].getId
  let prog : Ident := ⟨stx[2]⟩
  let some file := stx[3].isStrLit? | throwUnsupportedSyntax
  let mode := if stx[4].isNone then "" else stx[4][0].getAtomVal ++ stx[4][0][0].getAtomVal
  let chosen := if stx[5].isNone then none else some (stx[5][1].getSepArgs.map (·.getId.toString))
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let rs ← ofExcept (readContracts (← readSource (file ++ ".con")))
  let fnFile := dir / (file ++ ".fn")
  let fns ← if ← fnFile.pathExists then do ofExcept (Isa.Word.parseTable (← readSource (file ++ ".fn"))) else pure #[]
  let nm (seg s : String) := base ++ Name.mkSimple seg ++ Name.mkSimple s
  let id (seg s : String) : Ident := mkIdent (`_root_ ++ nm seg s)
  let pName ← liftTermElabM (realizeGlobalConstNoOverload prog)
  let phase := extract.phase.get (← getOptions)
  let defs (x : CoreM Unit) : CommandElabM Unit := unless phase == 2 do liftCoreM x
  for r in rs do
    if let some o := chosen then
      if !o.contains r.name then continue
    if r.ext then
      let n := r.name
      defs do
        addContract (nm n "c") r.c
        addDef (nm n "use") (mkConst ``Use) (mkApp4 (mkConst ``Use.mk) (natE r.f) (mkConst (nm n "c")) (natE r.job.nArg)
          (natE r.job.outs.length))
        addDef (nm n "id") (mkConst ``Nat) (natE r.f)
      if phase == 1 then continue
      let (vu, use) := (id n "valid_use", id n "use")
      elabCommand (← `(command| theorem $vu:ident {env : Env} {F : Calls} (_ : Loaded env $prog)
        (self : Use.Valid env $prog F $use) : Use.Valid env $prog F $use := self))
      continue
    let n := r.name
    let fn ← match fns[r.f]? with
      | some (_, some fn) => pure fn
      | _ => if phase == 2 then pure ⟨0, [], []⟩ else liftTermElabM do
        -- without the file, run the job
        let us ← r.uses.mapM fun u => unsafe evalExpr Use (mkConst ``Use) (mkConst (nm u "use"))
        let pv ← unsafe evalExpr Program (mkConst ``Program) (mkConst (← realizeGlobalConstNoOverload prog))
        let some (_, fn) := check pv { r.job with uses := us } | throwError "no function for {r.name}"
        pure fn
    if r.kind == "aux" then
      defs do
        if phase == 1 then Isa.Word.addFn (nm n "fn") fn else addFnAuto (nm n "fn") fn
        addDef (nm n "id") (mkConst ``Nat) (natE r.f)
      continue
    if r.kind == "join" then
      defs do
        addContract (nm n "c") r.c
        if phase == 1 then Isa.Word.addFn (nm n "fn") fn else addFnAuto (nm n "fn") fn
        addUse (nm n "use") r.f (nm n "c") (nm n "fn") fn.outs.length
        addDef (nm n "id") (mkConst ``Nat) (natE r.f)
      if phase == 1 then continue
      let (a, b, t, e) := (n ++ "_1", n ++ "_0", n ++ "_t", n ++ "_f")
      let (ok, c, fn, fid, use) := (id n "ok", id n "c", id n "fn", id n "id", id n "use")
      elabCommand (← `(command| theorem $ok:ident : joinOk $(id a "c") $(id b "c") $c $(id a "fn") $(id b "fn")
        $(id t "fn") $(id e "fn") $fn $(id t "id") $(id e "id") = true := by cert_decide))
      let hyp (g : String) : Ident := mkIdent (Name.mkSimple s!"h_{g}")
      let hyps (g : String) : Array Term := ((deps rs g).map fun g => (hyp g : Term)).toArray
      let (env, F, hl) := (mkIdent `env, mkIdent `F, mkIdent `hl)
      let binders : TSyntaxArray ``Parser.Term.bracketedBinder ← (deps rs n).toArray.mapM fun g =>
        calleeBinder rs id env prog F (hyp g) g
      let (v, vu, j) := (id n "valid", id n "valid_use", id n "joins")
      elabCommand (← `(command| theorem $j:ident {$F : Calls} (ht : Impl $F $(id t "id") $(id t "fn"))
        (he : Impl $F $(id e "id") $(id e "fn")) : Joins $F $(id a "fn") $(id b "fn") $fn := joinOk_joins $ok ht he))
      elabCommand (← `(command| theorem $v:ident {$env : Env} {$F : Calls} ($hl : Loaded $env $prog) $binders:bracketedBinder* :
        Valid $env $prog $c (Fn.eval $F $fn) (Fn.Pre $F $fn) :=
        joinOk_valid $ok $(hyp t) $(hyp e) ($(id a "valid") $hl $(hyps a)*) ($(id b "valid") $hl $(hyps b)*)))
      elabCommand (← `(command| theorem $vu:ident {$env : Env} {$F : Calls} ($hl : Loaded $env $prog) $binders:bracketedBinder*
        (self : Impl $F $fid $fn) : Use.Valid $env $prog $F $use := Valid.use ($v $hl $(hyps n)*) self))
      continue
    let trie := (← getEnv).contains (pName ++ `trie)
    let kernel := phase == 0 && (mode == "kernel" || (mode == "" && trie && fn.body.length ≤ 60000))
    let r ← if (kernel || phase == 1) && r.job.want.isNone then liftTermElabM do
        let us ← r.uses.mapM fun u => unsafe evalExpr Use (mkConst ``Use) (mkConst (nm u "use"))
        let pv ← unsafe evalExpr Program (mkConst ``Program) (mkConst pName)
        pure { r with job := neutralHints pv { r.job with uses := us } }
      else pure r
    defs do
      addContract (nm n "c") r.c
      addJob (nm n "job") (nm n "c") r.job (r.uses.map (nm · "use"))
      if kernel || phase == 1 then Isa.Word.addFn (nm n "fn") fn
      else if fn.body.length > 20000 && !(fns[r.f]? matches some (_, some _)) then
        addDef (nm n "fn") (mkConst ``Fn) (mkApp3 (mkConst ``Fn.mk) (natE fn.nIn)
          (mkApp2 (mkConst ``bodyOf) (mkConst pName) (mkConst (nm n "job"))) (Isa.Word.atomsExpr fn.outs))
      else addFnAuto (nm n "fn") fn
      addUse (nm n "use") r.f (nm n "c") (nm n "fn") fn.outs.length
      addDef (nm n "id") (mkConst ``Nat) (natE r.f)
    if phase == 1 then continue
    let tac ← if kernel then `(tactic| decide +kernel) else `(tactic| cert_decide)
    let (ok, job, c, fn, fid, use) := (id n "ok", id n "job", id n "c", id n "fn", id n "id", id n "use")
    let p ← liftTermElabM (realizeGlobalConstNoOverload prog)
    if kernel && trie then
      liftTermElabM <| proveInKernel (nm n "ok") p (mkConst (nm n "job")) (mkConst (nm n "c")) (mkConst (nm n "fn"))
    else
      elabCommand (← `(command| theorem $ok:ident : check $prog $job = some ($c, $fn) :=
        checkEq_sound (by $tac:tactic)))
    let hyp (g : String) : Ident := mkIdent (Name.mkSimple s!"h_{g}")
    let (env, F, hl) := (mkIdent `env, mkIdent `F, mkIdent `hl)
    let binders : TSyntaxArray ``Parser.Term.bracketedBinder ← (deps rs n).toArray.mapM fun g =>
      calleeBinder rs id env prog F (hyp g) g
    let mut hu : Term ← `(uses_nil)
    for u in r.uses.reverse do
      let args : Array Term := ((deps rs u ++ [u]).map fun g => (hyp g : Term)).toArray
      let v := id u "valid_use"
      hu ← `(uses_cons ($v $hl $args*) $hu)
    let (v, vu) := (id n "valid", id n "valid_use")
    elabCommand (← `(command| theorem $v:ident {$env : Env} {$F : Calls} ($hl : Loaded $env $prog) $binders:bracketedBinder* :
      Valid $env $prog $c (Fn.eval $F $fn) (Fn.Pre $F $fn) := check_sound $hl $ok $hu))
    elabCommand (← `(command| theorem $vu:ident {$env : Env} {$F : Calls} ($hl : Loaded $env $prog) $binders:bracketedBinder*
      (self : Impl $F $fid $fn) : Use.Valid $env $prog $F $use := Impl.use $hl $ok $hu self))

end Isa.Sym
