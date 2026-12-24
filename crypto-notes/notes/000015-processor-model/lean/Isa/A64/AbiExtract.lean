import Isa.A64.AbiJobs
import Isa.A64.Layer
import Isa.RelocExtract
import Isa.Sym.Extract
import Isa.A64.Jobs
/-!
# Certificates of AArch64 functions

The theorems that the commands apply (`Entry.aapcs` of `AbiJobsSound.lean`, `Layer.intro` of `LayerSound.lean`) are named in
full and imported where the commands are used, so that this module, which is compiled,
imports no file of lemmas.

After `sym_extract N prog "file"`, the command `abi_extract64 N prog "file"` defines for each line of `file.abi64`
(written beside the contract file, which x86's parser then reads as it is), an entry `A`:

* `N.A.sig : Sig`, `N.A.entry : Entry`, `N.A.wiring : Wiring`;
* `N.A.ok : A64.check prog N.A.entry N.A_1.fn N.A_2.fn N.A.wiring = true`, by evaluation;
* `N.A.aapcs`: given `Loaded env prog`, `Impl F g.id g.fn` for the segments `g` that are called, and
  `WordSpec N.A.wiring ..  spec` of the two word functions, `A64.Aapcs env prog N.A.sig spec`;
* for entries on words (`A64.onWords`) that import nothing, `N.A.layer`: given the `Impl` facts,
  `∀ x, N.A_2.fn.Pre F x` and `Q (N.A_2.fn.eval F)`, `A64.Layer prog symbol N.A.sig status Q`.

`sym_run64 "X.jobs" "OUT" "a.S" ..` runs an AArch64 job file while Lean elaborates, as `sym_run` does for x86.
-/
namespace Isa.A64
open Isa Core X86 Sym Lean Elab Command Meta

deriving instance ToExpr for Arg
deriving instance ToExpr for Sig

/-- As in `AbiExtract.lean`. -/
def wiringE (w : Wiring) : Expr :=
  let val := mkConst ``Val
  let lv := mkApp (mkConst ``List [0]) val
  let bufs (l : List (List Val × Nat)) := listE (prodT lv (mkConst ``Nat))
    (l.map fun x => pairE lv (mkConst ``Nat) (listE val (x.1.map valE)) (natE x.2))
  mkApp4 (mkConst ``Wiring.mk) (listE val (w.wires.map valE)) (bufs w.ins) (bufs w.outs) (valE w.status)

syntax (name := abiExtract64) "abi_extract64 " ident ppSpace ident ppSpace str : command

@[command_elab abiExtract64] def elabAbiExtract64 : CommandElab := fun stx => do
  let base := (← getCurrNamespace) ++ stx[1].getId
  let prog : Ident := ⟨stx[2]⟩
  let some file := stx[3].isStrLit? | throwUnsupportedSyntax
  let rs ← ofExcept (readContracts (← readSource (file ++ ".con")))
  let text ← readSource (file ++ ".abi64")
  let nm (seg s : String) := base ++ Name.mkSimple seg ++ Name.mkSimple s
  let id (seg s : String) : Ident := mkIdent (`_root_ ++ nm seg s)
  for line in text.splitOn "\n" do
    let "abi64" :: n :: e :: st :: al :: cl :: m :: r0 :: top :: args := (line.splitOn " ").filter (!·.isEmpty) | continue
    let g : Sig := ⟨e.toNat!, ← ofExcept ((args.filter (!·.startsWith "keep:")).mapM parseArg), st.toNat!, al == "1", cl.startsWith "1",
      ((cl.splitOn ":")[1]?).map fun v => BitVec.ofNat 64 v.toNat!,
      (args.filter (·.startsWith "keep:")).filterMap fun a => (a.drop 5).toString.toNat?,
      ((args.find? (·.startsWith "keep:k0:")).map fun a => BitVec.ofNat 64 (a.drop 8).toString.toNat!), []⟩
    let (a, b) := (n ++ "_1", n ++ "_2")
    let (some r1, some r2) := (rs.find? (·.name == a), rs.find? (·.name == b)) | throwError "no segments for {n}"
    liftCoreM do
      addDef (nm n "sig") (mkConst ``Sig) (toExpr g)
      addDef (nm n "entry") (mkConst ``Entry) (mkAppN (mkConst ``Entry.mk)
        #[mkConst (nm n "sig"), natE m.toNat!, natE r0.toNat!, natE top.toNat!, mkConst (nm a "job"), mkConst (nm b "job")])
      addDef (nm n "wiring") (mkConst ``Wiring) (wiringE (wiring g r1.nD r1.c r2.c r2.job.nArg))
    let (ok, ent, sig, w, f1, f2) := (id n "ok", id n "entry", id n "sig", id n "wiring", id a "fn", id b "fn")
    elabCommand (← `(command| theorem $ok:ident : A64.check $prog $ent $f1 $f2 $w = true := by cert_decide))
    let hyp (g : String) : Ident := mkIdent (Name.mkSimple s!"h_{g}")
    let (env, F, hl) := (mkIdent `env, mkIdent `F, mkIdent `hl)
    let binders : TSyntaxArray ``Parser.Term.bracketedBinder ← (deps rs a ++ deps rs b).eraseDups.toArray.mapM fun g =>
      calleeBinder rs id env prog F (hyp g) g
    let uses (r : Read) : CommandElabM Term := do
      let mut hu : Term ← `(uses_nil)
      for u in r.uses.reverse do
        let args : Array Term := ((deps rs u ++ [u]).map fun g => (hyp g : Term)).toArray
        let v := id u "valid_use"
        hu ← `(uses_cons ($v $hl $args*) $hu)
      pure hu
    let (u1, u2, v) := (← uses r1, ← uses r2, id n "aapcs")
    elabCommand (← `(command| theorem $v:ident {$env : Env} {$F : Calls} ($hl : Loaded $env $prog) $binders:bracketedBinder*
      {spec : List (List Byte) → W → List (List Byte) → Prop}
      (hw : WordSpec $w (Fn.eval $F $f1) (Fn.eval $F $f2) (Fn.Pre $F $f1) (Fn.Pre $F $f2) spec) :
      A64.Aapcs $env $prog $sig spec := $(mkIdent `Isa.A64.Entry.aapcs) (e := $ent) $hl $ok $u1 $u2 hw))
    -- a function on words that imports nothing is also a layer
    let ds := (deps rs a ++ deps rs b).eraseDups
    if A64.onWords g && !rs.any (fun r => r.ext && ds.contains r.name) then
      let P ← liftCoreM do evalProgram (← realizeGlobalConstNoOverload prog)
      let some (sym, _) := P.labels.find? (·.2 == g.entry) | continue
      let st := if r2.job.outs.contains (.reg A64.ret) then mkIdent ``Bool.true else mkIdent ``Bool.false
      let hs : Array Term := (ds.map fun g => (hyp g : Term)).toArray
      let l := id n "layer"
      elabCommand (← `(command| theorem $l:ident {$F : Calls} $binders:bracketedBinder* (hp : ∀ x, Fn.Pre $F $f2 x)
        {Q : (List W → List W) → Prop} (hq : Q (Fn.eval $F $f2)) : A64.Layer $prog $(quote sym) $sig $st Q :=
        $(mkIdent `Isa.A64.Layer.intro) (w := $w) (f1 := $f1) (fun _ hl _ hw => $v hl $hs* hw) (by cert_decide) hp hq))

elab "sym_run64 " jobs:str out:str files:str+ : command => do
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let P ← Core.readFiles (files.toList.map fun f => (dir / f.getString).toString) (a64 := true)
  let text ← Isa.readSource jobs.getString
  let imports ← readImports64 P text ((dir / jobs.getString).parent.getD ".")
  let done ← ofExcept ((runJobsM64 P text imports false).run #[]).1
  let out := dir / out.getString
  IO.FS.createDirAll (out.parent.getD ".")
  IO.FS.writeFile (out.toString ++ ".fn") (String.join ((List.range (done.foldl (fun m d => max m (d.f + 1)) 0)).map fun i =>
    match done.find? (·.f == i) with
    | some d => if d.ext then s!"extern {i} {d.name}\n" else Isa.Word.fnText d.f d.name d.x.fn
    | none => s!"extern {i} f{i}\n"))
  IO.FS.writeFile (out.toString ++ ".con") (String.join (done.toList.map fun d =>
    { d with abi := if d.abi.startsWith "abi64" then "" else d.abi }.text P.prog.data.length done))
  IO.FS.writeFile (out.toString ++ ".abi64") (String.join (done.toList.filterMap fun d => if d.abi.startsWith "abi64" then some d.abi else none))

end Isa.A64
