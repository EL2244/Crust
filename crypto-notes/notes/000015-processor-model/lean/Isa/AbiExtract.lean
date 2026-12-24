import Isa.AbiJobsSound
import Isa.LayerSound
import Isa.RelocExtract
/-!
# Certificates of System V functions

After `sym_extract N prog "file"`, the command `abi_extract N prog "file" (kernel)? ([A, B])?` defines for each entry `A`

* `N.A.sig : Sig`, `N.A.entry : Entry`, `N.A.wiring : Wiring`;
* `N.A.ok : N.A.entry.check prog N.A_1.fn N.A_2.fn N.A.wiring = true`, by evaluation;
* `N.A.sysV`: given `Loaded env prog`, `Impl F g.id g.fn` for the segments `g` that are called, and
  `WordSpec N.A.wiring ..  spec` of the two word functions, `SysV env prog N.A.sig spec`;
* for entries with `apart` and `keeps` that import nothing, `N.A.layer`: given the `Impl` facts,
  `∀ x, N.A_2.fn.Pre F x` and `Q (N.A_2.fn.eval F)`, `Layer prog symbol N.A.sig status Q`.
-/
namespace Isa
open Core X86 Sym Lean Elab Command Meta

deriving instance ToExpr for Arg
deriving instance ToExpr for Sig

def wiringE (w : Wiring) : Expr :=
  let val := mkConst ``Val
  let lv := mkApp (mkConst ``List [0]) val
  let bufs (l : List (List Val × Nat)) := listE (prodT lv (mkConst ``Nat))
    (l.map fun x => pairE lv (mkConst ``Nat) (listE val (x.1.map valE)) (natE x.2))
  mkApp4 (mkConst ``Wiring.mk) (listE val (w.wires.map valE)) (bufs w.ins) (bufs w.outs) (valE w.status)

def Entry.rest (p : Program) (e : Entry) (f2 : Fn) (w : Wiring) (r : Nat) (c1 c2 : Contract) : Bool :=
  abiCheck e.sig p.data.length e.m r c1 c2 && decide (wiring e.sig p.data.length c1 c2 f2.nIn = w)

set_option maxRecDepth 100000 in
kernelize Entry.rest

theorem Entry.checkAt_of {p : Program} {e : Entry} {f1 f2 w r c1 c2}
    (h1 : Sym.check p (e.jobs p.data.length r).1 = some (c1, f1)) (h2 : Sym.check p (e.jobs p.data.length r).2 = some (c2, f2))
    (h : Entry.rest.k p e f2 w r c1 c2 = true) : e.checkAt p f1 f2 w r = true := by
  rw [Entry.rest.k_eq] at h
  simpa only [Entry.checkAt, Entry.rest, h1, h2, decide_true, Bool.true_and] using h

theorem Entry.checkFrom_succ {p : Program} {e : Entry} {f1 f2 w n} (h : e.checkAt p f1 f2 w (16 * n + 8) = true)
    (t : e.checkFrom p f1 f2 w 0 n = true) : e.checkFrom p f1 f2 w 0 (n + 1) = true := by
  simp only [Entry.checkFrom, Nat.zero_add, h, t, Bool.and_self]

theorem Entry.check_of {p : Program} {e : Entry} {f1 f2 w n} (h : (e.m % 16 == 0 && 0 < e.m && e.m / 16 == n) = true)
    (t : e.checkFrom p f1 f2 w 0 n = true) : e.check p f1 f2 w = true := by
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  simp only [Entry.check, h.1.1, h.1.2, h.2, t, beq_self_eq_true, Bool.and_self]

theorem check_same {p : Program} {j j' c c' f} (hj : j = j') (hc : c = c') (h : Sym.check p j' = some (c', f)) :
    Sym.check p j = some (c, f) := hj ▸ hc ▸ h

/-- Proves `name : Entry.check p e f1 f2 w = true` in the kernel, residue by residue. -/
def proveEntryInKernel (name p : Name) (e f1 f2 w : Expr) (a b : Name) : MetaM Unit :=
    withTheReader Core.Context ({ · with maxHeartbeats := 0 }) do
  let pv ← unsafe Meta.evalExpr Program (mkConst ``Program) (mkConst p)
  let ev ← unsafe Meta.evalExpr Entry (mkConst ``Entry) e
  let tt := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let ctx := #[mkConst p, e, f1, f2, w]
  let nD ← Meta.mkAppM ``List.length #[mkApp (mkConst ``Program.data) (mkConst p)]
  let mut acc := tt
  for i in [0:ev.m / 16] do
    let r := 16 * i + 8
    let jobs := mkApp3 (mkConst ``Entry.jobs) e nD (natE r)
    let (j1, j2) := ev.jobs pv.data.length r
    let (some (c1, _), some (c2, _)) := (Sym.check pv j1, Sym.check pv j2) | throwError "residue {r} is refused"
    let at_ := name ++ Name.mkSimple s!"at{r}"
    addContract (at_ ++ `c1) c1
    addContract (at_ ++ `c2) c2
    let half (n : Name) (job c f : Expr) (same : Bool) (seg : Name) : MetaM Unit := do
      -- the job of the segment itself has been checked already
      if same && (← collectAxioms (seg ++ `ok)).all (!·.toString.contains "native") then
        addRefl (n ++ `job) (mkConst ``Job) job (mkConst (seg ++ `job))
        addRefl (n ++ `c) (mkConst ``Contract) c (mkConst (seg ++ `c))
        addDeep <| .thmDecl
          { name := n, levelParams := []
            type := ← Meta.mkEq (mkApp2 (mkConst ``Sym.check) (mkConst p) job) (← Meta.mkAppM ``some #[← Meta.mkAppM ``Prod.mk #[c, f]])
            value := ← Meta.mkAppM ``check_same #[mkConst (n ++ `job), mkConst (n ++ `c), mkConst (seg ++ `ok)] }
      else proveInKernel n p job c f
    half (at_ ++ `first) (← Meta.mkAppM ``Prod.fst #[jobs]) (mkConst (at_ ++ `c1)) f1 (j1 == ev.first) a
    half (at_ ++ `second) (← Meta.mkAppM ``Prod.snd #[jobs]) (mkConst (at_ ++ `c2)) f2 (j2 == ev.second) b
    addDeep <| .thmDecl
      { name := at_, levelParams := []
        type := ← Meta.mkEq (mkAppN (mkConst ``Entry.checkAt) (ctx.push (natE r))) (mkConst ``Bool.true)
        value := mkAppN (mkConst ``Entry.checkAt_of) (ctx ++ #[natE r, mkConst (at_ ++ `c1), mkConst (at_ ++ `c2),
          mkConst (at_ ++ `first), mkConst (at_ ++ `second), tt]) }
    acc := mkAppN (mkConst ``Entry.checkFrom_succ) (ctx ++ #[natE i, mkConst at_, acc])
  addDeep <| .thmDecl
    { name, levelParams := [], type := ← Meta.mkEq (mkAppN (mkConst ``Entry.check) ctx) (mkConst ``Bool.true)
      value := mkAppN (mkConst ``Entry.check_of) (ctx ++ #[natE (ev.m / 16), tt, acc]) }

syntax (name := abiExtract) "abi_extract " ident ppSpace ident ppSpace str (&" kernel")? (" [" ident,* "]")? : command

@[command_elab abiExtract] def elabAbiExtract : CommandElab := fun stx => do
  let base := (← getCurrNamespace) ++ stx[1].getId
  let prog : Ident := ⟨stx[2]⟩
  let some file := stx[3].isStrLit? | throwUnsupportedSyntax
  let kernel := !stx[4].isNone
  let chosen := if stx[5].isNone then none else some (stx[5][1].getSepArgs.map (·.getId.toString))
  let text ← readSource (file ++ ".con")
  let rs ← ofExcept (readContracts text)
  let nm (seg s : String) := base ++ Name.mkSimple seg ++ Name.mkSimple s
  let id (seg s : String) : Ident := mkIdent (`_root_ ++ nm seg s)
  for line in text.splitOn "\n" do
    let "abi" :: n :: e :: st :: al :: cl :: m :: r0 :: top :: args := (line.splitOn " ").filter (!·.isEmpty) | continue
    if let some o := chosen then
      if !o.contains n then continue
    let g : Sig := ⟨e.toNat!, ← ofExcept ((args.filter (!·.startsWith "keep:")).mapM parseArg), st.toNat!, al == "1", cl.startsWith "1",
      ((cl.splitOn ":")[1]?).map fun v => BitVec.ofNat 64 v.toNat!,
      (args.filter (·.startsWith "keep:")).filterMap fun a => (a.drop 5).toString.toNat?,
      ((args.find? (·.startsWith "keep:k0:")).map fun a => BitVec.ofNat 64 (a.drop 8).toString.toNat!),
      (args.filter (·.startsWith "keep:lose:")).map fun a => (a.drop 10).toString.toNat!⟩
    let (a, b) := (n ++ "_1", n ++ "_2")
    let (some r1, some r2) := (rs.find? (·.name == a), rs.find? (·.name == b)) | throwError "no segments for {n}"
    let phase := extract.phase.get (← getOptions)
    unless phase == 2 do liftCoreM do
      addDef (nm n "sig") (mkConst ``Sig) (toExpr g)
      addDef (nm n "entry") (mkConst ``Entry) (mkAppN (mkConst ``Entry.mk)
        #[mkConst (nm n "sig"), natE m.toNat!, natE r0.toNat!, natE top.toNat!, mkConst (nm a "job"), mkConst (nm b "job")])
      addDef (nm n "wiring") (mkConst ``Wiring) (wiringE (wiring g r1.nD r1.c r2.c r2.job.nArg))
    if phase == 1 then continue
    let tac ← if kernel then `(tactic| decide +kernel) else `(tactic| cert_decide)
    let (ok, ent, sig, w, f1, f2) := (id n "ok", id n "entry", id n "sig", id n "wiring", id a "fn", id b "fn")
    let pName ← liftTermElabM (realizeGlobalConstNoOverload prog)
    if phase == 0 && (← getEnv).contains (pName ++ `trie) && (kernel || (r1.job.steps + r2.job.steps) * (m.toNat! / 16) ≤ 60000) then
      liftTermElabM <| proveEntryInKernel (nm n "ok") pName (mkConst (nm n "entry")) (mkConst (nm a "fn")) (mkConst (nm b "fn"))
        (mkConst (nm n "wiring")) (base ++ Name.mkSimple a) (base ++ Name.mkSimple b)
    else
      elabCommand (← `(command| theorem $ok:ident : Entry.check $prog $ent $f1 $f2 $w = true := by $tac:tactic))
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
    let (u1, u2, v) := (← uses r1, ← uses r2, id n "sysV")
    elabCommand (← `(command| theorem $v:ident {$env : Env} {$F : Calls} ($hl : Loaded $env $prog) $binders:bracketedBinder*
      {spec : List (List Byte) → W → List (List Byte) → Prop}
      (hw : WordSpec $w (Fn.eval $F $f1) (Fn.eval $F $f2) (Fn.Pre $F $f1) (Fn.Pre $F $f2) spec) :
      SysV $env $prog $sig spec := Entry.sysV (e := $ent) $hl $ok $u1 $u2 hw))
    let ds := (deps rs a ++ deps rs b).eraseDups
    if g.onWords && !rs.any (fun r => r.ext && ds.contains r.name) then
      let P ← liftCoreM do evalProgram (← realizeGlobalConstNoOverload prog)
      let some (sym, _) := P.labels.find? (·.2 == g.entry) | continue
      let st := if r2.job.outs.contains (.reg rax) then mkIdent ``Bool.true else mkIdent ``Bool.false
      let hs : Array Term := (ds.map fun g => (hyp g : Term)).toArray
      let l := id n "layer"
      elabCommand (← `(command| theorem $l:ident {$F : Calls} $binders:bracketedBinder* (hp : ∀ x, Fn.Pre $F $f2 x)
        {Q : (List W → List W) → Prop} (hq : Q (Fn.eval $F $f2)) : Layer $prog $(quote sym) $sig $st Q :=
        Layer.intro (w := $w) (f1 := $f1) (fun _ hl _ hw => $v hl $hs* hw) (by $tac:tactic) hp hq))

end Isa
