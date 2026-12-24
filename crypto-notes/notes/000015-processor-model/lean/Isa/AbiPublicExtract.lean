import Isa.AbiExtract
/-! # `abi_public N "file" [A, B]` defines `N.A.sig`, `N.A.entry` and `N.A.wiring` for each entry `A`, without a check -/
namespace Isa
open Core X86 Sym Lean Elab Command Meta

syntax (name := abiPublic) "abi_public " ident ppSpace str " [" ident,* "]" : command

@[command_elab abiPublic] def elabAbiPublic : CommandElab := fun stx => do
  let base := (← getCurrNamespace) ++ stx[1].getId
  let some file := stx[2].isStrLit? | throwUnsupportedSyntax
  let text ← readSource (file ++ ".con")
  let rs ← ofExcept (readContracts text)
  let nm (seg s : String) := base ++ Name.mkSimple seg ++ Name.mkSimple s
  for line in text.splitOn "\n" do
    let "abi" :: n :: e :: st :: al :: cl :: m :: r0 :: top :: args := (line.splitOn " ").filter (!·.isEmpty) | continue
    if !(stx[4].getSepArgs.map (·.getId.toString)).contains n then continue
    let g : Sig := ⟨e.toNat!, ← ofExcept ((args.filter (!·.startsWith "keep:")).mapM parseArg), st.toNat!, al == "1", cl.startsWith "1",
      ((cl.splitOn ":")[1]?).map fun v => BitVec.ofNat 64 v.toNat!,
      (args.filter (·.startsWith "keep:")).filterMap fun a => (a.drop 5).toString.toNat?,
      ((args.find? (·.startsWith "keep:k0:")).map fun a => BitVec.ofNat 64 (a.drop 8).toString.toNat!),
      (args.filter (·.startsWith "keep:lose:")).map fun a => (a.drop 10).toString.toNat!⟩
    let (a, b) := (n ++ "_1", n ++ "_2")
    let (some r1, some r2) := (rs.find? (·.name == a), rs.find? (·.name == b)) | throwError "no segments for {n}"
    liftCoreM do
      addDef (nm n "sig") (mkConst ``Sig) (toExpr g)
      addDef (nm n "entry") (mkConst ``Entry) (mkAppN (mkConst ``Entry.mk)
        #[mkConst (nm n "sig"), natE m.toNat!, natE r0.toNat!, natE top.toNat!, mkConst (nm a "job"), mkConst (nm b "job")])
      addDef (nm n "wiring") (mkConst ``Wiring) (wiringE (wiring g r1.nD r1.c r2.c r2.job.nArg))

end Isa
