import Isa.A64.AbiExtract
/-! # `abi_public64 N "file"` defines `N.A.sig`, `N.A.entry` and `N.A.wiring` for each entry `A` of `file.abi64`, without a check -/
namespace Isa.A64
open Isa Core X86 Sym Lean Elab Command Meta

syntax (name := abiPublic64) "abi_public64 " ident ppSpace str : command

@[command_elab abiPublic64] def elabAbiPublic64 : CommandElab := fun stx => do
  let base := (← getCurrNamespace) ++ stx[1].getId
  let some file := stx[2].isStrLit? | throwUnsupportedSyntax
  let rs ← ofExcept (readContracts (← readSource (file ++ ".con")))
  let nm (seg s : String) := base ++ Name.mkSimple seg ++ Name.mkSimple s
  for line in (← readSource (file ++ ".abi64")).splitOn "\n" do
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

end Isa.A64
