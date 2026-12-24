import StatedBits
import Radix
import NonVacuity
import TowerJoin
import PairAgreement
import SealUpperLevels
import SealEndsTower
/-! For each statement, the definitions outside the libraries on which it rests, and their number of lines. -/
open Lean Elab Command
partial def defClosure (env : Environment) (isP : Name → Bool) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | n :: rest =>
    if seen.contains n || !isP n then defClosure env isP rest seen else
    match env.find? n with
    | none => defClosure env isP rest seen
    | some ci =>
      let more := match ci with
        | .defnInfo d => d.type.getUsedConstants ++ d.value.getUsedConstants
        | .inductInfo d => d.type.getUsedConstants ++ d.ctors.toArray
        | .ctorInfo d => d.type.getUsedConstants.push d.induct
        | .thmInfo _ => #[]
        | c => c.type.getUsedConstants
      defClosure env isP (more.toList ++ rest) (seen.insert n)
run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  let proj (m : Name) : Bool := not <| [`Init, `Std, `Lean, `Mathlib, `Batteries, `Aesop, `Qq, `Plausible, `ProofWidgets,
    `ImportGraph, `LeanSearchClient].contains m.getRoot
  let isP (n : Name) : Bool := match env.getModuleIdxFor? n with | some i => proj mods[i.toNat]! | none => false
  for t in [``TowerLevels.plain_power_bound, ``TowerLevels.plain_pair_agreement_count, ``PolyMultLevels.basic_powers_form, ``PolyMultLevels.basic_powers_bits, ``TowerLevels.leaf_built, ``TowerLevels.seal_rows, ``TowerLevels.recursive_Z, ``TowerLevels.recursive_ends_tower] do
    let some ci := env.find? t | throwError "unknown name"
    let c := defClosure env isP ci.type.getUsedConstants.toList {}
    let mut out : Array String := #[]; let mut lines : Std.HashSet (Name × Nat) := {}
    for n in c.toList do
      if let some ci := env.find? n then
        if !(ci matches .thmInfo _) && !n.isInternal then
          if let some r ← findDeclarationRanges? n then
            let m := mods[(env.getModuleIdxFor? n).get!.toNat]!
            for l in [r.range.pos.line : r.range.endPos.line + 1] do lines := lines.insert (m, l)
            if (ci matches .defnInfo _ || ci matches .inductInfo _) && !(env.isProjectionFn n) then
              out := out.push s!"{n} ({r.range.endPos.line + 1 - r.range.pos.line})"
    logInfo m!"{t}: definition lines {lines.size}; {out.qsort (· < ·)}"
  let some ci := env.find? ``TowerLevels.plain_power_bound | throwError "unknown name"
  logInfo m!"constants: {ci.type.getUsedConstants.qsort (fun a b => a.toString < b.toString)}"
