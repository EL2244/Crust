import Validator.Validator
/-! Walk of the code under theR (definitions, not proofs; csimp targets followed): what is unsafe, partial, opaque, replaced; which fields reach a hash. -/
open Lean Elab Command Meta
def walk (env : Environment) (q : List Name) : CommandElabM (Std.HashMap Name Name) := do
  let cs := (Compiler.CSimp.ext.getState env).map; let mut seen : Std.HashMap Name Name := {}; let mut q := q.map (·, Name.anonymous)
  while !q.isEmpty do
    let (n, p) := q.head!; q := q.tail
    if seen.contains n then continue
    let some c := env.find? n | continue
    if c.isTheorem || (← liftTermElabM (try isProp c.type <||> forallTelescopeReducing c.type (fun _ b => pure b.isProp) catch _ => pure false)) then continue
    seen := seen.insert n p
    let m := ((env.getModuleIdxFor? n).map (env.header.moduleNames[·.toNat]!)).getD .anonymous; if [`Init, `Lean, `Std].contains m.getRoot then continue
    q := (((c.value? (allowOpaque := true)).map (·.getUsedConstants.toList)).getD [] ++ ((cs.find? n).map (·.toDeclName)).toList ++ (Compiler.getImplementedBy? env n).toList).map (·, n) ++ q
  pure seen
run_cmd do
  let env ← getEnv; let s ← walk env [``ReadStatement.theR]; let md := fun n => ((env.getModuleIdxFor? n).map (env.header.moduleNames[·.toNat]!)).getD .anonymous
  let own := s.toList.filter fun x => ! [`Init, `Lean, `Std].contains (md x.1).getRoot; let path := fun (s : Std.HashMap Name Name) n => (List.range 9).foldl (fun l _ => s.getD l.head! .anonymous :: l) [n] |>.filter (· != .anonymous)
  let bad := own.filter fun x => let c := (env.find? x.1).get!; c.isUnsafe || c.isPartial || c matches .opaqueInfo _ || c matches .axiomInfo _ || (Compiler.getImplementedBy? env x.1).isSome || isExtern env x.1 || isNoncomputable env x.1
  logInfo m!"constants {own.length}, modules {(own.map (md ·.1)).eraseDups.length}, Mathlib {(own.filter fun x => (md x.1).getRoot == `Mathlib).length}; flagged {bad.map (path s ·.1)}; choice {[``Classical.choice, ``Classical.propDecidable, ``sorryAx].filterMap fun n => if s.contains n then some (path s n) else none}"
  logInfo m!"csimp {(own.filter fun x => ((Compiler.CSimp.ext.getState env).map.find? x.1).isSome).map (·.1)}; special {(s.toList.filter fun x => (md x.1).getRoot != `LedgerRules && ((env.find? x.1).get! matches .opaqueInfo _ || (Compiler.getImplementedBy? env x.1).isSome || x.1.getRoot == `ShareCommon || x.1.getRoot == `Task)).map (·.1)}"
  let H := [``ReadStatement.real, ``ReadStatement.rounds, ``ReadStatement.kec, ``Words.shake256, ``ReadStatement.lits, ``ReadStatement.keyOf, ``LedgerRules.ChainCircuits.ByteBridge.rnd, ``LedgerRules.ChainCircuits.ByteBridge.gU, ``Leaf.cmp, ``CompiledCircuits.realC, ``LedgerRules.BackendDecider.b2, ``LedgerRules.BackendDecider.xof, ``LedgerRules.ChainCircuits.QuadByteHash.p12, ``TowerProofs.KeccakPerm.kL, ``CompiledCircuits.HiddenChild.fd, ``CompiledCircuits.ServiceTables.fd, ``BlakeCompression.rounds, ``Standards.Fips202.KECCAK_p, ``Standards.Rfc7693.F, ``Standards.Fips180.SHA256.processBlock]
  for f in [``ReadStatement.dec, ``ReadStatement.accN, ``ReadStatement.rowsN, ``ReadStatement.codeN, ``ReadStatement.passN, ``ReadStatement.accI, ``ReadStatement.rowsI, ``ReadStatement.lanesI, ``ReadStatement.codeI, ``ReadStatement.passI, ``ReadStatement.adv, ``ReadStatement.kidsN, ``ReadStatement.kidsI, ``ReadStatement.moreN, ``ReadStatement.moreI, ``ReadStatement.runR] do
    let t ← walk env [f]; let mut n : Nat := 0
    for x in t.toList do if ! [`Init, `Lean, `Std, `Mathlib, `Batteries].contains (md x.1).getRoot then if let some r ← findDeclarationRanges? x.1 then n := n + r.range.endPos.line - r.range.pos.line + 1
    logInfo m!"{f}: lines {n}; hashes {H.filter t.contains}"
