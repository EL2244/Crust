import LedgerRules.RegistryTests
import LedgerRules.RegistryCacheVal
import PlainWords.ChecksGivePlain
/-! ledgertest DIR: evaluates Lean's relations on the witnesses in DIR/steps.bin, with the ties that the mechanical check makes between parts,
    and replays DIR/chain.bin under Lean's block rules. A test, which proves nothing. -/
open LedgerRules LedgerRules.ChainCircuits LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory CompiledCircuits CompiledCircuits.DerivationTables
namespace LedgerTest
def c := Kit.testCfg
def u64 (b : ByteArray) (i : Nat) : UInt64 := (List.range 8).foldr (fun j x => x <<< 8 ||| (b.get! (i + j)).toUInt64) 0
/-- the instance with both calls under a free key -/
def ops : Ops W4 := let o := opsQuadK c.nt c.chid c.chid QuadByteHash.p12
  { o with H := fun t xs => if t = 1044 then ByteBridge.cmp 0 (ByteBridge.lf 40 27) (xs.getD 0 .z) (xs.getD 1 .z) (xs.getD 2 .z) else o.H t xs }
abbrev V := Vars W4 UInt64 Bool
structure Step where
  id : Nat
  out : W4
  kids : List W4
  parts : List (String × V)
  sigs : List (Array UInt64)
abbrev Rd := StateM Nat
def read (b : ByteArray) : Rd Step := do
  let x : Rd UInt64 := modifyGet fun i => (u64 b i, i + 8)
  let n : Rd Nat := (·.toNat) <$> x
  let w : Rd W4 := do pure ⟨← x, ← x, ← x, ← x⟩
  let rep {α} (k : Nat) (f : Rd α) : Rd (Array α) := (Array.range k).mapM fun _ => f
  let id ← n; let nk ← n; let np ← n; let ns ← n; let out ← w; let kids ← rep nk w
  let parts ← rep np do
    let name ← x; let a ← n; let d ← n; let e ← n; let ws ← rep a w; let ns ← rep d x; let bs ← rep e x
    pure (String.ofList (((List.range 8).map fun j => Char.ofNat ((name >>> (8 * j).toUInt64).toNat % 256)).filter (· ≠ Char.ofNat 0)), (⟨(ws.getD · .z), (ns.getD · 0), fun i => bs.getD i 0 == 1⟩ : V))
  let sigs ← rep ns do let k ← n; rep k x
  pure ⟨id, out, kids.toList, parts.toList, sigs.toList⟩
/-- the value of a term, each shared subterm once -/
unsafe def evalTm (ρ : Env) (t : Tm) : StateM (Std.HashMap USize (List TowerField.K)) (List TowerField.K) := do
  let p := ptrAddrUnsafe t
  if let some y := (← get)[p]? then return y
  let y ← match t with
    | .nil => pure []
    | .cons h r => do let a ← evalTm ρ h; let b ← evalTm ρ r; pure (a.getD 0 0 :: b)
    | .app o a => do pure (sem ρ o (← evalTm ρ a))
    | .out j a => do pure [(← evalTm ρ a).getD j 0]
  modify (·.insert p y); pure y
def fastC : Cf := fun t lf k p q => (encW (ByteBridge.cmp ⟨t⟩ ⟨lf⟩ (decW k) (decW p) (decW q)), if lf.toNat = 64 + 2 ^ 32 * 10 then (realC t lf k p q).2 else Leaf.Z)
unsafe def sigFails (G : List (String × Tm)) (s : Array UInt64) : List String :=
  let ρ : Env := ⟨fun i => (s.getD i 0).toBitVec, fun t lf k p q => (encW (ByteBridge.cmp ⟨t⟩ ⟨lf⟩ (decW k) (decW p) (decW q)), if p.b.toNat % 2 ^ 32 = 8 then (realC t lf k p q).2 else Leaf.Z), fun _ _ => []⟩
  let f : StateM (Std.HashMap USize (List TowerField.K)) (List (String × Tm)) := G.filterM fun (z : String × Tm) => do pure ((← evalTm ρ z.2).getD 0 0 != 0)
  ((f.run' {}).run.map Prod.fst).eraseDups
/-- names of the failed checks and ties -/
unsafe def fails (G : List (String × Tm)) (s : Step) : List String :=
  let A := val ops; let P := c.P; let S := shpBuilt; let v := fun n => (s.parts.lookup n).getD ⟨fun _ => .z, fun _ => 0, fun _ => false⟩
  let ck := fun (R : Rel Ck) n => ((R.cks A (v n)).filter (!·.2.ok)).map fun x => s!"{n}:{repr x.1}"
  let tie := fun (n : String) (a b : List W4) => if a = b then [] else [s!"tie {n}"]
  let F := s.out :: s.kids; let i := s.id
  let rows := (List.range s.sigs.length).map fun n => rowR.out A (v s!"row{n}")
  let sg := s.sigs.zipIdx.flatMap fun x => sigFails G x.1 ++ tie "sig" (rowR.port A (v s!"row{x.2}")) [⟨x.1[0]!, x.1[1]!, x.1[2]!, x.1[3]!⟩, ⟨x.1[4]!, x.1[5]!, x.1[6]!, x.1[7]!⟩]
  let app := fun (R : Rel Ck) => ck R "app" ++ tie "app" (R.port A (v "app")) (F ++ rows) ++ sg
  if i = 5 then ck c.cut.R "file" ++ tie "file" [c.cut.R.out A (v "file")] F
  else if i = 6 then app (mgR P) else if i = 7 then app (mvR P (S.mw + 1)) else if i = 11 then app (rlR P c.d 1 S.one) else if i = 8 ∨ i = 9 then app (gR c.d 1 (i = 9) (os c i))
  else if i = 2 ∨ i = 4 then ck (glR c i) "glue" ++ tie "glue" ((glR c i).port A (v "glue")) F
  else if i < 5 ∨ i = 10 then let y := (flR c i).out A (v "file")
    ck (glR c i) "glue" ++ ck (flR c i) "file" ++ tie "glue" ((glR c i).port A (v "glue")) (F ++ [y]) ++ tie "open" (((opnR (tagC i)).port A (v "open")).take 1) [y]
  else if i = 16 ∨ i = 17 then let k := s.kids.length; let m := wm i; let t := (tpR k).port A (v "join"); let e := (fnR m).port A (v "end"); let x := e.getD 1 .z
    (List.range' 1 k).flatMap (fun j => ck (kdR P) s!"kid{j - 1}" ++ tie s!"kid{j}" ((kdR P).port A (v s!"kid{j - 1}")) [t.getD j .z, F.getD j .z, x]) ++ ck (fnR m) "end" ++ tie "root" (e.take 1) [s.out] ++
    (if m = 0 then tie "top" (e.drop 2) (t.take 1) else (List.range m).flatMap fun j => ck (slR S.sn S.sd) s!"slots{j}" ++ tie s!"slots{j}" ((slR S.sn S.sd).port A (v s!"slots{j}")) ((e.drop (2 + 2 * j)).take 2 ++ t.take 1))
  else tie "wrap" [s.out] s.kids
end LedgerTest
open LedgerTest in
unsafe def main (args : List String) : IO UInt32 := do
  let dir := args.headD "."; let b ← IO.FS.readBinFile s!"{dir}/steps.bin"; let G := WordSigSet.named c.Sb
  let mut i := 0; let mut n := 0; let mut bad := 0; let mut ids : List Nat := []
  while i < b.size do
    let (s, j) := (read b).run i; let f := fails G s; i := j; n := n + 1; ids := ids.insert s.id
    if f ≠ [] then bad := bad + 1; IO.println s!"step {n} id {s.id}: {f.take 8}"
  IO.println s!"steps {n}, failed {bad}, ids {ids.mergeSort}"
  let b ← IO.FS.readBinFile s!"{dir}/chain.bin"; let P := c.P; let Ln : Lane W4 := lane0 P
  let w := fun i => (⟨u64 b i, u64 b (i + 8), u64 b (i + 16), u64 b (i + 24)⟩ : W4)
  let mut s : St W4 (c.Hs.S W4) × Ln.S := (genesis ops P c.Hs, Ln.init); let mut stamps := 0; i := 0; n := 0
  while i < b.size do
    let l := (u64 b (i + 64)).toNat; let x := (b.extract (i + 72) (i + 72 + l)).toList
    match checkBlock P ops c.Hs {} Ln (fun _ _ => true) s (w i, w (i + 32)) x with
    | .error e => IO.println s!"block {n} refused: {repr e}"; return 1
    | .ok r =>
      s := r.1
      for (p, e) in r.2.1.zip (evs P x) do
        stamps := stamps + 1
        if e.length = 32 ∧ (ops.H 27 [tree1 ops (opens ops P p), anc ops p]).bytes ≠ e then IO.println s!"block {n}: another root"; bad := bad + 1
    i := i + 72 + l; n := n + 1
  IO.println s!"blocks {n} accepted, stamps {stamps}"
  return if bad = 0 then 0 else 1
