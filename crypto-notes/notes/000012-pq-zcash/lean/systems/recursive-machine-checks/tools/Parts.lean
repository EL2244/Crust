import RecursiveGate.ParallelTest
import LedgerRules.RegistryServiceChild
import tools.Seats
/-! The statements that the mechanical checks look for in each circuit, apart from the frame, the children's verifiers and the fold: one list of parts an id. -/
namespace Tools
open CompiledCircuits CompiledCircuits.DerivationTables LedgerRules.ChainCircuits LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory List
variable [S : Shp] (c : CompiledCircuits.Cfg)
/-- a relation whose ports from the fifth on go to an inner proof's verifier -/
def inner (sv : Bool) (s : Stm) (first : List Nat) : List Part := let q := names 2000 (s.port.length - 4)
  let y := if sv then let t := ServiceTables.text c.serv; IndexedVerifierText.walk t t.sp [] [] else let t := HiddenChild.text c.child; MaskedVerifierText.walk t t.sp [] []
  [rel "file" s (first ++ q), ⟨"calls", 1, false, ⟨[], [], []⟩, [], y.1, y.2.1⟩, ⟨"pure", 2, false, if sv then ServiceTables.pureS c.serv else HiddenChild.pureS c.child, q, [], []⟩,
    ⟨"whole", 3, false, if sv then ServiceTables.stm c.serv else c.H, q, [], []⟩]
def parts (i : Nat) : List Part := let F := names 0 (4 + 10 * (kids i).length); let rq := names 1100 (4 * (os c i).length); let H := F.take 8 ++ (F.drop 14).take 4; let p := names 1000 4
  if i = 5 then inner c false ((c.cut.R.moved free false).stm c.cv) (F.take 4)
  else if i = 6 then [rel "app" ((mgR c.P).stm c.cv) H]
  else if i = 7 then [rel "app" ((mvR c.P (S.mw + 1)).stm c.cv) (F.take 8)]
  else if i = 11 then rel "app" (release c) (F.take 8 ++ rq) :: sigs c i
  else if i = 8 ∨ i = 9 then rel "app" ((gR c.d 1 (i = 9) (os c i)).stm c.cv) (F.take 8 ++ rq) :: sigs c i
  else if i = 2 ∨ i = 4 then [rel "glue" ((glR c i).stmX (cx c)) H]
  else if i = 1 ∨ i = 3 ∨ i = 10 then let f := ((flR c i).moved free false).stm (cx c)
    rel "glue" ((glR c i).stmX (cx c)) (F.take 8 ++ p) :: rel "open" ((opnR (tagC i)).stm (cx c)) (p ++ names 1300 32) :: if i = 10 then [rel "file" f p] else inner c (i = 3) f p
  else if i = 16 ∨ i = 17 then let k := (kids i).length; let m := wm i; let x := names 1000 4; let u := names 1004 4; let at' := fun a j => names (100000 * (j + 1) + a) 4
    rel "kid" ((kdR c.P).stm c.cv) (at' 0 0 ++ names 4 4 ++ x) true :: (if m = 0 then [] else [rel "slots" ((slR S.sn S.sd).stm c.cv) (at' 4 0 ++ at' 8 0 ++ u) true]) ++
    [rel "join" ((tpR k).stm c.cv) (u ++ (range k).flatMap (at' 0)), rel "end" ((fnR m).stm c.cv) (F.take 4 ++ x ++ if m = 0 then u else (range m).flatMap fun j => at' 4 j ++ at' 8 j)]
  else []
end Tools
