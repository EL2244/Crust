import Ledger.WeakerPremiseClaims
import Ledger.JoinedGameTable
import Ledger.Statements
/-! Instances for lifts, the weaker premise, mints and the joined game -/
namespace PrunedLedger.CheckInstances
open PrunedLedger PrunedLedger.ToySizeRuns
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 100000
-- lifts: cell 0 at anchor 6, cells 1, 2 at anchor 7 (a block with a form lies between); not a chain under the full premises
def Ys := pf 1001 (sweep P 0 n5 (addr A 0) 6) 3 c1 6 0
def cL : WChain := c1 ++ [[Ys]]
def Y7 := pf 1001 q1 2 cL 7 1
def YL : WForm := { Y7 with vw := Y1.vw.take 1 ++ Y7.vw.drop 1 }
theorem lifted : LiftedAnchors.Wd P H (cL ++ [[YL]]) ∧ ¬ Wd P H (cL ++ [[YL]]) ∧ ¬ Wd P H (cL ++ [[{ YL with ℓ := 6 }]]) ∧ Clean H (calls P H (cL ++ [[YL]])) := by kernel_run
-- weaker premise: a form with no path, no ground and a wrong anchor
instance (x w) : Decidable (RingOnly.V P H x w) := by unfold RingOnly.V; infer_instance
def Y3 := pf 1001 (sweep P 0 { n30 with v := 31 } 1 6) 5 c1 6 0
theorem ring_only : RingOnly.Ring P H 0 Y3 ∧ ¬ Ring P H (anchor P H c1.pub) Y3 ∧ Clean H (Y3.calls P H) := by kernel_run
-- mints: mint 40 to A, spend it two blocks later
def nM : Note Nat := ⟨addr A 0, 40, H .pub [55, 0], 321⟩
def cM : WChain := [[MintedItems.mint H (nM.tri H).κ 55 40], []]
def YM := pf 1001 (sweep P 0 nM (addr B 0) 2) 3 cM 2 0
theorem mintChain : MintedItems.Wd P H (cM ++ [[YM]]) := by
  refine ⟨⟨by decide +kernel, fun x m => ?_⟩, by decide +kernel⟩
  have : x = (0, MintedItems.mint H (nM.tri H).κ 55 40) ∨ x = (2, YM) := by simpa [forms, cM] using m
  rcases this with rfl | rfl
  · exact .inl ⟨_, _, by decide, rfl⟩
  · exact .inr (by decide +kernel)
theorem mint_clean : Clean H (MintedItems.mintCalls (cM ++ [[YM]]) ++ callsV P H (cM ++ [[YM]])) ∧ pool (cM ++ [[YM]] : WChain).pub = 40 ∧ YM.ins.length = 1 := by kernel_run
-- a mint and a form with one id are outside the premises with mints
theorem mint_id : ¬ N6 (WChain.pub [[MintedItems.mint H 9 77 1], [pf 1001 q0 1 [[MintedItems.mint H 9 77 1]] 1 1]]) := by kernel_run
-- the joined game can be won when the scheme is forgeable (the toy scheme is): no run, A's note spent
def oW : Out := ⟨c2, Y1, Y1, anchor P H c1.pub, anchor P H c1.pub, 6, [], A.full H 0 n30, A.full H 0 n30, 2, 2,
  (A.full H 0 n30, A.avk, A.β 0), [], 1002, q3, 1, [], 0, 0, 5, n5⟩
theorem legalW : oW.Legal P H S := by unfold Out.Legal Full.Of; decide +kernel
theorem winsW : oW.Wins P H S := .authority (by decide +kernel) (by simp [oW])
theorem wins_clean : Clean H (oW.calls P H S) := by kernel_run
end PrunedLedger.CheckInstances
