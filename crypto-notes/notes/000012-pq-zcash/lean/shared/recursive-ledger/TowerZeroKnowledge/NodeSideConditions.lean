import TowerProofs.MaskedFormat
import TowerProofs.MaskedSideConditions
import TowerZeroKnowledge.PadCensusTest
/-! Decidable side conditions for hiding of a masked node (format f, program P, pads D). Definitions only. -/
open Finset
namespace TowerProofs.ReferenceVerifier
open IndexMaps WeightExact Fmt
variable (f : Fmt) (P : SlotProgramsModel.Prog) (D : Pads)
def k1M : ℕ := klp f 0 + 2 * (9 + f.NT) + 33
def k2M : ℕ := klp f 0 + 2 * (9 + f.NT) + 34 + 2 * ∑ i ∈ range 8, f.gb (go i)
/-- the pad numbers of layers and claims phase, in the order of the words -/
def iM : List ℕ := PadCensus.tL ns (9 + f.NT) (klp f) 3 ++ (List.range' (k1M f) 1 ++ (List.range' (k1M f + 1) (2 * ∑ i ∈ range 8, f.gb (go i)) ++ (List.range' (k2M f) (f.fac.length + 2 + D.rl.length) ++ [])) ++ [])
/-- the mask block above the program and inside the code; at most 192 pads in the row P; the slot of ra rb = rc; residuals fit -/
def mzOK (k p0 : ℕ) : Prop := 4 * f.C + f.H + 5 ≤ f.nU ∧ 256 * (f.nU - 1) + 256 ≤ k ∧ 68 + 3 * f.sp + 2 * lg f.nu ≤ 192 ∧ p0 < 2 ^ f.sp ∧ D.rl.length + 12 ≤ 2 ^ D.gb
instance (k p0) : Decidable (mzOK f D k p0) := by unfold mzOK; infer_instance
/-- re-pad i is word nf + 2 + i, of earlier words -/
def rpOK : Prop := ∀ i : Fin D.rl.length, D.rl[i].1 = f.fac.length + 2 + i ∧ D.rl[i].2.1 < f.fac.length + 2 + i ∧ D.rl[i].2.2 < f.fac.length + 2 + i
instance : Decidable (rpOK f D) := by unfold rpOK; infer_instance
/-- the runs of values and factors, padded to powers of two, lie below nx -/
def runOK (nx : ℕ) : Prop := nx ≤ 2 ^ f.sp ∧ f.voff + 2 ^ lg f.clm.length ≤ nx ∧ ∀ q ∈ f.fac, q.2.1 + 2 ^ lg q.2.2 ≤ nx
instance (nx) : Decidable (runOK f nx) := by unfold runOK; infer_instance
/-- The test; z (free words, roles, products) and row are advice -/
def hzB (k s0 nx : ℕ) (z : (ℕ → Bool) × (ℕ → ℕ) × (ℕ → Option (ℕ × ℕ))) (row : ℕ → ℕ → ℕ) : List Bool :=
  [decide (mzOK f D k (brev f.sp s0) ∧ s0 < 2 ^ f.sp), decide (rpOK f D), D.rl.all fun t => MaskedSides.leaf f P D.lw D.lp row (k2M f + t.2.1) (k2M f + t.2.2), decide (runOK f nx),
   PadCensus.cenB P f.C f.H z.1 z.2.1 z.2.2 f.sp s0 nx ((iM f D).map D.lw)]
end TowerProofs.ReferenceVerifier
