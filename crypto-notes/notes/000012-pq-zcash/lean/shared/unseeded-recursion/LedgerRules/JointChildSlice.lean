import Radius
import LedgerRules.ChildRowsAccept
import TowerProofs.IndexedChildCipher
import CellCircuit.RealBlake3World
/-! The joint slice of the two children: top 16 counter bits 0x332 or 0x333 (0x334 or 0x335). -/
namespace CompiledCircuits.MaskedVerifierText
open TowerField TowerProofs Classical Finset
open Leaf hiding Out
open TowerProofs.ChildLayoutSteps
open CompiledCircuits.HiddenVerifierText (Bd On Map cv outs)
open Rows (In Out)
def Slice (u lf : K) : Prop := lf = 0x1b00000040 ∧ rung(u.toNat / 562949953421312 = 0x199, (u.toNat / 281474976710656 = 0x334 ∨ u.toNat / 281474976710656 = 0x335))
/-- calls on the slice are read in B, all others are real BLAKE3 -/
def Hy (B : In × Out → Prop) : Calls := fun u lf k p q lo hi => if Slice u lf then B (⟨cv k, cT u, cv p, cv q⟩, ⟨cv lo, cv hi⟩) else RealLg u lf k p q lo hi
def RB (g : In × Out) : Prop := ∃ u k p q lo hi, RealLg u 0x1b00000040 k p q lo hi ∧ g = (⟨cv k, cT u, cv p, cv q⟩, ⟨cv lo, cv hi⟩)
def Tb (Lg : Calls) (T : Array RowChecker.Row) (cap : ℕ) (w : ℕ → K) : Prop := w 168 = 1#64 ∧ (∀ b < cap, BK Lg (RowChecker.blk w b)) ∧ ∀ r ∈ T, r.Holds w
/-- what StepK leaves is evidence for this step, under the real function -/
theorem real_hy {T cap w} (h : Tb RealLg T cap w) : Tb (Hy RB) T cap w := ⟨h.1, fun b c => ⟨fun x => ((h.2.1 b c).1 x).imp fun y z => ⟨by unfold Hy; split; exacts [⟨_, _, _, _, _, _, ‹Slice _ _›.1 ▸ z.1, rfl⟩, z.1], z.2⟩, (h.2.1 b c).2⟩, h.2.2⟩
/-- a log that is a function gives a compression function, real off the slice (for check_sound) -/
theorem hy_fun {B} (f : ∀ z y y', B (z, y) → B (z, y') → y = y') : ∃ c : Cf, (∀ u lf k p q lo hi, Hy B u lf k p q lo hi → c u lf k p q = (lo, hi)) ∧ ∀ u lf k p q, ¬ Slice u lf → RealLg u lf k p q (c u lf k p q).1 (c u lf k p q).2 := by
  have : Nonempty (Dg × Dg) := ⟨(Z, Z)⟩
  refine ⟨fun u lf k p q => epsilon fun y => Hy B u lf k p q y.1 y.2, fun u lf k p q lo hi h => ?_, fun u lf k p q n => (if_neg n).mp (epsilon_spec (p := fun y : Dg × Dg => Hy B u lf k p q y.1 y.2) ⟨(_, _), (if_neg n).mpr ⟨rfl, rfl⟩⟩)⟩
  have := epsilon_spec (p := fun y : Dg × Dg => Hy B u lf k p q y.1 y.2) ⟨(lo, hi), h⟩
  dsimp only; generalize epsilon (fun y : Dg × Dg => Hy B u lf k p q y.1 y.2) = y at this; obtain ⟨⟨⟩, ⟨⟩⟩ := y; cases lo; cases hi; unfold Hy at h this; split at h <;> simp only [*, if_true, if_false] at this
  exacts [by cases f _ _ _ h this; rfl, Prod.ext (this.1.trans h.1.symm) (this.2.trans h.2.symm)]
end CompiledCircuits.MaskedVerifierText
