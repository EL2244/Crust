import TowerChecks.LevelTable
/-! The tests of levels for block and batch proofs, evaluated in the kernel for the listed shapes. For a format, it remains to compare four fields with the list. -/
namespace Kit
open TowerProofs ReferenceVerifier SliceQuantum
def noLevel : ReferenceVerifier.Lv := ⟨0, 0, 0, 0, 0, 0, 0⟩
def noCert : LvC := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, []⟩
/-- The test of levels in TopL.okB, with the certificates c. -/
def TopLevels (f : ReferenceVerifier.Fmt) (c : List LvC) : Prop := 2 ≤ f.lv.length ∧ BotM f (f.lv.getD 0 noLevel) (f.lv.getD 1 noLevel) (f.lv.drop 2) (c.headD noCert) (c.tail.headD noCert) c.tail.tail
instance (f c) : Decidable (TopLevels f c) := by unfold TopLevels; infer_instance
theorem tops_pass : topShapes.length = 7 ∧ ∀ e ∈ topShapes, 4 ≤ e.X ∧ TopLevels e.bare e.c := by decide +kernel
theorem batch_passes : 4 ≤ batchShape.X ∧ TL.lvB batchShape.bare (.inr batchFirst, batchShape.c) = true := by decide +kernel
theorem top_listed {e f} (m : e ∈ topShapes) (h : e.fits f = true) : TopLevels f e.c := by
  have l := (of_decide_eq_true h).2.2.2; have ⟨_, a, b⟩ := tops_pass.2 e m
  rw [TopLevels, l]; exact ⟨a, Shape.masked h b⟩
/-- This is the test as TopL.okB states it, for a block format with the listed certificates. -/
theorem top_test {e} {t : TopL} (m : e ∈ topShapes) (h : e.fits t.f = true) (c : e.c = t.p :: t.v :: t.s) :
    2 ≤ t.f.lv.length ∧ BotM t.f (t.q 0) (t.q 1) (t.f.lv.drop 2) t.p t.v t.s := by have := top_listed m h; rwa [c] at this
theorem batch_listed {f} (h : batchShape.fits f = true) : TL.lvB f (.inr batchFirst, batchShape.c) = true := Shape.free h batch_passes.2
#print axioms top_test
#print axioms batch_listed
end Kit
