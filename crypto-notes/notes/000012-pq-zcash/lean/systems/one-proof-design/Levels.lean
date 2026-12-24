import FormatChecks
import LevelTable
/-! The tests of levels, evaluated in the kernel for the listed shapes. For a format, it remains to compare four fields with the list. -/
namespace OneProof
open TowerProofs ByteImages SlotProgramsModel ReferenceVerifier SliceQuantum
theorem shapes_pass : ∀ e ∈ shapes, e.X = 4 ∧ TL.lvB e.bare (.inl (e.c.headD Step.none), e.c.tail) = true := by decide +kernel
theorem masked_passes : let e := maskedShape; let q := TL.q0 e.bare; e.X = 4 ∧ e.lv.length = e.c.length ∧
    BotM e.bare q (e.lv.tail.headD ⟨0, 0, 0, 0, 0, 0, 0⟩) (e.lv.drop 2) (e.c.headD Step.none) (e.c.tail.headD Step.none) (e.c.drop 2) ∧ q.lk + lg q.nco ≤ 32 := by decide +kernel
/-- The certificates of the listed shape that a format has. -/
def listed (f : ReferenceVerifier.Fmt) : Option (List LvC) := (shapes.find? (·.fits f)).map (·.c)
theorem listed_ok {f c} (h : listed f = some c) : TL.lvB f (.inl (c.headD Step.none), c.tail) = true := by
  obtain ⟨e, a, rfl⟩ := Option.map_eq_some_iff.1 h
  exact Shape.plain (List.find?_some (p := fun x : Shape => x.fits f) a) (shapes_pass e (List.mem_of_find?_eq_some a)).2
variable {s : Step} {P : Prog}
/-- An unmasked step of a listed shape passes the test of levels. -/
theorem Step.levels_listed (h : listed (s.fmt P) = some s.lv) : s.levels P = true := listed_ok h
/-- So does the masked step. -/
theorem Step.levelsM_listed (h : maskedShape.fits (s.fmt P) = true) (c : s.lv = maskedShape.c) : s.levelsM P = true := by
  have l := (of_decide_eq_true h).2.2.2; have ⟨_, a, b, d⟩ := masked_passes
  refine decide_eq_true ?_; rw [Step.q1, Step.first, Step.second, TL.q0, l, c]; exact ⟨a, Shape.masked h b, d⟩
#print axioms Step.levels_listed
#print axioms Step.levelsM_listed
end OneProof
