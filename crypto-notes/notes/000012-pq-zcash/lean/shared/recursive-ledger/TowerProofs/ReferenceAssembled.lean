import TowerProofs.VerifierTermSafe
import TowerProofs.ReferenceFollows
import TowerProofs.SkipLayers
/-! Assembled: the term VQ of safeQ follows the reference instructions of the format. -/
namespace TowerProofs.ReferenceVerifier
variable {Msg Cell : Type} [Fintype Cell] (C : Cx Msg Cell) {f : Fmt} {P : SlotProgramsModel.Prog} {TB : T2 Q} {q r p s}
theorem runQ (h : Good f P TB q r p s) (t : Tabs f P TB C.tv) : ∃ o, C.Run (VQ C.c C.dK f P TB q r p s) f.ref (C.x, o) := by
  obtain ⟨a, b, c, d, e⟩ := premQ C h t
  refine Cx.run_vf h.lv.1 a b ?_ (e _)
  unfold layQ; split_ifs with l
  · exact Cx.plainG_tr l (c l)
  · rw [Fmt.layG, if_neg l]; exact Cx.skip_tr (d (by simpa using l))
/-- one global table function: tabN's tables below 11, else any multilinear family that has the lane's table at f.tab -/
theorem tabs_ex (F : ℕ → (ℕ → ℕ → Q) → Q) (m : ∀ t, F t ∈ ProgramTables.ML (Finset.range 8)) (n : ∀ t < 11, F t = SlotProgramsModel.tabN t) (k : F f.tab = fun x => SlotProgramsModel.tabP P x (SlotProgramsModel.inner P.view x)) :
    ∃ TB, Tabs f P TB fun t v => F t (WeightExact.vx v) := by
  obtain ⟨TB, h⟩ := ProgramTables.exists_tv (WeightExact.clms f 0) m
  have : ∀ x g y, (WeightExact.clms f 0).tens x g y = (WeightExact.clms f TB).tens x g y := fun x g => by
    induction g with
    | zero => exact fun _ => rfl
    | succ g ih => intro y; rw [Clms.tens, Clms.tens, ih]; rfl
  refine ⟨TB, fun t l _ => by rw [n t l], fun _ => by rw [k], fun t v l => (h t v l).trans ?_⟩
  unfold KL.tv; rw [funext (this _ 8)]; rfl
#print axioms runQ
#print axioms tabs_ex
end TowerProofs.ReferenceVerifier
