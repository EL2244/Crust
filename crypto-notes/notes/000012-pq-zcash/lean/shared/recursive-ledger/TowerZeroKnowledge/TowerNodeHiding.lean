import TowerZeroKnowledge.BuiltNodeHiding
import TowerZeroKnowledge.ByteJoinHiding
/-! The join: the image tests give hiding of every node of the tower, whose verifier TU.pM is VMX at the same format, program, tables, pads and levels. -/
namespace TowerProofs.ByteImages.MergeTowerImage.Im
open SlotProgramsModel SliceQuantum ReferenceVerifier ReferenceVerifier.WeightExact ReferenceVerifier.Fmt
open Rgs (dK0)
theorem hides {I : Im} {σ τ ρ : Type} {a : Ad σ} {f : ℕ → AdF} {aL : ℕ → AdL τ ρ} {pin ad} (o : I.ok a f aL pin = true) (z : I.hide a f ad = true) : hash I.m = pin ∧ ∃ t, I.Sound f t ∧ ∀ x, t.node x → let F := t.f x; let m := t.ms x
    t.pM x = mapRead cut38 (VMX (coin0 1024) dK0 (unK dK0) F (t.P x) (t.tb F) (t.pad x) (t.q x) (t.q1 x) (F.lv.drop 2) m.lm.1 m.lm.2.1 m.lm.2.2) ∧
    ∃ adv s0, ∀ ky, Hides (coin0 1024) dK0 (unK dK0 ky) SlotProgramsModel.fl (fun y => pubV F (words dK0 F y)) F (t.P x) (t.tb F) (t.pad x) (t.q x) m.lm.1 adv s0 := by
  obtain ⟨e, t, s, h⟩ := hide_all o z
  refine ⟨e, t, s, fun x n => ?_⟩
  obtain ⟨s0, z, ⟨c, d⟩, g, k, o, l, y, w⟩ := h x n
  exact ⟨by simp only [TU.pM, TU.cut, n, c, if_true], _, s0, fun ky => ReferenceVerifier.hides _ _ _ (g _) (by show 4096 ≤ 1 + 4 * 1024; omega)
    (fun m => by have := SlotProgramsModel.toQ_fl m []; rw [List.append_nil] at this; funext i; simp only [dK0, this]; simp [SlotProgramsModel.toQ]) d k o l y w⟩
#print axioms hides
end TowerProofs.ByteImages.MergeTowerImage.Im
