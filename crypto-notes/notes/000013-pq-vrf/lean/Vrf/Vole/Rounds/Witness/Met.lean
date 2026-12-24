import Vrf.Vole.Rounds.Witness.Small
import Vrf.Vole.Rounds.Main
import Vrf.Vole.Sound.Witness.Real
/-! # The premises on rounds, at nine trees and 112 bits and at the small size -/
noncomputable section
namespace Vrf.Vole.Rounds.Witness
open Classical Common Gadget Shape Finset

abbrev form := Real.lean 136
abbrev shaped : Rel form.S.K form.S.Wit form.S.Pad := form.R
def lost : shaped.Doom (1 / 2 ^ 128) := shaped.flatDoom rfl _
/-- The chain of digests. -/
def digested : Chain shaped (Pt.Ans (R := shaped) (X := form.X)) form.X.Salt form.S.First := digests shaped form.X
/-- The end of a proof with the challenge 1. -/
def later : digested.Later := ⟨(), 0, (), nofun, 0, 1, ⟨0, by decide⟩⟩
theorem one_ne : (1 : form.S.Chal) ≠ 0 := fun e => one_ne_zero (congrFun e ⟨⟨0, 0⟩, by decide⟩)
/-- With digests, a false statement fails at each point, and each run on it with a nonzero challenge is lucky. The point 0 fails
the true statement 1, and the point 1 does not. -/
theorem unlucky_met : Function.Injective form.S.lift ∧ shaped.Graded (form.S.dm + 1) ∧ later.c ≠ 0 ∧
    (∃ s, (∀ m a, lost.False s m a) ∧ (∀ m c a x, lost.Fails s m c a x) ∧ ∀ g σ f q, digested.Lucky g s σ f q later {(later.c, q)} lost) ∧
    lost.Fails (1 : form.G.K) () () () 0 ∧ ¬ lost.Fails (1 : form.G.K) () () () 1 := by
  obtain ⟨s, hs⟩ := Real.exists_false (W := Fin 128 ⊕ Fin 712) (.inl 0)
  have f : lost.False s () () := fixed_dooms (S := form.S) (Real.flat _) (Real.say _) _ (Real.boolean _) s hs () () trivial
  refine ⟨Crt.exact_9_112.inj, Real.graded _, one_ne, ⟨s, fun _ _ => f, fun _ _ _ => f _, fun g σ f' q =>
    (unlucky _ _ _ _ _ _ _ g s σ f' q later _ lost {(later.c, q)} Crt.exact_9_112.inj (Real.graded _) rfl one_ne).2.2 f⟩, .inr ⟨(), ?_⟩, ?_⟩
  · show (0 : form.G.K) ^ 9 - 1 ≠ 0
    simp
  · rintro (⟨k, h⟩ | ⟨k, h⟩)
    · exact h (show (1 : form.G.K) ^ 2 - 1 = 0 by simp)
    · exact h (show (1 : form.G.K) ^ 9 - 1 = 0 by simp)
/-- Over the field with four elements, on a chain with fixed challenges and no hash, all premises of the case with no luck hold for
the honest run at the challenge 1. -/
theorem honest_met : let C := chain 1 1 1
    let π : C.Later := ⟨(), fun r => (1 : rel.Mat) r (.inl (.inl (.inr ()))), (), fun _ => (), 0, 1, (0 : Fin 1)⟩
    let P := Set.range fun c => (c, honest c)
    Function.Injective toy.lift ∧ rel.Graded (toy.dm + 1) ∧ (π.c, honest 1) ∈ P ∧ π.c ≠ 0 ∧ ¬ C.Lucky nofun () () () (honest 1) π P doom :=
  have one : (1 : toy.Chal) ≠ 0 := fun e => by simpa using congrFun e ⟨⟨0, 0⟩, trivial⟩
  have ⟨_, a, b, _⟩ := accepted 1 1 1 one
  ⟨inj, graded, a, one, b⟩
/-- With zero leaves and corrections 1, the points at the challenges 0 and 1 lie on a line whose slope is 0 on the head and 1 on the tail. -/
theorem slope_met : let pt c : Point form.S := (c, tags (corrected (rows 0 0 c) (1, 0) c) 0)
    let u : form.S.Tags := (up (Sum.elim 0 1) 0, 0)
    Function.Injective form.S.lift ∧ OnLine {pt 1, pt 0} u 0 ∧ (∀ k, u.1 (.inl k) ^ 2 = u.1 (.inl k)) ∧ ∃ p, (1 : form.S.Chal) p ≠ (0 : form.S.Chal) p := by
  intro pt u
  have r (c) : rows (S := form.S) 0 0 c = 0 := funext fun p => sum_eq_zero fun j _ => Prod.ext (funext fun k => by cases k <;> rfl) rfl
  have line (c) : (pt c).2.1 = form.S.lift c • u.1 + (0 : form.S.Tags).1 ∧
      ∀ k, (pt c).2.2 (.inl k) = form.S.lift c * u.2 (.inl k) + (0 : form.S.Tags).2 (.inl k) := by
    have a (p : {p : form.S.Pos // form.S.lead p.1}) : (corrected (S := form.S) 0 (1, 0) c p.1).1 = c p • Sum.elim (0 : Bits (Fin 128)) (1 : Bits (Fin 712)) := by
      simp only [corrected, dif_pos p.2, spot, join]; exact zero_add _
    have b (p) : (corrected (S := form.S) 0 (1, 0) c p).2 = 0 := by
      unfold corrected; split
      · rfl
      · exact (zero_add _).trans (smul_zero _)
    refine ⟨funext fun k => ?_, fun k => ?_⟩
    · rcases k with (k | k) | k
      · simp only [pt, u, tags, r, a, up]
        exact ((congrArg form.S.lift (funext fun p => mul_zero _)).trans form.S.lift.map_zero).trans (by simp)
      · simp [pt, u, tags, r, a, up]
      · exact k.elim
    · simp [pt, u, tags, r, b]
  refine ⟨Crt.exact_9_112.inj, ?_, fun k => ?_, Function.ne_iff.1 one_ne⟩
  · rintro _ (rfl | rfl) <;> exact line _
  · cases k <;> simp [u, up]
end Vrf.Vole.Rounds.Witness
