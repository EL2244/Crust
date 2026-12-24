import Vrf.Vole.Proof.ExplainAlg
import Common.Tools.Mean
/-! # Draws and hidden entries determine each other -/
noncomputable section
namespace Vrf.Vole
open Classical Common Finset Gadget Shape
open scoped ENNReal
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type} (O : Ops R Z V)

theorem card_unseen_le (hS : S.Exact) : Fintype.card S.Unseen ≤ Fintype.card (S.Draws × S.Left) := by
  let y (X : S.Unseen) (m : S.Mask) : S.K := mask (fun p => (X.1 p.1.1).2.2 m p.1.2) (X.2.1 m)
  refine Fintype.card_le_of_injective (fun X => (((fun i => (X.1 i.1).2.1, fun m p => (X.1 p.1.1).2.2 m p.1.2), X.2.2,
    fun i => (X.1 i).1, fun r => y X (.inl (.inr r)), fun k => y X (.inl (.inl k)), fun a => y X (.inr a)),
    fun i => (X.1 i.1).2.1)) fun X X' e => ?_
  simp only [Prod.mk.injEq, funext_iff] at e
  obtain ⟨⟨⟨e1, e2⟩, e3, e4, e5, e6, e7⟩, e8⟩ := e
  have ey (m) : y X m = y X' m := by rcases m with (k | r) | a; exacts [e6 k, e5 r, e7 a]
  have em (m) := Prod.mk.inj (hS.onto.1 (a₁ := (_, _)) (a₂ := (_, _)) (ey m))
  refine Prod.ext (funext fun i => Prod.ext (e4 i) (Prod.ext (funext fun k => ?_) (funext₂ fun m t => ?_)))
    (Prod.ext (funext fun m => (em m).2) (funext₂ e3))
  · by_cases h : S.lead i; exacts [e1 ⟨i, h⟩ k, e8 ⟨i, h⟩ k]
  · by_cases h : S.lead i; exacts [congrFun (em m).1 ⟨⟨i, t⟩, h⟩, e2 m ⟨⟨i, t⟩, h⟩]

theorem explain_inj (g x w σ c s) (hS : S.Exact) :
    Function.Injective fun y : S.Draws × S.Left => Ops.explain x w c y.1 y.2 (val g (O.look x σ c s y.1)) := by
  rintro ⟨d, l⟩ ⟨d', l'⟩ e
  obtain ⟨h₁, c₁, h₂, hv⟩ := Ops.looks (O := O) g x σ c s d
  obtain ⟨h₁', c₁', h₂', hv'⟩ := Ops.looks (O := O) g x σ c s d'
  simp only at e
  generalize val g (O.look x σ c s d) = v at *
  generalize val g (O.look x σ c s d') = v' at *
  simp only [Ops.explain, Prod.mk.injEq, funext_iff] at e
  obtain ⟨e1, e2, e3⟩ := e
  have eh : d.2.2.1 = d'.2.2.1 := funext fun i => (e1 i).1
  have et : v.t = v'.t := by rw [hv.t, hv'.t, eh]
  simp only [et, Pi.add_apply, add_left_inj] at e1
  have ey : Ops.masks x w c d v = Ops.masks x w c d' v' := funext fun m => by
    rw [← Function.invFun_eq (hS.onto.2 (Ops.masks x w c d v m)), ← Function.invFun_eq (hS.onto.2 (Ops.masks x w c d' v' m))]
    refine congrArg₂ mask (funext fun p => ?_) (funext (e2 m))
    simpa [cutAt, join, p.2] using (e1 p.1.1).2.2 m p.1.2
  have ef : d.1 = d'.1 := Prod.ext (funext₂ fun i k => by simpa [i.2] using (e1 i.1).2.1 k) (funext₂ fun m p => by
    simpa [cutAt, join, p.2, ey] using (e1 p.1.1).2.2 m p.1.2)
  have el : l = l' := funext₂ fun i k => by simpa [i.2] using (e1 i.1).2.1 k
  have ez : v.z = v'.z := by rw [hv.z, hv'.z, hv.lab, hv'.lab, et, ef]
  have eg : d.2.1 = d'.2.1 := funext₂ fun e m => by simpa [ey, ez] using e3 e m
  have eq : v.q = v'.q := by rw [hv.q, hv'.q, et, ef, ez, eg]
  have ep : d.2.2.2.2.2 = d'.2.2.2.2.2 := by rw [← Ops.masks_pad x w c d v, ey]; rfl
  have eu : Ops.slope x w c d v = Ops.slope x w c d' v' := by rw [Ops.slope, ey, ep]; rfl
  obtain rfl : h₁ = h₁' := by rw [hv.first, hv'.first, et, ef, eg]
  obtain ⟨eM, rfl⟩ := Prod.mk.inj (hv.one.trans hv'.one.symm)
  have eα : d.2.2.2.1 = d'.2.2.2.1 := by rw [← Ops.masks_line x w c d v, ← Ops.masks_line x w c d' v', eu, eq, eM]
  obtain ⟨rfl, eL⟩ : h₂ = h₂' ∧ v.l = v'.l := Prod.mk.inj (by rw [hv.rounds, hv'.rounds, eα, ep, eM, eq])
  have ea : d.2.2.2.2.1 = d'.2.2.2.2.1 := funext fun k => by
    rw [← Ops.masks_high x w c d v, ← Ops.masks_high x w c d' v', eu, eq, eL, hv.chi, hv'.chi]
  exact Prod.ext (Prod.ext ef (Prod.ext eg (Prod.ext eh (Prod.ext eα (Prod.ext ea ep))))) el
theorem oneToOne : OneToOne := fun _ _ _ _ O g x w σ c s hS =>
  (Fintype.bijective_iff_injective_and_card _).2 ⟨explain_inj O g x w σ c s hS,
    le_antisymm (Fintype.card_le_of_injective _ (explain_inj O g x w σ c s hS)) (card_unseen_le hS)⟩
/-- The draws with the left-over coins, and the hidden entries. -/
def Ops.explainEquiv (g : (z : Z) → V z) (x : R.St × R.Say) (w : Bits S.Wit) (σ : O.Salt) (c : S.Chal) (s : S.Leaves S.Seed)
    (hS : S.Exact) : S.Draws × S.Left ≃ S.Unseen :=
  Equiv.ofBijective _ (oneToOne S R Z V O g x w σ c s hS)
theorem Ops.explainEquiv_apply (g x w σ c s) (hS : S.Exact) (y) :
    O.explainEquiv g x w σ c s hS y = Ops.explain x w c y.1 y.2 (val g (O.look x σ c s y.1)) := rfl
theorem mean_explain (g x w σ c s) (hS : S.Exact) (f : S.Unseen → ℝ≥0∞) : mean (unif S.Unseen) f =
    mean (unif S.Draws) fun d => mean (unif S.Left) fun l => f (Ops.explain x w c d l (val g (O.look x σ c s d))) := by
  rw [← mean_unif_congr (O.explainEquiv g x w σ c s hS), mean_unif_prod]; rfl
end Vrf.Vole
