import KeysThatCompose.Formulas.RunningTime.Positions
import KeysThatCompose.Solvable.Ends

/-! # The parties can draw their masks and their public block, and write the derivation down -/

namespace KeysThatCompose.Solvable
open Complexity Cryptography Logic

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Coded (G n)] {d : ℕ → ℕ}

theorem efficientGroups_prod (hG : PGroup enc G) : EfficientGroups fun n => G n × Key 5 where
  short := Protocol.short_iff_bounded.2 (by have := hG.bounded; ptime)
  mul := efficient_iff.2 (by simp only [Prod.mul_def]; ptime)
  inv := show Efficient fun n (g : G n × Key 5) => (g.1⁻¹, g.2⁻¹) from efficient_iff.2 (by ptime)

/-! ## The lines -/

section
variable {α : Type} {e : α → Tree} {Γ : α → Type} [∀ a, Coded (Γ a)] {i : α → ℕ}

theorem ptime_cycles (hi : PTime e i) : PTime e fun a => cycles (i a) := by
  unfold cycles
  ptime

variable [∀ a, Group (Γ a)]

theorem ptime_hidden {s : α → Key 5} (hΓ : PGroup e Γ) (hi : PTime e i) (hs : PTime e s) :
    PTime e fun a => Formula.lit (hidden (Γ a) (i a) (s a)) :=
  Formula.ptime_lit (hi.pair ((hΓ.one.pair (.const (1 : Key 5))).pair (hΓ.one.pair hs)))

theorem ptime_bothHidden {p : α → Key 5 × Key 5} (hΓ : PGroup e Γ) (hi : PTime e i) (hp : PTime e p) :
    PTime e fun a => bothHidden (Γ a) (i a) (p a) :=
  Formula.ptime_and (ptime_hidden hΓ hi hp.fst) (ptime_hidden hΓ hi hp.snd)

end

theorem polyTime_start (hG : PGroup enc G) : PolyTime fun n => bothHidden (G n) 0 (cycles 0) :=
  (ptime_bothHidden hG (.const _) (.const _)).polyTime

theorem polyTime_derivation (hG : PGroup enc G) (hd : PTime enc d) : PolyTime fun n => derivation (G n) (d n) :=
  PTime.polyTime (by unfold derivation descend; ptime [ptime_cycles, ptime_hidden, ptime_bothHidden])

/-! ## The random draws -/

variable [∀ n, Finite (G n)] (draw : DrawableMasks fun n => derivedSeries (G n))
include draw

/-- A uniform key is a mask from the top of the derived series. -/
theorem papprox_keys : PApprox enc fun n => unif (G n) :=
  ((Drawable.papprox draw).pull (fun n => (n, 0)) (PTime.self.pair (.const 0))).congr fun _ =>
    (law_derivedSeries_zero id).symm

theorem drawable_masks : DrawableMasks fun n => masks (G n) :=
  drawable_iff.2 <| ((Drawable.papprox draw).map (f := fun _ g => (g, (1 : Key 5))) (by ptime)).congr fun p =>
    law_masks p.2 id

theorem drawable_fiveBlocks {C : ∀ n, Cipher (G n)} {ν : ∀ n, Law (C n).Block} (hC : Cipher.IsEfficient C)
    (hν : Drawable ν) : Drawable fun n => fiveBlocks (ν n) := by
  have := hC.paction PTime.self
  have := hν.papprox
  have : PUniform enc G := ⟨inferInstance, inferInstance, papprox_keys draw⟩
  exact drawable_iff.2 (by unfold fiveBlocks randomEncryption; ptime [hC.ptime_join])

end KeysThatCompose.Solvable
