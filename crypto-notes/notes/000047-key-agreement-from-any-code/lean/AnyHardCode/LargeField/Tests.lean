import AnyHardCode.Calculus.Hybrids
import AnyHardCode.LargeField.Solver.Colors
import AnyHardCode.LargeField.Staircase

/-! # Whoever reads the first line can split a color

**Lemma 9.3.** If no projector fits a coloring, then some sharing of 1 for the first line lies on the edges inside the
colors. So if Eve can read that line, she can read the alphabet of one of these edges. -/

set_option synthInstance.maxSize 1024

noncomputable section
namespace AnyHardCode.LargeField
open Complexity Finset Gate Marked

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Coded F] {n : ℕ}

/-- The test for an edge and a secret. It plants its input `y` at that edge, and simulates the rest of the session. -/
@[efficient] def plant (x : Code F n) (simulate : (stair x 0 0).Data → Law (List Word × F2)) (K : Finset (Edge F n))
    (j : Edge F n × F) (y : Code F n × Pair F n) : Law (List Word × F2) :=
  (hybrid (fun _ => (⊤ : Masking (Mask F n))) (chains (projectors x)) (fun e => (stage x 0 0, e.1)) (fun e => (stage x 0 0, e.2))
    K j.1 (stage y.1 0 0, y.2) j.2).bind simulate

variable {x : Code F n} {simulate : (stair x 0 0).Data → Law (List Word × F2)}

/-- **Section 2.2.** If no projector fits the colors, some combination of the equations inside them reads `1 = 0`. -/
theorem exists_chain_inside {color : Pair F n → ℕ} (unfit : ¬Fits x color) :
    ∃ c, (chains (projectors x)).Shares 1 c ∧ ∀ e, c e ≠ 0 → e ∈ inside color :=
  exists_chain (inside color) fun P shares => not_not.1 fun constant =>
    unfit ⟨P, shares_projectors.1 shares, fun γ δ eq => not_not.1 fun ne => constant ⟨(γ, δ), mem_inside.2 eq, ne⟩⟩

/-- **Lemma 9.3.** -/
theorem plant_splits {E : Eve} {ε : ℝ} (nonneg : 0 ≤ ε) (reads : 2 * Fintype.card (Edge F n) * ε <
    E.success (((stair x 0 0).write 1).bind simulate) - E.success (((stair x 0 0).write 0).bind simulate)) :
    Splits (plant x simulate) x E ε where
  invariant _ j g y := by
    have copy : (stage (g • y).1 0 0, (g • y).2) ∈ MulAction.orbit (⊤ : Masking (Mask F n)) (stage y.1 0 0, y.2) :=
      ⟨⟨g, Subgroup.mem_top g⟩, Prod.ext (smul_unmarked g y.1) rfl⟩
    rw [plant, plant, hybrid_copy (H := fun _ => (⊤ : Masking (Mask F n))) copy]
  gap color unfit := by
    obtain ⟨c, witness, support⟩ := exists_chain_inside unfit
    obtain ⟨e, mem, v, noticed⟩ := exists_noticed (H := fun _ => (⊤ : Masking (Mask F n)))
      (first := fun e : Edge F n => (stage x 0 0, e.1)) (second := fun e => (stage x 0 0, e.2)) witness support nonneg
      (fun μ => E.success (μ.bind simulate)) reads
    rcases le_abs.1 noticed with second | first
    · exact ⟨(e, v), e.1, e.2, mem_inside.1 mem, second⟩
    · exact ⟨(e, v), e.2, e.1, (mem_inside.1 mem).symm, first.trans_eq (neg_sub ..)⟩

end AnyHardCode.LargeField
