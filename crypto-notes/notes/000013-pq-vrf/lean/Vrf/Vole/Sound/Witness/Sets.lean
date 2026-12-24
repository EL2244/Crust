import Vrf.Vole.Sound.Figures
import Vrf.Vole.Gadget.Depths
/-! # Theorem 2 applies at each listed set -/
noncomputable section
namespace Vrf.Vole.Real
open Fintype

/-- The slim proof at the set (τ, b, bytes), for degree 9. -/
@[reducible] def leanOf (y : ℕ × ℕ × ℕ) : LeanForm :=
  { G := Crt.even y.1 y.2.1, Tail := Fin 712, Pad := Empty, Com := Bits (Fin (8 * y.2.2)), dm := 8, ln := 4,
    z := sizes (2 ^ (y.2.1 - 64) / 9) 64, co := .derived (), t := 1, Head := Fin 128, R := rel (.inl 0), sa := .hashed }
theorem at_sets : ∀ y ∈ Count.sets, (Crt.even y.1 y.2.1).Exact ∧ (leanOf y).SoundAt := fun y hy => by
  obtain ⟨a, b, c, d⟩ := Count.listed.2.2.1 y hy
  obtain ⟨x, e⟩ := Crt.depths.2 y.1 y.2.1 a b (by omega) d.le
  refine ⟨x, (theorem2 (leanOf y) y.2.1 ⟨card_gf, rfl, (@Nat.card_eq_fintype_card _ (_)).symm.trans e, (card_bits 256).ge, x.inj⟩
    (grinds _ _ (by omega) rfl rfl) (.inr room) (card_fin _) (graded _)).2 y hy ⟨rfl, card_bits _, fun i => ?_⟩⟩
  have := (Count.sets_small.2 y hy).2.1
  show Crt.depth y.1 y.2.1 i - 1 + 1 = Crt.depth y.1 y.2.1 i
  unfold Crt.depth; omega
end Vrf.Vole.Real
