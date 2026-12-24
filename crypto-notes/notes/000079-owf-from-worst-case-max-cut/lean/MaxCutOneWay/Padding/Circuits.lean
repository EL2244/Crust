import MaxCutOneWay.Padding.AllLengths
import Shared.Cryptography.Definitions.Pseudorandomness

/-!
# The padded function is one-way against circuits

A circuit for one of the lengths that belong to `N` is a circuit for `f N`, with some inputs set to zero and some
outputs left unused.
-/

noncomputable section
namespace MaxCutOneWay
open MerklePuzzles Cryptography Filter Exponential

variable {X Y : ℕ → Type} [∀ N, Written (X N)] [∀ N, Written (Y N)] [∀ N, Finite (X N)] [∀ N, Nonempty (X N)]
  [∀ N, AllBits (X N)] {f : ∀ N, X N → Y N} {ε : ℝ} {e : ℕ}

/-- Exponential security in terms of `N` is subexponential security in terms of the length. -/
theorem OneWayForCircuits.padded (secure : OneWayForCircuits f (exponential ε)) (pos : 0 < ε) (fit : FitIn X Y e) :
    Subexponentially fun n => OneWay (onAllLengths f e n) := by
  obtain ⟨δ, δ_pos, root⟩ := exists_power_eq_sqrt fit.pos
  refine ⟨δ, δ_pos, ?_⟩
  simp only [root]
  refine eventually_nthRoot (p := fun N n => OneWay (onAllLengths f e n) (2 ^ N.sqrt) (1 / (2 ^ N.sqrt : ℕ))) fit.pos ?_
  filter_upwards [secure, fit.inversion_eq f, small_two_pow_sqrt.grows.le ε pos]
    with N secure same small n belongs A circuit
  rw [scale_rpow] at small
  calc _ = inversion (f N) fun y => .pure (resize (X N) (A (resize (Str n) y))) := same n belongs fun y => .pure (A y)
    _ ≤ 1 / exponential ε N := (secure _ (inSize_resize circuit small)).le
    _ ≤ _ := one_div_le_one_div_of_le (Nat.cast_pos.2 (Nat.two_pow_pos _)) small

end MaxCutOneWay
