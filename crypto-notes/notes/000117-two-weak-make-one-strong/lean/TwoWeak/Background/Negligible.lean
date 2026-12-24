import TwoWeak.Definitions.Families
import Shared.Cryptography.Asymptotics

/-! # Inequalities up to a negligible term -/

noncomputable section
namespace TwoWeak
open Cryptography Filter Shared
variable {f g h δ : ℕ → ℝ} {k n : ℕ → ℕ}

/-- A function is negligible if it is eventually below the reciprocal of every polynomial. -/
theorem negligible_iff_forall_polyBounded :
    Negligible δ ↔ ∀ k, PolyBounded k → (∀ κ, 0 < k κ) → ∀ᶠ κ in atTop, |δ κ| ≤ 1 / k κ := by
  refine ⟨fun small k poly pos => ?_, fun small => negligible_def.2 fun c => ?_⟩
  · filter_upwards [(small.poly_mul poly).abs_le_inv_pow 0] with κ le
    rwa [pow_zero, div_one, abs_mul, Nat.abs_cast, ← le_div_iff₀' (Nat.cast_pos.2 (pos κ))] at le
  · filter_upwards [small (fun κ => κ ^ c + 1) (by fun_prop) fun _ => Nat.succ_pos _, eventually_gt_atTop 0] with κ le pos
    exact le.trans (one_div_le_one_div_of_le (by positivity) (by push_cast; linarith))

theorem atMostUpToNegligible_iff :
    f ≲ g ↔ ∀ k, PolyBounded k → (∀ κ, 0 < k κ) → ∀ᶠ κ in atTop, f κ ≤ g κ + 1 / k κ := by
  refine ⟨fun ⟨δ, small, le⟩ k poly pos => ?_, fun le => ⟨fun κ => max (f κ - g κ) 0, ?_, fun κ => ?_⟩⟩
  · filter_upwards [negligible_iff_forall_polyBounded.1 small k poly pos] with κ small
    linarith [le κ, le_abs_self (δ κ)]
  · refine negligible_iff_forall_polyBounded.2 fun k poly pos => (le k poly pos).mono fun κ le => ?_
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith) (by positivity)
  · linarith [le_max_left (f κ - g κ) 0]

namespace AtMostUpToNegligible

theorem of_eventually_le (le : ∀ᶠ κ in atTop, f κ ≤ g κ) : f ≲ g :=
  atMostUpToNegligible_iff.2 fun k _ _ => le.mono fun κ le => le.trans (le_add_of_nonneg_right (by positivity))

theorem of_le (le : ∀ κ, f κ ≤ g κ) : f ≲ g := of_eventually_le (.of_forall le)

protected theorem trans : f ≲ g → g ≲ h → f ≲ h
  | ⟨_, small, le⟩, ⟨_, small', le'⟩ => ⟨_, small.add small', fun κ => by linarith [le κ, le' κ]⟩

theorem of_eventually_le_add (small : Negligible δ) (le : ∀ᶠ κ in atTop, f κ ≤ g κ + δ κ) : f ≲ g :=
  (of_eventually_le le).trans ⟨δ, small, fun _ => le_rfl⟩

end AtMostUpToNegligible

namespace IsBlockLength

theorem eventually_ge (hn : IsBlockLength n) (c : ℕ) : ∀ᶠ κ in atTop, c ≤ n κ := by
  filter_upwards [hn.large 1, eventually_ge_atTop (2 ^ c)] with κ large le
  exact (Nat.pow_le_pow_iff_right Nat.one_lt_two).1 (le.trans (by simpa using large))

/-- Every negative power of the number of blocks is negligible. -/
theorem negligible_rpow (hn : IsBlockLength n) {γ : ℝ} (pos : 0 < γ) : Negligible fun κ => 1 / (2 ^ n κ : ℝ) ^ γ := by
  refine negligible_def.2 fun c => ?_
  obtain ⟨d, hd⟩ := exists_nat_ge (c / γ)
  filter_upwards [hn.large d, eventually_ge_atTop 1] with κ large one
  have one' : (1 : ℝ) ≤ κ := by exact_mod_cast one
  rw [abs_of_nonneg (by positivity)]
  refine one_div_le_one_div_of_le (by positivity) ?_
  calc (κ : ℝ) ^ c = (κ : ℝ) ^ (c : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (κ : ℝ) ^ (d * γ) := Real.rpow_le_rpow_of_exponent_le one' ((div_le_iff₀ pos).1 hd)
    _ = ((κ : ℝ) ^ d) ^ γ := by rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast large) pos.le

theorem negligible (hn : IsBlockLength n) : Negligible fun κ => 1 / 2 ^ n κ := by
  simpa only [Real.rpow_one] using hn.negligible_rpow one_pos

theorem negligible_sqrt (hn : IsBlockLength n) : Negligible fun κ => 1 / √(2 ^ n κ) := by
  simpa only [Real.sqrt_eq_rpow] using hn.negligible_rpow (γ := 1 / 2) (by norm_num)

end IsBlockLength

end TwoWeak
