import LpnToLwe.OneWay.Compile
import Shared.Cryptography.Efficient
import Shared.LinearAlgebra.GrowthTactic

/-!
# The usual subexponentially hard one-way functions

A function that is computable in polynomial time has circuits of polynomial size, and a circuit is a program with
polynomially many registers and steps. So every large length is good.
-/

noncomputable section
namespace LpnToLwe
open Complexity Cryptography Filter Shared

/-- **Section 14.1.** The standard form of one-wayness implies the weak form of Definition 14.1. -/
theorem weakOneWay_of_exists : OneWayFunctionExists Subexponentially → WeakSubexponentialOneWay := by
  rintro ⟨m, f, computable, δ, hδ, hard⟩
  have length : PTime enc m := computable.length (x := fun _ => 0) (by ptime)
  obtain ⟨s, small, circuit⟩ := computable.polySize (by ptime) (.cube length)
  have short : PolyBounded m := polyBounded_of_pbound length.pbound
  obtain ⟨c, hc⟩ := polyBounded_iff_eventually.1
    (show PolyBounded fun ℓ => ℓ + (s ℓ + 2) + 1 + m ℓ * (s ℓ + 2 + 1) by fun_prop)
  refine ⟨δ / 2, c, by positivity, ?_⟩
  have size : ∀ᶠ ℓ : ℕ in atTop, 200 ≤ (ℓ : ℝ) ^ (δ / 2) ∧ (ℓ : ℝ) ^ (δ / 2) ≤ ⌊(ℓ : ℝ) ^ δ⌋₊ := by growth
  filter_upwards [hard, hc, size] with ℓ hard hc ⟨large, size⟩
  have bound {k : ℕ} (h : k ≤ ℓ ^ c) : k ≤ (ℓ : ℝ) ^ (c : ℝ) := by exact_mod_cast h
  have two : 2 ≤ 2 ^ ⌊(ℓ : ℝ) ^ δ⌋₊ := Nat.le_self_pow (Nat.cast_pos (α := ℝ) |>.1 (by linarith)).ne' 2
  refine ⟨ℓ, le_rfl, by omega, goodLength_of_oneWay (f := f ℓ) (S := s ℓ + 2) (τ := s ℓ + 2) (fun j => ?_)
    (fun A hA => (hard A (hA.mono (Nat.floor_le_of_le ?_))).trans (one_div_le_one_div_of_le two_pos (mod_cast two)))
    large (bound (by omega)) (bound (by simp only [len_fun, Fintype.card_fin, len_F2, mul_one]; omega))⟩
  · exact (Computes.ofCircuit (circuit ℓ)).mono (Set.range_subset_iff.2 fun r => ⟨r.1, rfl⟩) le_rfl le_rfl
      (Set.singleton_subset_iff.2 ⟨j, rfl⟩)
  · simpa using Real.rpow_le_rpow_of_exponent_le one_le_two size

end LpnToLwe
