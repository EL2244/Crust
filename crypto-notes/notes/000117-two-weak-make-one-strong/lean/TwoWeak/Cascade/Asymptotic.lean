import TwoWeak.Cascade.Concrete
import TwoWeak.Circuits.Asymptotics
import Shared.Cryptography.Efficient

/-!
# Plain cascades against non-uniform distinguishers (Theorem 6.3)

For each polynomial `k`, Theorem 10.1 is applied with `ε + 1/k` for `ε` and with `k⁴` runs. The paper assumes that `1/(1 - ε)`
is polynomially bounded. That is not needed: wherever `ε` is within `2/k` of one, Tessaro's bound is within `4m²/k` of one, and
no advantage is larger than one.
-/

noncomputable section
namespace TwoWeak
open Cryptography Equiv Filter Shared

namespace Cascade

/-- The choice of parameters, at one block length. The advantage is `a`, and the negligible terms are `z` and `z'`. -/
theorem le_cascadeBound_add {m k : ℕ} {a ε z z' : ℝ} (some : 1 ≤ m) (pos : 0 < k) (range : ε ∈ Set.Icc 0 1) (le_one : a ≤ 1)
    (small : z ≤ 1 / k ^ 2) (small' : z' ≤ 1 / k)
    (bound : ε + 1 / k < 1 → a ≤ cascadeBound m (ε + 1 / k) + 2 / (1 - (ε + 1 / k)) * (1 / √((k ^ 2) ^ 2) + z) + z') :
    a ≤ cascadeBound m ε + (4 * m ^ 2 + 5) * (1 / k) := by
  have step : (0 : ℝ) < 1 / k := by positivity
  have slowly {ε' : ℝ} (le : ε ≤ ε') (le_one : ε' ≤ 1) (near : ε' - ε ≤ 2 * (1 / k)) :
      cascadeBound m ε' - cascadeBound m ε ≤ 2 * m ^ 2 * (2 * (1 / k)) :=
    (le_of_abs_le (abs_cascadeBound_sub_le some ⟨range.1.trans le, le_one⟩ range)).trans <| by
      rw [abs_of_nonneg (sub_nonneg.2 le)]
      gcongr
  rcases le_total (1 - ε) (2 * (1 / k)) with near | far
  · have top : cascadeBound m 1 = 1 := by simp [cascadeBound]
    linarith [slowly range.2 le_rfl near]
  · have room : 1 / k ≤ 1 - (ε + 1 / k) := by linarith
    have errors : 2 / (1 - (ε + 1 / k)) * (1 / √((k ^ 2) ^ 2) + z) ≤ 4 * (1 / k) := by
      rw [Real.sqrt_sq (by positivity), div_mul_eq_mul_div, div_le_iff₀ (step.trans_le room)]
      rw [← one_div_pow] at small ⊢
      linarith [mul_le_mul_of_nonneg_left room step.le]
    linarith [bound (by linarith), slowly (ε' := ε + 1 / k) (by linarith) (by linarith) (by linarith)]

end Cascade

open Cascade in
/-- **Theorem 6.3,** apart from the efficiency of the cascade. -/
theorem plain_cascade_secure {sides : Sides} {n m : ℕ → ℕ} {ε : ℕ → ℝ} {π : Family fun κ => Perm (Block (n κ))}
    (parameters : Parameters n m ε) (weak : π.IsPseudorandom (fun κ => permutationAccess sides (n κ)) .nonUniform ε)
    (p : ∀ κ, Perm (Block (n κ)) → ℝ) (efficient : IsEfficientTest (fun κ => permutationAccess sides (n κ)) .nonUniform p) :
    (π.product m).advantage (fun κ => permutationAccess sides (n κ)) p ≲ fun κ => cascadeBound (m κ) (ε κ) := by
  obtain ⟨s, s_poly, test⟩ := efficient
  have blocks := parameters.blockLength
  have n_poly : PolyBounded n := polyBounded_of_pbound blocks.polyTime.ptime.pbound
  have m_poly : PolyBounded m := polyBounded_of_pbound parameters.m_polyTime.ptime.pbound
  have unitary (κ : ℕ) := hasUnitaryOracles_permutationAccess sides (n κ)
  obtain ⟨c, δ, c_poly, δ_small, members⟩ :=
    weak.efficient.exists_isWord unitary fun _ => by cases sides <;> simp only [permutationAccess] <;> fun_prop
  -- To come within `1 / goal` of the bound, we take `k = (4m² + 5) · goal`.
  refine atMostUpToNegligible_iff.2 fun goal goal_poly goal_pos => ?_
  obtain ⟨k, k_poly, k_pos, enough⟩ : ∃ k, PolyBounded k ∧ (∀ κ, 0 < k κ) ∧ ∀ κ, (4 * m κ ^ 2 + 5) * (1 / k κ : ℝ) = 1 / goal κ :=
    ⟨fun κ => (4 * m κ ^ 2 + 5) * goal κ, by fun_prop, fun κ => Nat.mul_pos (by omega) (goal_pos κ), fun κ => by
      push_cast
      field_simp⟩
  have size : PolyBounded fun κ => reductionSize (n κ) (s κ + 1) (s κ + 1) (m κ) (c κ) ((k κ ^ 2) ^ 2) := by
    simp only [reductionSize]
    fun_prop
  filter_upwards [blocks.eventually_ge 3, blocks.large.eventually_gt (f := fun κ => 2 * (s κ + 1)) (by fun_prop),
    weak.eventually_pseudorandom (Q := fun κ => 2 * (k κ ^ 2) ^ 2 * (s κ + 1)) size (by fun_prop) k_poly k_pos,
    negligible_iff_forall_polyBounded.1 blocks.negligible_sqrt _ (k_poly.pow 2) fun κ => Nat.pow_pos (k_pos κ),
    negligible_iff_forall_polyBounded.1 (δ_small.poly_mul size) k k_poly k_pos] with κ large few pseudorandom small small'
  have range := (test κ).mem_Icc (unitary κ)
  rw [abs_mul, Nat.abs_cast] at small'
  rw [← enough, Family.advantage, law_prod_ofFn]
  refine le_cascadeBound_add (z := 1 / √(2 ^ n κ)) (parameters.m_pos κ) (k_pos κ) ⟨parameters.ε_nonneg κ, parameters.ε_le_one κ⟩
    ?_ (by simpa only [Nat.cast_pow] using le_of_abs_le small) small' fun lt_one => ?_
  · rw [Access.advantage, permutationAccess_mean]
    exact (close_one _ _).abs_ex_sub_le (fun g => (range g).1) fun g => (range g).2
  · simpa only [Nat.cast_pow, power] using advantage_cascade_le sides _ _ _ _ _ _ (fun _ => law (π.member κ)) _ _ _ large
      (s κ).succ_pos (s κ).succ_pos few (parameters.m_pos κ) (Nat.pow_pos (Nat.pow_pos (k_pos κ)))
      (add_nonneg (parameters.ε_nonneg κ) (by positivity)) lt_one (fun _ _ => members κ) (fun _ _ => pseudorandom)
      ((test κ).mono (s κ).le_succ (s κ).le_succ)

end TwoWeak
