import ThreeXors.ThreeObjects.MatrixAndFunction.ComposingLocalGenerators
import ThreeXors.ThreeObjects.MatrixAndFunction.SumOfIndependentCopies

/-! # Locality gives the matrix and the function

Theorem 17.2, without the width 2^(3z) in its part (b). Local generators of polynomial stretch and small constant
advantage give a pseudorandom lookup matrix and a shallow generalized weak PRF. This file chooses the numbers. The
generators are composed until the logarithm of the length has doubled up to e times, so the matrix has 2^O(e) lookups
and the function has depth O(e + 1). -/

open scoped Classical

noncomputable section
namespace Pke.LookupMatrices
open Pke.Split Pke.LocalGenerators Pke.WeakPrfs.Lin

/-- After r steps with at most 2^w lookups, the circuit for the pointers and function indices has size 2^O(n). -/
theorem size_of_composed_index_map_le {r w c n : ℕ} (hn : 4 ≤ n) (hr : r ≤ 2 ^ n) (hw : w ≤ n) :
    r * (2 ^ (c * (4 * n + 3)) + 2 ^ w * 2 ^ (3 * (4 * n + 3) + 2)) ≤ 2 ^ ((7 * c + 26) * n) :=
  calc _ ≤ 2 ^ (n + (7 * c * n + 24 * n + 1)) := mul_le_pow_add hr
        (add_le_pow_succ le_rfl (Nat.pow_le_pow_right two_pos (by nlinarith)) (pow_add ..).ge (by omega))
    _ ≤ _ := Nat.pow_le_pow_right two_pos (by rw [add_mul]; omega)

/-- A form of **Theorem 17.2.** Composing r = 2de generators stretches 2^z bits to 2^(4n + 3), and their advantages add
up to at most 1/4. Both the matrix and the function are sums of independent copies of this composition. -/
theorem locality_gives_matrix : LocalityGivesMatrix := by
  intro k d hd
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  -- One step adds D₀ + 1 to the depth, and multiplies the number of lookups by at most 2^β.
  obtain ⟨D₀, S₀, node⟩ := hasTower_eval_truth_table k
  obtain ⟨β, hβ⟩ : ∃ β, 2 ^ k + k + S₀ + 2 ≤ 2 ^ β := ⟨_, Nat.lt_two_pow_self.le⟩
  obtain ⟨x, hx⟩ : ∃ x, x = β * (2 * d) + 9 * (2 * d * (D₀ + 1)) + 4 * (2 * d) + 31 := ⟨_, rfl⟩
  refine ⟨x, by omega, fun e c => ?_⟩
  -- There are r steps, and x pays for their lookups, their depth and their advantages.
  obtain ⟨r, hr⟩ : ∃ r, r = 2 * d * e := ⟨_, rfl⟩
  have budget : x * e = β * r + 9 * (r * (D₀ + 1)) + 4 * r + 31 * e := by rw [hr, hx]; ring
  have one_more : x * (e + 1) = x * e + x := by ring
  refine ⟨7 * c + 26 + 101, 2 ^ (β * r) + β * r + (2 * (β * r) + 4) * (r * (D₀ + 1)) + r + 2 * β + 2 * d + 4,
    fun z hz n L hzn cover room generators => ?_⟩
  have lookups_pos := Nat.two_pow_pos (β * r)
  have start : z ≤ 4 * n + 3 := by omega
  have steps_le : r ≤ 2 ^ n := le_trans (by omega) Nat.lt_two_pow_self.le
  -- The composition reaches the full length, and has advantage 1/4 against size 2^S.
  obtain ⟨S, hS⟩ : ∃ S, S = 7 * L + (7 * c + 26) * n + 100 * n := ⟨_, rfl⟩
  have full : lenAt d (4 * n + 3) z r = 4 * n + 3 :=
    le_antisymm (lenAt_le start _) (hr ▸ (le_min cover le_rfl).trans (lenAt_double hd start (by omega) e))
  have advantage : r * (1 / (x * (e + 1) : ℕ) : ℝ) ≤ 1 / 4 := by
    rw [mul_one_div, div_le_div_iff₀ (Nat.cast_pos.2 (by omega)) four_pos]
    exact_mod_cast (by omega : r * 4 ≤ 1 * (x * (e + 1)))
  have distinguisher := calc 2 ^ S + r * (2 ^ (4 * n + 3) * (2 ^ β) ^ 2)
    _ ≤ 2 ^ (S + 1) :=
      add_le_pow_succ le_rfl le_rfl (mul_le_pow_add steps_le (mul_le_pow_add le_rfl (pow_mul ..).ge)) (by omega)
    _ ≤ 2 ^ (S + n + (7 * c + 120) * L) := pow (by omega)
    _ = 2 ^ ((7 * c + 26 + 101) * (L + n)) := by rw [hS]; ring
  have composed := compose_repeatedly node hβ start
    (fun u low high => (generators u low high).imp fun p generator =>
      generator.mono le_rfl le_rfl (pow (Nat.mul_le_mul_left c high)) le_rfl)
    r (2 ^ S) distinguisher
  rw [full, ← pow_mul] at composed
  obtain ⟨K, La, p, hK, hLa, composed⟩ :=
    (composed.mono le_rfl (size_of_composed_index_map_le (by omega) steps_le (by omega)) advantage)
      |>.hasComposedGenerator le_rfl
  -- Add up independent copies.
  have copies : L + 6 * n + 6 ≤ 2 ^ z := by rw [add_mul] at room; omega
  exact ⟨⟨K, hK.trans (pow (by omega)),
      lookup_matrix_of_composed composed (by omega) (by omega) (by omega) hzn (by omega) copies hS.ge⟩,
    r * (D₀ + 1) + 3, by omega,
      weak_prf_of_composed composed (by omega) (by omega) (by omega) (by omega) hzn copies hS.ge (by omega)⟩

end Pke.LookupMatrices
