import ConcreteGap.HardFunction.Hardness
import ConcreteGap.Halves

/-!
# From the criterion to all large lengths

The seed and the addresses together have fewer than `400 √N` bits, a share of the input that only falls as `N` grows. So one
check of the criterion for 64 turns covers all lengths from `N₀` on.
-/

namespace ConcreteGap
open Complexity HardFunction

/-- The criterion `C` covers `G N` gates at the lengths `N ≥ N₀`. The number `u` is a lower bound on `√N / 3`, so that the string
is at least a share `1 - 6 / u` of the input. -/
def Criterion.Covers (C : Criterion) (Λ G : ℚ) (N₀ u : ℕ) : Prop :=
  C.Holds ∧ C.K = 64 ∧ 3 ^ 12 ≤ u ∧ 9 * u ^ 2 ≤ N₀ ∧ 0 ≤ Λ ∧ 0 ≤ G ∧ Λ / N₀ ≤ C.Λ * (1 - 6 / u) ∧ G ≤ C.S * (1 - 6 / u) ∧
    7 / u ≤ C.ε * (1 - 6 / u) ∧ ∀ j < 64, C.δ j = 0 ∧ 385 / u ≤ C.E j * (1 - 6 / u)

instance (C : Criterion) (Λ G : ℚ) (N₀ u : ℕ) : Decidable (C.Covers Λ G N₀ u) := by unfold Criterion.Covers; infer_instance

/-- A criterion that covers a range of lengths turns a random cut with the same constants into a lower bound. -/
theorem Criterion.Covers.hardOnAverage {C : Criterion} {Λ G : ℚ} {N₀ u : ℕ} (covers : C.Covers Λ G N₀ u) {c' Λ' G' : ℝ}
    (cuts : RandomCuts c' Λ') (same : c' = C.c ∧ Λ' = Λ ∧ G' = G) : HardOnAverage hardFunction G' N₀ := by
  obtain ⟨rfl, rfl, rfl⟩ := same
  obtain ⟨holds, turns, large, root, Λ0, G0, variance, gates, seed, entropy⟩ := covers
  intro N long S small A circuit
  simp only [hardFunction_eq, List.length_ofFn, bitsOf_ofFn]
  have lower := Nat.pow_log_le_self 9 (show N ≠ 0 by nlinarith)
  have upper := Nat.lt_pow_succ_log_self (show 1 < 9 by norm_num) N
  generalize Nat.log 9 N = h at lower upper
  have square : 9 ^ h = 3 ^ h * 3 ^ h := mul_pow 3 3 h
  have above : u < 3 ^ h := Nat.mul_self_lt_mul_self_iff.1 (by rw [Nat.pow_succ] at upper; nlinarith)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show 2 * (3 * 3 ^ h) ≤ N by nlinarith)
  rw [show 2 * (3 * 3 ^ h) + n - 6 * 3 ^ h = n by omega]
  have u0 : (531441 : ℝ) ≤ u := by exact_mod_cast large
  have above' : (u : ℝ) < 3 ^ h := by exact_mod_cast above
  have long' : (N₀ : ℝ) ≤ 2 * (3 * 3 ^ h) + n := by exact_mod_cast long
  have share : (3 ^ h : ℝ) ≤ (2 * (3 * 3 ^ h) + n) / u :=
    (le_div_iff₀ (by linarith)).2 (by exact_mod_cast (Nat.mul_le_mul_left _ above.le).trans (square ▸ lower))
  -- A share of the input is a slightly larger share of the string.
  have rescale {a c : ℚ} (a0 : 0 ≤ a) (le : a ≤ c * (1 - 6 / u)) : (a * (2 * (3 * 3 ^ h) + n) : ℝ) ≤ c * n := by
    replace le : (a : ℝ) ≤ c * (1 - 6 / u) := by simpa using Rat.cast_le (K := ℝ) |>.2 le
    have c0 : (0 : ℝ) ≤ c := nonneg_of_mul_nonneg_left (le_trans (by exact_mod_cast a0) le)
      (sub_pos.2 ((div_lt_one (by linarith)).2 (by linarith)))
    refine (mul_le_mul_of_nonneg_right le (by positivity)).trans ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left ?_ c0))
    rw [sub_mul, div_mul_comm]
    linarith
  have takes := C.smallCircuitsTakeTurns holds cuts (S := S) (ℓ := 2 * (3 * 3 ^ h)) (q := n) ?_ ?_ ?_
  · refine pr_chainBit_le (k := 63) ((Nat.pow_lt_pow_iff_right (by norm_num)).1 (large.trans_lt above))
      ((Nat.le_add_left _ _).trans_lt upper) le_rfl (by rwa [turns] at takes)
      (fun j lt => ⟨by simp [(entropy j lt).1], ?_⟩) circuit
    refine le_trans ?_ (rescale (by positivity) (entropy j lt).2)
    push_cast
    rw [div_mul_comm]
    linarith
  · refine le_trans ?_ (rescale (by positivity) variance)
    have pos : (0 : ℝ) < N₀ := by exact_mod_cast (show 0 < N₀ by nlinarith)
    push_cast
    rw [div_mul_comm]
    exact le_mul_of_one_le_left (by exact_mod_cast Λ0) ((one_le_div pos).2 long')
  · exact le_trans (by simpa using small) (rescale G0 gates)
  · refine le_trans ?_ (rescale (by positivity) seed)
    push_cast
    rw [div_mul_comm]
    linarith

end ConcreteGap
