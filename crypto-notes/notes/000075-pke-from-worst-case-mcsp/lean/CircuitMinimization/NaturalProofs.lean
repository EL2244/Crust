import CircuitMinimization.Learning
import CircuitMinimization.Statements

/-! # A refutation of the assumption would give natural proofs

Fix half of the variables, apply a solver for Gap-MCSP to what is left of the table, and negate its answer. -/

namespace CircuitMinimization
open Complexity Cryptography Filter Function

theorem natural_property_of_solver {m n : ℕ} {c : ℝ} (pos : 0 < c) (large : 20 ≤ m) (lower : 2 * m ≤ n) (upper : n ≤ 3 * m)
    (easy : ¬MinimizationIsHard m (3 * c * m) (1 / 8)) : NaturalPropertyExists n (c * n) := by
  obtain ⟨test, circuit, solves⟩ := not_not.1 easy
  obtain ⟨k, quarter, most⟩ : ∃ k, k * 4 ≤ m ∧ m < k * 4 + 4 := ⟨m / 4, by omega, by omega⟩
  have eighth : (m : ℝ) ≤ 8 * k := by exact_mod_cast (by omega : m ≤ 8 * k)
  have power {a : ℝ} {j : ℕ} (h : m * a ≤ j) : ⌊(2 ^ m : ℝ) ^ a⌋₊ ≤ 2 ^ j := by
    refine (Nat.floor_mono ?_).trans (Nat.floor_natCast _).le
    rw [← Real.rpow_natCast_mul zero_le_two, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two h
  have separates : Separates (fun x : Str m => x) test ⌊3 * c * m⌋₊ (2 ^ k) :=
    ⟨fun f => (solves f).1, fun f accepted =>
      ⟨f, (not_not.1 fun hard => F2.ne_one_iff.2 ((solves f).2 hard) accepted).mono (power (by linarith)), rfl⟩⟩
  have fewer : m ≤ n := by omega
  let part (x : Str m) : Str n := extend (Fin.castLE fewer) x 0
  have distinct : Injective part := fun x y same => funext fun i => by
    simpa only [part, (Fin.castLE_injective fewer).extend_apply] using congrFun same (i.castLE fewer)
  refine natural_property_of_test distinct (circuit.mono (power (j := m + k) (by push_cast; linarith)))
    (Nat.pow_lt_pow_right one_lt_two (by omega)) (fun f small => separates.1 (fun x => f (part x)) ?_) (separates.rarely_accepts ?_)
  · -- A restriction of a small circuit is small.
    have wider : (n : ℝ) ≤ 3 * m := by exact_mod_cast upper
    exact (small.mono (Nat.floor_mono (by linarith [mul_le_mul_of_nonneg_left wider pos.le]))).comp_proj (f := part)
      (.extend _ .id (.const 0))
  · -- The restricted table is much longer than the description of a circuit with 2^k gates.
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    refine le_trans ?_ (Nat.pow_le_pow_right two_pos quarter)
    have big : 32 ≤ 2 ^ k := Nat.pow_le_pow_right two_pos (i := 5) (by omega)
    have short : m ≤ 4 * 2 ^ k := by have := Nat.lt_two_pow_self (n := k); omega
    rw [pow_mul]
    generalize 2 ^ k = y at big short ⊢
    monomial_bound big

theorem refutation_gives_natural_proofs : RefutationGivesNaturalProofs := by
  refine ⟨fun easy c pos => frequently_atTop.2 fun N => ?_, fun easy c pos => ?_⟩
  · obtain ⟨m, large, solved⟩ := frequently_atTop.1 (easy (3 * c) (1 / 8) (by linarith) (by norm_num)) (N + 20)
    exact ⟨2 * m, by omega, natural_property_of_solver pos (by omega) le_rfl (by omega) solved⟩
  · obtain ⟨N, solved⟩ := eventually_atTop.1 (easy (3 * c) (1 / 8) (by linarith) (by norm_num))
    filter_upwards [eventually_ge_atTop (2 * N + 40)] with n large
    exact natural_property_of_solver (m := n / 2) pos (by omega) (by omega) (by omega) (solved _ (by omega))

end CircuitMinimization
