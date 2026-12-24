import ThreeXors.AnyPredicate.DistinctPositions.ListOfCandidates
import ThreeXors.AnyPredicate.DistinctPositions.SelectingFromList
import ThreeXors.AnyPredicate.DistinctPositions.SimulatingNoisyParities

/-! # The reduction at one key length, with distinct positions

Every randomized predicate with non-constant mean has a noisy parity such that, at each large power-of-two length,
nearly certain key recovery for the parity with independent positions gives key recovery for the predicate with distinct
positions (`parity_hides_key_of_distinct`). The reduction simulates parities on each block, lists candidate keys and
selects one.

The main theorem does not need this file. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace DistinctPositions
open Pke KeySearch Finset Classical NoisyPredicate
open AnyPredicate (Hyperedge)

/-- Suppose that circuits that see 2^(w + ⌊w/d⌋) samples of P with distinct positions miss a key of n = 2^(w + k) bits
with probability at least n^-e. Then some noisy parity with independent positions hides a key of 2^w bits, in the weak
sense that `HiddenKeyGivesSums` needs with 2d in place of d. -/
theorem parity_hides_key_of_distinct {k : ℕ} {T : Type} [Finite T] [Nonempty T] (P : V k → T → F2) (rd : Reads P)
    {d : ℕ} (hd : 0 < d) (e : ℕ) :
    ∃ (K : ℕ) (N : Type) (_ : Finite N) (_ : Nonempty N) (ν : N → F2) (C w₀ : ℕ),
      0 < K ∧ ((unif N).pr fun n => ν n = 1) < 1 / 2 ∧
      ∀ w ≥ w₀, ∀ i, ∀ [Nonempty (DistinctTuple (w + k) k)],
        KeyHardToFindDistinct P (w + k) (2 ^ (w + w / d)) (2 ^ (i + C * w)) (1 - 1 / 2 ^ ((w + k) * e)) →
        KeyHardToFind (par K ν) w (2 ^ (w + w / (2 * d))) (2 ^ i) (1 - 1 / 2 ^ 2 ^ (w / (20 * (2 * d) * (K + 1)))) := by
  obtain ⟨c', pk⟩ := key_is_selected_distinct
  -- The parity comes from 2e + 3 rounds of the square array.
  obtain ⟨K, N, _, _, ν, c, K1, l1, sim⟩ := distinct_samples_simulate_parities P rd (2 * e + 3)
  -- There are R blocks. Take w so large that v = ⌊w/D⌋ exceeds all the constants, and 2^v is far above w.
  obtain ⟨R, hR⟩ : ∃ R, R = 2 ^ k := ⟨_, rfl⟩
  obtain ⟨Z, z1, z2, z3, z4⟩ : ∃ Z, c + 1 ≤ Z ∧ 16 * Nat.card T ^ 4 ≤ Z ∧ k * k + 4 * k + 4 ≤ Z ∧
      4 * R + 2 * e + 3 ≤ Z :=
    (show ∀ a b c d : ℕ, ∃ Z, a ≤ Z ∧ b ≤ Z ∧ c ≤ Z ∧ d ≤ Z from
      fun a b c d => ⟨a + b + c + d, by omega, by omega, by omega, by omega⟩) _ _ _ _
  obtain ⟨D, hD⟩ : ∃ D, D = 20 * (2 * d) * (K + 1) * (2 * e + 5 + k) := ⟨_, rfl⟩
  have D0 : 0 < D := hD ▸ Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  refine ⟨K, N, inferInstance, inferInstance, ν, 4 * R + 3 * c + c' * (4 * R) + c' + 5,
    D * (600 + Z * (2 * D) ^ 6) + Z * D, K1, l1, fun w hw i _ fd => ?_⟩
  have rm := FewSamples.sixth_power_le_two_pow (u := w) (d := D) (C := Z) D0 (le_trans (Nat.le_add_right _ _) hw)
  have Zv : Z ≤ w / D := (Nat.le_div_iff_mul_le D0).2 (le_trans (Nat.le_add_left _ _) hw)
  clear hw
  replace rm : Z * w ≤ 2 ^ (w / D) := le_trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)) rm
  -- Compare v with the other exponents.
  have v1 : w / D * (2 * e + 5 + k) ≤ w / (20 * (2 * d) * (K + 1)) := by
    rw [hD, ← Nat.div_div_eq_div_mul]; exact Nat.div_mul_le_self _ _
  have v2 : w / (20 * (2 * d) * (K + 1)) ≤ w / (2 * d) :=
    Nat.div_le_div_left (le_trans (by omega) (Nat.le_mul_of_pos_right (20 * (2 * d)) (Nat.succ_pos K))) (by omega)
  have v3 : 2 * (w / (2 * d)) ≤ w / d :=
    (Nat.le_div_iff_mul_le hd).2 (le_of_eq_of_le (by ring) (Nat.div_mul_le_self w (2 * d)))
  have v4 : w / d ≤ w := Nat.div_le_self _ _
  clear hD D0
  generalize w / D = v at *
  generalize w / (20 * (2 * d) * (K + 1)) = v' at *
  generalize w / (2 * d) = a at *
  generalize w / d = a' at *
  have kR : k < R := hR ▸ Nat.lt_two_pow_self
  have e1 : v * (2 * e + 5 + k) = 2 * (v * e) + 5 * v + v * k := by ring
  have e2 : v * (2 * e + 3 + 1) = 2 * (v * e) + 4 * v := by ring
  have e3 : w * (2 * e + 3 + 1) = 2 * (w * e) + 4 * w := by ring
  have e4 : (4 * R + 2 * e + 3) * w = 4 * (R * w) + 2 * (w * e) + 3 * w := by ring
  have rm' := (Nat.mul_le_mul_right w z4).trans rm
  rw [e1] at v1
  rw [e4] at rm'
  have kw : k + 4 ≤ w := by omega
  have Rw : w ≤ R * w := Nat.le_mul_of_pos_left _ (by omega)
  have Rw2 : R * 2 ≤ R * w := Nat.mul_le_mul_left _ (by omega)
  have ue : (w + k) * e ≤ 2 * (w * e) := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  -- The simulation will have error 2^-y and take 2^z samples, with balanced sets of density 2^-v.
  obtain ⟨y, hy⟩ : ∃ y, y = 2 * (w * e) + w := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = w + a + (2 * (v * e) + 4 * v) + v * k + c := ⟨_, rfl⟩
  obtain ⟨J, _, H, cJ, dn, bad⟩ := balSt w v (by omega)
  obtain ⟨φ⟩ : Nonempty (V (w + k) ≃ V k × V w) := ⟨Fintype.equivOfCardEq (by simp [pow_add, mul_comm])⟩
  -- If the key of the parity could be found, there would be a list decoder for the whole key.
  by_contra nf
  have ls := list_from_simulated_parities φ H (by positivity) dn bad
    (fun p => sim (w + k) w (w + a) v (z + y) v y z φ (fun γ => H (p.1 γ)) p.2 (by omega) (by omega) (by omega)
      (by rw [e2]; omega) le_rfl (by rw [e3]; omega) fun γ => dn _) nf
  -- Its list has polynomial length, since the number of blocks is constant.
  have ck : Fintype.card (V k) = R := by rw [hR]; simp
  have c1 : Fintype.card (V k → J) ≤ 2 ^ (3 * (R * w) + R) := by
    rw [Fintype.card_fun, ck]
    exact (Nat.pow_le_pow_left cJ R).trans (le_of_eq (by rw [← pow_mul]; congr 1; ring))
  have c2 : Fintype.card ((V k → J) × (V k → F2)) ≤ 2 ^ (4 * (R * w)) := by
    have : Fintype.card (V k → F2) = 2 ^ R := by rw [hR]; simp
    rw [Fintype.card_prod, this]; exact raise_exponent _ (mul_le_two_pow_add c1 le_rfl)
  have c3 : Fintype.card ((V k → J) × V k) ≤ 2 ^ (4 * (R * w)) := by
    rw [Fintype.card_prod, ck]; exact raise_exponent _ (mul_le_two_pow_add c1 (le_two_pow_of_le le_rfl))
  -- So the list decoder and the selection have polynomial size.
  have sz : Fintype.card ((V k → J) × (V k → F2)) * (2 ^ (w + k) * 1) +
      Fintype.card ((V k → J) × V k) * (2 ^ i + 2 ^ (z + c * (w + k + 1))) +
      2 ^ (c' * (4 * (R * w)) + c') ≤ 2 ^ (i + (4 * R + 3 * c + c' * (4 * R) + c' + 5) * w) := by
    have f1 : (4 * R + 3 * c + c' * (4 * R) + c' + 5) * w =
        4 * (R * w) + c * (3 * w) + c' * (4 * (R * w)) + c' * w + 5 * w := by ring
    have f2 : c * (w + k + 1) ≤ c * (3 * w) := Nat.mul_le_mul_left _ (by omega)
    have f3 : c' ≤ c' * w := Nat.le_mul_of_pos_right _ (by omega)
    have f4 : z ≤ 2 * w := by omega
    rw [f1, mul_one]
    clear f1 hz hy c1 ck ls ue rm rm' e1 e2 e3 e4 v1 v2 v3 v4 z1 z2 z3 z4 Zv
    exact add_le_larger_two_pow (add_le_larger_two_pow (z := i + 4 * (R * w) + c * (3 * w) + 2 * w + 2)
      (mul_le_two_pow_add c2 le_rfl)
      (mul_le_two_pow_add c3 (add_le_larger_two_pow (z := i + c * (3 * w) + 2 * w + 1) le_rfl le_rfl))) le_rfl
  -- Select the key from the list.
  have g1 : (k + v + 1 + 3) * k = k * k + v * k + 4 * k := by ring
  have g2 : (k + v + 1 + 1) * k = k * k + v * k + 2 * k := by ring
  have fin := pk (w + k) k (k + v + 1) (4 * (R * w) + y) (2 ^ z) (2 ^ (w + a'))
    (2 ^ z) _ (4 * (R * w)) T _ P _ _ rd (by rw [g1]; omega) (by omega) (by omega)
    (Nat.pow_le_pow_right two_pos (by omega)) c2 (add_le_larger_two_pow le_rfl le_rfl) (by
      rw [g2]; exact raise_exponent _
        (mul_le_two_pow_add (mul_le_two_pow_add (le_two_pow_of_le (z2.trans Zv)) le_rfl) (show _ ≤ 2 ^ v by omega))) ls
        fun A hA => fd A (hA.mono sz)
  -- The errors add up to at most half of n^-e, so the key is found too often.
  have vv : 2 ^ v ≤ 2 ^ v' := Nat.pow_le_pow_right two_pos (by omega)
  have t1 := two_pow_ratio_le_two_pow_ratio (a := 1) (b := 2 ^ v) (c := 0) (d := y) (by omega)
  have t2 := two_pow_ratio_le_two_pow_ratio (a := 0) (b := 2 ^ v') (c := 0) (d := y) (by omega)
  have t3 := two_pow_ratio_le_two_pow_ratio (a := 4 * (R * w)) (b := 4 * (R * w) + y) (c := k) (d := y) (by omega)
  have t4 := two_pow_ratio_le_two_pow_ratio (a := k + 3) (b := y) (c := 0) (d := (w + k) * e) (by omega)
  rw [pow_zero] at t1 t2 t4
  rw [pow_one] at t1
  have t5 : (2 : ℝ) ^ (k + 3) / 2 ^ y = 8 * (2 ^ k / 2 ^ y) := by rw [pow_add]; ring
  have t6 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add t1 (le_refl (1 / 2 ^ y))) t2)
    (show (0 : ℝ) ≤ 2 ^ k by positivity)
  have t7 : (2 : ℝ) ^ k * (1 / 2 ^ y + 1 / 2 ^ y + 1 / 2 ^ y) = 3 * (2 ^ k / 2 ^ y) := by ring
  have t8 : (0 : ℝ) < 2 ^ k / 2 ^ y := by positivity
  linarith

end DistinctPositions
