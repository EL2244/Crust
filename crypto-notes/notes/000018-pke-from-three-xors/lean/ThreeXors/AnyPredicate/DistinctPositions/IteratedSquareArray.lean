import ThreeXors.AnyPredicate.DistinctPositions.SearchAndDecision
import ThreeXors.AnyPredicate.DistinctPositions.SimulatingSamples
import ThreeXors.AnyPredicate.DistinctPositions.SquareArray

/-! # Iterating the square array

Noisy parities on distinct positions simulate longer noisy parities, still with noise of rate below 1/2, whose tuples
are uniform except that some are missing. Iterating the square array makes the missing fraction smaller than any
prescribed inverse polynomial in the key length (`iterated_square_array`).

The main theorem does not need this file. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace DistinctPositions
open Pke KeySearch Finset Classical NoisyPredicate
open AnyPredicate (Hyperedge)

theorem real_cast_le_two_pow {a x : ℕ} (h : a ≤ 2 ^ x) : (a : ℝ) ≤ 2 ^ x := by exact_mod_cast h

theorem two_pow_ratio_le_two_pow_ratio {a b c d : ℕ} (h : a + d ≤ c + b) : (2 : ℝ) ^ a / 2 ^ b ≤ 2 ^ c / 2 ^ d := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, ← pow_add]; exact pow_le_pow_right₀ one_le_two h

theorem two_pow_succ_ratio_eq_add (a b : ℕ) : (2 : ℝ) ^ (a + 1) / 2 ^ b = 2 ^ a / 2 ^ b + 2 ^ a / 2 ^ b := by
  rw [pow_succ]; ring

theorem cast_mul_le_two_pow_ratio {n a B : ℕ} (h : n ≤ 2 ^ a) : (n : ℝ) * (1 / 2 ^ B) ≤ 2 ^ a / 2 ^ B := by
  rw [mul_one_div]; exact div_le_div_of_nonneg_right (real_cast_le_two_pow h) (by positivity)

/-- If a ≤ 2^x and b ≤ 2^y, then their sum is at most 2^z for every z above x and y. -/
theorem add_le_larger_two_pow {a b x y z : ℕ} (h : a ≤ 2 ^ x) (h' : b ≤ 2 ^ y) (l : x + 1 ≤ z := by omega)
    (l' : y + 1 ≤ z := by omega) : a + b ≤ 2 ^ z := by
  have p := Nat.pow_le_pow_right two_pos l
  have q := Nat.pow_le_pow_right two_pos l'
  rw [pow_succ] at p q
  omega

theorem nonempty_distinctTuple {u k : ℕ} (h : k ≤ u) : Nonempty (DistinctTuple u k) := by
  have c : Fintype.card (V u) = 2 ^ u := by simp
  obtain ⟨e⟩ : Nonempty (Fin k ↪ V u) :=
    Function.Embedding.nonempty_of_card_le (by rw [c, Fintype.card_fin]; exact le_two_pow_of_le h)
  exact ⟨⟨e, e.injective⟩⟩

/-- After t rounds of the square array, the tuples are uniform in a set D that misses only a fraction 2^c /
2^(w (t + 1)), for keys of 2^w bits. Let B ≤ 2^b. To simulate 2^a such noisy parities takes 2^(a + b t + c) parities on
distinct positions, and the error is 2^-B times that number. -/
theorem iterated_square_array {K₀ : ℕ} {N₀ : Type} [Finite N₀] [Nonempty N₀] (ν₀ : N₀ → F2) (K0 : 0 < K₀)
    (lt : ((unif N₀).pr fun n => ν₀ n = 1) < 1 / 2) :
    ∀ t : ℕ, ∃ (K : ℕ) (N : Type) (_ : Finite N) (_ : Nonempty N) (ν : N → F2) (c : ℕ),
      0 < K ∧ ((unif N).pr fun n => ν n = 1) < 1 / 2 ∧
      ∀ (w : ℕ) [Nonempty (DistinctTuple w K₀)], ∃ (D : Hyperedge w K → Prop) (_ : Nonempty {a // D a}),
        ClosedUnderShift D ∧ ((unif (Hyperedge w K)).pr fun a => ¬D a) ≤ 2 ^ c / 2 ^ (w * (t + 1)) ∧
        ∀ (J : Type) [Fintype J] (a b B : ℕ), Fintype.card J ≤ 2 ^ a → B ≤ 2 ^ b →
          ∃ (I : Type) (_ : Fintype I), Fintype.card I ≤ 2 ^ (a + b * t + c) ∧
            Sim (noisyParitySampleIn (w := w) (K := K₀) Function.Injective ν₀) (noisyParitySampleIn D ν) I J
              (2 ^ (a + b * t + c * (w + 1))) (2 ^ (a + b * t + c) / 2 ^ B)
  | 0 => ⟨K₀, N₀, inferInstance, inferInstance, ν₀, 2 * K₀, K0, lt,
    fun w _ => ⟨Function.Injective, inferInstance, fun a c h => (injective_shifted_tuple_iff a c).2 h, by
      -- Before the first round, only the tuples with a repetition are missing.
      refine pr_repeated_position_le.trans ?_
      rw [zero_add, mul_one]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have : K₀ ^ 2 ≤ 2 ^ (2 * K₀) := by
        rw [_root_.sq, two_mul]; exact mul_le_two_pow_add (le_two_pow_of_le le_rfl) (le_two_pow_of_le le_rfl)
      exact_mod_cast this,
    fun J _ a b B hJ _ =>
      ⟨J, inferInstance, raise_exponent _ hJ, (Sim.of_card_le _ le_rfl).mono (Nat.zero_le _) (by positivity)⟩⟩⟩
  | t + 1 => by
    -- One more round squares the length K of the parity, and adds K noise bits.
    obtain ⟨K, N, _, _, ν, c, K1, l1, h⟩ := iterated_square_array ν₀ K0 lt t
    obtain ⟨q, hq⟩ : ∃ q, q = K * K + K + 1 := ⟨_, rfl⟩
    refine ⟨K * K, Fin K → N, inferInstance, inferInstance, fun n => ∑ a, ν (n a), 2 * c + 2 * K + 2 * q + 6,
      Nat.mul_pos K1 K1, lf_pile K N ν l1, fun w _ => ?_⟩
    obtain ⟨D, _, sh, bad, h⟩ := h w
    haveI := nonempty_rowsOrColumnsIn D
    refine ⟨RowsOrColumnsIn D, inferInstance, closedUnderShift_rowsOrColumnsIn sh,
      (pr_not_rowsOrColumnsIn_le sh).trans ?_, fun J _ a b B hJ hB => ?_⟩
    -- The missing fraction is squared, up to a factor K².
    · have k2 : (K : ℝ) ^ 2 ≤ (2 ^ K) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (real_cast_le_two_pow (le_two_pow_of_le le_rfl)) 2
      refine (mul_le_mul k2 (pow_le_pow_left₀ (Law.pr_nonneg _ _) bad 2) (sq_nonneg _) (by positivity)).trans ?_
      rw [div_pow, ← mul_div_assoc, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
      refine two_pow_ratio_le_two_pow_ratio ?_
      rw [Nat.mul_add w (t + 1), Nat.mul_add w t]
      omega
    -- Each new parity takes 2B trials of K old ones, and the old ones are simulated by induction.
    · have cj : Fintype.card (J × Fin (2 ^ 1 * B) × Fin K) ≤ 2 ^ (a + (1 + b + K)) := by
        rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        exact mul_le_two_pow_add hJ (mul_le_two_pow_add (mul_le_two_pow_add le_rfl hB) (le_two_pow_of_le le_rfl))
      obtain ⟨I, _, cI, S⟩ := h _ _ b B cj hB
      have n1 : len (Fin K → Hyperedge w K × F2) = K * (K * w + 1) := by simp
      have n2 : len (Hyperedge w (K * K) × F2) = K * K * w + 1 := by simp
      have e0 : q * (w + 1) = K * K * w + K * w + w + q := by rw [hq]; ring
      have R := Sim.of_rejection (J := J) (B := B) (τ := q * (w + 1)) (src := noisyParitySampleIn D ν)
        (mid := noisyParitySampleIn (RowsOrColumnsIn D) fun n : Fin K → N => ∑ a, ν (n a)) (squareTrial D)
        (fun _ => 0, 0) (by rw [n1, e0, Nat.mul_add, ← Nat.mul_assoc]; omega) (by rw [n2, e0]; omega)
        (squareTrial_is_parity D ν)
      -- Add up the sizes and the errors.
      have e1 : (2 * c + 2 * K + 2 * q + 6) * (w + 1) =
          2 * (c * (w + 1)) + 2 * (K * w) + 2 * K + 2 * (q * (w + 1)) + 6 * w + 5 + 1 := by ring
      have e2 : b * (t + 1) = b * t + b := Nat.mul_succ _ _
      rw [e1, e2]
      clear e0 e1 n1 n2
      refine ⟨I, inferInstance, raise_exponent _ cI, (S.trans R).mono (add_le_larger_two_pow
        (mul_le_two_pow_add hJ (mul_le_two_pow_add (mul_le_two_pow_add le_rfl hB) le_rfl)) le_rfl) ?_⟩
      exact (add_le_add (two_pow_ratio_le_two_pow_ratio (by omega))
        ((cast_mul_le_two_pow_ratio hJ).trans (two_pow_ratio_le_two_pow_ratio (by omega)))).trans
        (two_pow_succ_ratio_eq_add (a + (b * t + b) + (2 * c + 2 * K + 2 * q + 5)) B).ge

end DistinctPositions
