import RandomWiring.Definitions.Basic
import Shared.Complexity.Circuit.Boolean
import Shared.Probability.Basic

/-!
# Picking the key from a list of candidates

Keys that agree on a few well-chosen plaintexts agree on almost all. So if one of several circuits finds the key, then a
single circuit finds an approximately equivalent key.
-/

namespace RandomWiring
open Complexity

variable {X : Type} [Bits X] [Faithful X] [Fintype X] [Nonempty X] (E : X → X → X)

/-- For some `2 n ^ 2` plaintexts, keys with the same ciphertexts on these are approximately equivalent. Random
plaintexts will do. -/
theorem exists_test_plaintexts (n_pos : 0 < len X) : ∃ xs : Fin (2 * len X ^ 2) → X,
    ∀ k' k, (∀ i, E k' (xs i) = E k (xs i)) → ApproxEquivalent E k' k := by
  have missed (p : X × X) : ((unif (Fin (2 * len X ^ 2) → X)).pr fun xs =>
      ¬ApproxEquivalent E p.1 p.2 ∧ ∀ i, E p.1 (xs i) = E p.2 (xs i)) ≤ Real.exp (-1) ^ (2 * len X) := by
    by_cases close : ApproxEquivalent E p.1 p.2
    · rw [Law.pr_eq_zero _ fun _ bad => bad.1 close]
      positivity
    have agree : ((unif X).pr fun x => E p.1 x = E p.2 x) ^ len X ≤ Real.exp (-1) := by
      rw [ApproxEquivalent, not_le, Law.pr_not] at close
      exact (pow_le_pow_left₀ (Law.pr_nonneg ..) (le_sub_comm.1 close.le) _).trans
        (Real.one_sub_div_pow_le_exp_neg (Nat.one_le_cast.2 n_pos))
    calc _ ≤ (unif (Fin (2 * len X ^ 2) → X)).pr fun xs => ∀ i, E p.1 (xs i) = E p.2 (xs i) :=
          Law.pr_mono _ fun _ bad => bad.2
      _ = (((unif X).pr fun x => E p.1 x = E p.2 x) ^ len X) ^ (2 * len X) := by
          rw [pr_unif_forall fun x => E p.1 x = E p.2 x, Fintype.card_fin]
          ring
      _ ≤ Real.exp (-1) ^ (2 * len X) := pow_le_pow_left₀ (pow_nonneg (Law.pr_nonneg ..) _) agree _
  have few : (Fintype.card (X × X) : ℝ) ≤ 2 ^ (2 * len X) := by
    rw [Fintype.card_prod, two_mul, pow_add]
    exact_mod_cast Nat.mul_le_mul (card_le_two_pow_len (α := X)) (card_le_two_pow_len (α := X))
  obtain ⟨xs, -, good⟩ := Law.exists_not_of_pr_lt_one _ <|
    calc _ ≤ Fintype.card (X × X) * Real.exp (-1) ^ (2 * len X) := Law.pr_exists_le_card_mul_const _ missed
      _ ≤ (2 * Real.exp (-1)) ^ (2 * len X) := by rw [mul_pow]; gcongr
      _ < 1 := pow_lt_one₀ (by positivity) (by linarith [Real.exp_neg_one_lt_half]) (by omega)
  exact ⟨xs, fun k' k same => by_contra fun far => good ⟨(k', k), far, same⟩⟩

/-- One circuit runs all the circuits `A i` and outputs the first key that has the right ciphertexts on the test
plaintexts. -/
theorem exists_selector {Z : ℕ} (n_pos : 0 < len X) (n_le : len X ^ 2 ≤ Z) (cipher_size : ∀ x, HasCirc (E · x) Z)
    {ι : Type} (candidates : Finset ι) (A : ι → (X → X) → X) (size : ∀ i, HasCirc (A i) Z) :
    ∃ B : (X → X) → X, HasCirc B (candidates.card * (11 * Z ^ 2)) ∧
      ∀ k, (∃ i ∈ candidates, A i (E k) = k) → ApproxEquivalent E (B (E k)) k := by
  classical
  obtain ⟨xs, tests⟩ := exists_test_plaintexts E n_pos
  induction candidates using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.arbitrary X, (IsProj.const _).hasCirc, by simp⟩
  | insert i candidates new ih =>
    obtain ⟨B, B_size, B_finds⟩ := ih
    have check := HasCirc.eqTest (g := fun (codebook : X → X) j => codebook (xs j))
      ((HasCirc.pi_const (f := fun k j => E k (xs j)) fun j => cipher_size (xs j)).comp (size i))
      (IsProj.hasCirc (s := 0) (by fun_prop))
    refine ⟨_, (check.ite (size i) B_size).mono ?_, fun k ⟨i', mem, right⟩ => ?_⟩
    · have n_le' : len X ≤ Z := (Nat.le_self_pow two_ne_zero _).trans n_le
      have := Nat.mul_le_mul n_le n_le'
      have := Nat.mul_le_mul_right Z n_le
      have := Nat.le_self_pow two_ne_zero Z
      rw [Finset.card_insert_of_notMem new, len_fun, Fintype.card_fin]
      nlinarith
    · by_cases passes : (fun j => E (A i (E k)) (xs j)) = fun j => E k (xs j)
      · simpa only [ite_eq_left passes, ite_true] using tests _ _ (congrFun passes)
      · simp only [ite_eq_right passes, zero_ne_one, ite_false]
        exact B_finds k ⟨i', (Finset.mem_insert.1 mem).resolve_left fun same => passes (by rw [← same, right]), right⟩

end RandomWiring
