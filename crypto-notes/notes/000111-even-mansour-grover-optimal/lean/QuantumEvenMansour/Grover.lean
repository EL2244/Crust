import QuantumEvenMansour.Statements
import QuantumEvenMansour.Grover.Attackers
import QuantumEvenMansour.Grover.Search
import QuantumEvenMansour.Grover.FalseKeys
import QuantumEvenMansour.Reductions

/-! # Grover's key search

This is the attack that the main theorem shows to be almost optimal. It asks for the ciphertext of 0, and searches for the
keys that agree with it. At least half of the time there are at most four of them, so that the search does not overshoot. -/

namespace QuantumEvenMansour
open Finset Matrix Shared.Quantum Grover
open Fintype (card)

/-- With `j` iterations, the search finds the key with probability at least (2j + 1)² / 8M. -/
theorem Grover.succeeds {n r q j : ℕ} {Key : Type} [Fintype Key] [Nonempty Key] (model : Model)
    {k : Key → Fin (r + 2) → Block n} (injective : Function.Injective (k · (Fin.last _)))
    (few : j * (2 * (r + 1)) + 1 ≤ q) (early : j = 0 ∨ 4 * (2 * j + 1) ^ 2 ≤ card Key) :
    ∃ A : Attacker n (r + 1) q Unit Key model, (2 * j + 1) ^ 2 / 8 / card Key ≤ keyRecovery k A := by
  classical
  obtain ⟨A, prob⟩ := exists_attacker (implements_search k j 0) isState_uniformKet (Nat.le_add_left 1 r) few model (false, 0)
  refine ⟨A, le_expect univ_nonempty fun K _ => ?_⟩
  simp only [prob]
  have keys : (0 : ℝ) < card Key := by exact_mod_cast Fintype.card_pos
  -- The squared amplitude of the key is at least this affine function of the fraction of marked keys.
  have affine (Marked : Key → Prop) (marked : Marked K) :
      ((2 * j + 1) / 2) ^ 2 / card Key * (1 - card Key / 4 * (unif Key).pr Marked) ≤
        ‖(search Marked j *ᵥ uniformKet Key) K‖ ^ 2 := by
    have nonneg := Law.pr_nonneg (unif Key) Marked
    by_cases rare : card Key / 4 * (unif Key).pr Marked ≤ 1
    · refine (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))).trans (amplitude_ge Marked marked ?_)
      obtain rfl | early := early
      · simpa using Law.pr_le_one _ _
      · have : (4 * (2 * j + 1) ^ 2 : ℝ) ≤ card Key := by exact_mod_cast early
        linarith [mul_le_mul_of_nonneg_right this nonneg]
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)).trans (sq_nonneg _)
  refine le_trans ?_ (expect_le_expect fun P _ => affine (fun K' => cipher (k K') P 0 = cipher (k K) P 0) rfl)
  rw [← mul_expect, expect_sub_distrib, Fintype.expect_const, ← mul_expect]
  grw [expect_agreeing_le injective K 0]
  exact le_of_eq (by field_simp; ring)

theorem grover_search : GroverSearch := by
  intro rounds positive
  obtain ⟨r, rfl⟩ : ∃ r, rounds = r + 1 := ⟨rounds - 1, by omega⟩
  refine ⟨1 / (8 * (8 * (r + 1)) ^ 2), by positivity, fun model n q Key _ _ k injective hq small => ?_⟩
  obtain ⟨j, below, above⟩ : ∃ j, 8 * (r + 1) * j < q ∧ q ≤ 8 * (r + 1) * (j + 1) :=
    ⟨(q - 1) / (8 * (r + 1)), by have := Nat.mul_div_le (q - 1) (8 * (r + 1)); omega,
      by have := Nat.lt_mul_div_succ (q - 1) (show 0 < 8 * (r + 1) by omega); omega⟩
  have early : j = 0 ∨ 4 * (2 * j + 1) ^ 2 ≤ card Key := by
    refine j.eq_zero_or_pos.imp_right fun _ => le_trans ?_ small
    have : 2 * (2 * j + 1) ≤ q := by nlinarith [Nat.zero_le (r * j)]
    exact le_of_eq_of_le (by ring) (Nat.pow_le_pow_left this 2)
  obtain ⟨A, success⟩ := Grover.succeeds (q := q) model (injective _) (by nlinarith [Nat.zero_le (r * j)]) early
  refine ⟨A, le_trans ?_ success⟩
  have : (q : ℝ) ≤ 8 * (r + 1) * (2 * j + 1) := by exact_mod_cast above.trans (Nat.mul_le_mul_left _ (by omega))
  calc _ ≤ 1 / (8 * (8 * (r + 1 : ℝ)) ^ 2) * ((8 * (r + 1) * (2 * j + 1)) ^ 2 / card Key) := by gcongr
    _ = _ := by field_simp

/-- On average at most two keys agree with the ciphertext, so a full search finds the key with probability at least 3/8. -/
theorem Grover.succeeds_often {n r q : ℕ} {Key : Type} [Fintype Key] [Nonempty Key] (model : Model)
    {k : Key → Fin (r + 2) → Block n} (injective : Function.Injective (k · (Fin.last _))) (many : 64 ≤ card Key)
    (enough : 2 * (r + 1 : ℕ) * √(card Key) ≤ q) : ∃ A : Attacker n (r + 1) q Unit Key model, 3 / 8 ≤ keyRecovery k A := by
  classical
  have keys : (0 : ℝ) < card Key := by exact_mod_cast Fintype.card_pos
  have root : 8 ≤ √(card Key) := Real.le_sqrt_of_sq_le (by exact_mod_cast many)
  obtain ⟨j, late, early⟩ : ∃ j : ℕ, 1.1 * √(card Key) ≤ 2 * j + 1 ∧ 2 * j + 1 ≤ 1.35 * √(card Key) :=
    ⟨⌈(1.1 * √(card Key) - 1) / 2⌉₊, by linarith [Nat.le_ceil ((1.1 * √(card Key) - 1) / 2)],
      by linarith [Nat.ceil_lt_add_one (show 0 ≤ (1.1 * √(card Key) - 1) / 2 by linarith)]⟩
  have few : j * (2 * (r + 1)) + 1 ≤ q := by
    have : (j * (2 * (r + 1)) + 1 : ℝ) ≤ q := by
      push_cast at enough
      nlinarith [mul_le_mul_of_nonneg_left early (show (0 : ℝ) ≤ r + 1 by positivity), (r.cast_nonneg : (0 : ℝ) ≤ r),
        mul_nonneg (r.cast_nonneg : (0 : ℝ) ≤ r) (Real.sqrt_nonneg (card Key))]
    exact_mod_cast this
  obtain ⟨A, prob⟩ := exists_attacker (implements_search k j 0) isState_uniformKet (Nat.le_add_left 1 r) few model (false, 0)
  refine ⟨A, le_expect univ_nonempty fun K _ => ?_⟩
  simp only [prob]
  -- With t marked keys, the probability of the key is at least 3 (3 − t) / 8.
  have affine (Marked : Key → Prop) (marked : Marked K) :
      3 / 8 * (3 - card Key * (unif Key).pr Marked) ≤ ‖(search Marked j *ᵥ uniformKet Key) K‖ ^ 2 := by
    have large := amplitude_large Marked marked many late early
    obtain ⟨t, pos, count⟩ : ∃ t : ℕ, 0 < t ∧ card Key * (unif Key).pr Marked = t :=
      ⟨#(univ.filter Marked), card_pos.2 ⟨K, mem_filter.2 ⟨mem_univ K, marked⟩⟩, by rw [pr_unif]; field_simp⟩
    rw [count] at large ⊢
    obtain rfl | rfl | three : t = 1 ∨ t = 2 ∨ 3 ≤ t := by omega
    · linarith [large (by norm_num) (by norm_num), Nat.cast_one (R := ℝ)]
    · have := large (by norm_num) (by norm_num)
      push_cast at this ⊢
      linarith
    · have : (3 : ℝ) ≤ t := by exact_mod_cast three
      exact le_trans (by linarith) (sq_nonneg _)
  refine le_trans ?_ (expect_le_expect fun P _ => affine (fun K' => cipher (k K') P 0 = cipher (k K) P 0) rfl)
  rw [← mul_expect, expect_sub_distrib, Fintype.expect_const, ← mul_expect]
  grw [expect_agreeing_le injective K 0]
  exact le_of_eq (by field_simp; ring)

theorem grover_breaks : GroverBreaks := by
  intro model n rounds q Key _ _ k positive injective many enough
  obtain ⟨r, rfl⟩ : ∃ r, rounds = r + 1 := ⟨rounds - 1, by omega⟩
  obtain ⟨A, success⟩ := Grover.succeeds_often model (injective _) many enough
  obtain ⟨B, real, ideal⟩ := Reduction.exists_checking k A
  have guess : (1 / card Key : ℝ) ≤ 1 / 64 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast many)
  exact ⟨fun h => by linarith [h A], fun h => by linarith [(abs_le.1 (h B)).2]⟩

end QuantumEvenMansour
