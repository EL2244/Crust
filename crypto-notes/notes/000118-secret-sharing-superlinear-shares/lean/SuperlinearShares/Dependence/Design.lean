import Mathlib
import Shared.Probability.Basic
import Shared.Probability.Concentration.Hoeffding
import Shared.LinearAlgebra.Numerical

/-!
# Coalitions outnumber pairs

Lemma 10.9: there are exponentially many sets of a quarter of the blocks, any two of which overlap by at most half.
-/

namespace SuperlinearShares

open Finset Real

/-- A list, indexed by `M`, of sets of `d` blocks, any two of which overlap by at most half. -/
structure Design (T M : Type) [DecidableEq T] (d : ℕ) where
  blocks : M → Finset T
  card_blocks : ∀ k, #(blocks k) = d
  overlap : ∀ k k', k' ≠ k → 2 * #(blocks k ∩ blocks k') ≤ d

/-- A random word over four letters is far from each of fewer than `4 ^ ℓ` given words. -/
theorem exists_far_word {ℓ M : ℕ} (few : M < 4 ^ ℓ) (word : Fin M → Fin (12 * ℓ) → Fin 4) :
    ∃ x : Fin (12 * ℓ) → Fin 4, ∀ k, #{j | x j = word k j} ≤ 6 * ℓ := by
  have near (k : Fin M) :
      (((unif (Fin 4)).iid (Fin (12 * ℓ))).pr fun x => 6 * ℓ < #{j | x j = word k j}) ≤ (1 / 4) ^ ℓ := by
    have hoeffding := Law.hoeffding_count_upper (fun _ : Fin (12 * ℓ) => unif (Fin 4)) univ (fun j a => a = word k j)
      (p := 1 / 4) (ε := 1 / 4) (fun j _ => by simp [pr_unif_eq]) (by norm_num)
    simp only [card_univ, Fintype.card_fin] at hoeffding
    refine ((Law.pr_mono _ fun x h => ?_).trans hoeffding).trans ?_
    · have : ((6 * ℓ : ℕ) : ℝ) ≤ #{j | x j = word k j} := Nat.cast_le.2 h.le
      push_cast at this ⊢
      linarith
    · calc _ = exp (-(3 / 2)) ^ ℓ := by rw [← exp_nat_mul]; congr 1; push_cast; ring
        _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le (by numerical) ℓ
  obtain ⟨x, far⟩ := Law.exists_forall_not _ <| (sum_le_sum fun k _ => near k).trans_lt <| by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow, one_pow, mul_one_div,
      div_lt_one (by positivity)]
    exact_mod_cast few
  exact ⟨x, fun k => not_lt.1 (far k)⟩

/-- So a code with `4 ^ ℓ` words can be chosen greedily. -/
theorem exists_code {ℓ M : ℕ} (few : M ≤ 4 ^ ℓ) :
    ∃ word : Fin M → Fin (12 * ℓ) → Fin 4, ∀ k k', k' ≠ k → #{j | word k j = word k' j} ≤ 6 * ℓ := by
  induction M with
  | zero => exact ⟨Fin.elim0, fun k => k.elim0⟩
  | succ M ih =>
    obtain ⟨word, old⟩ := ih (by omega)
    obtain ⟨x, new⟩ := exists_far_word few word
    refine ⟨Fin.cons x word, fun k k' ne => ?_⟩
    cases k using Fin.cases <;> cases k' using Fin.cases
    · exact absurd rfl ne
    · exact new _
    · exact (congrArg card (filter_congr fun _ _ => eq_comm)).trans_le (new _)
    · exact old _ _ fun h => ne (congrArg _ h)

/-- **Lemma 10.9.** The graphs of the words of the code are the sets of blocks. -/
theorem exists_design (ℓ : ℕ) : Nonempty (Design (Fin (12 * ℓ) × Fin 4) (Fin (4 ^ ℓ)) (12 * ℓ)) := by
  obtain ⟨word, far⟩ := exists_code (le_refl (4 ^ ℓ))
  refine ⟨fun k => univ.image fun j => (j, word k j), fun k => ?_, fun k k' ne => ?_⟩
  · rw [card_image_of_injective _ fun _ _ h => congrArg Prod.fst h]
    simp
  · have sub : (univ.image fun j => (j, word k j)) ∩ (univ.image fun j => (j, word k' j)) ⊆
        ({j | word k j = word k' j} : Finset _).image fun j => (j, word k j) := by
      intro x
      simp only [mem_inter, mem_image, mem_filter, mem_univ, true_and]
      grind
    have := ((card_le_card sub).trans card_image_le).trans (far k k' ne)
    omega

end SuperlinearShares
