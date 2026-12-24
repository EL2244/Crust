import OneKey.Known.Distinguishers
import OneKey.Statements

/-!
# Trying keys

Try `q / 2` keys on two plaintexts, and accept if one of them explains both ciphertexts.
-/

namespace OneKey
open Equiv Finset Known

theorem trying_keys_works : TryingKeysWorks := fun n r q hn hq few => by
  have N4 : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right two_pos hn
  obtain ⟨tried, -, size⟩ := exists_subset_card_eq (s := (univ : Finset (Block n))) (n := q / 2)
    (by rw [card_univ, Known.card_block]; omega)
  obtain ⟨texts, -, two⟩ := exists_subset_card_eq (s := (univ : Finset (Block n))) (n := 2)
    (by rw [card_univ, Known.card_block]; omega)
  have cheap (j : Block n × Block n) :
      Learnable (ι := Fin r) (fun _ => 1) fun E P => (E j.2, keyAlternating (fun _ => j.1) P j.2) :=
    ((Learnable.cipher j.2).pair (Learnable.encrypt j.2 (fun _ => j.1) id)).mono fun a => by cases a <;> simp
  refine le_trans ?_ (sub_le_Adv (tried ×ˢ texts) cheap (by rw [card_product, size, two]; omega)
    (fun E P => ∃ K ∈ tried, ∀ x ∈ texts, E x = keyAlternating (fun _ => K) P x) ?_
    fun P => Law.pr_exists_mem_le_card_mul _ tried fun K _ => pr_predictions_le texts Function.injective_id _)
  · have real (P : Fin r → Perm (Block n)) : (unif (Block n)).pr (· ∈ tried) ≤
        (repeatedKey n r).pr fun k => ∃ K ∈ tried, ∀ x ∈ texts, keyAlternating k P x = keyAlternating (fun _ => K) P x :=
      (unif (Block n)).pr_mono fun K hK => ⟨K, hK, fun _ _ => rfl⟩
    refine le_trans ?_ (sub_le_sub_right (Law.const_le_ex _ real) _)
    have luck : 3 * 2 ^ n ≤ ((2 ^ n).descFactorial 2 : ℝ) := by
      rw [Nat.descFactorial_succ, Nat.descFactorial_one]
      exact_mod_cast Nat.mul_le_mul_right (2 ^ n) (by omega : 3 ≤ 2 ^ n - 1)
    have third : (q : ℝ) ≤ 3 * #tried := by exact_mod_cast (by omega : q ≤ 3 * #tried)
    rw [pr_unif_mem, Known.card_block, two, Nat.cast_pow, Nat.cast_ofNat]
    calc (q / (5 * 2 ^ n) : ℝ) ≤ 10 / 3 * #tried / (5 * 2 ^ n) := by gcongr; linarith [q.cast_nonneg (α := ℝ)]
      _ = #tried / 2 ^ n - #tried * (1 / (3 * 2 ^ n)) := by ring
      _ ≤ _ := by gcongr
  · rintro E P E' P' same ⟨K, hK, explains⟩
    refine ⟨K, hK, fun x hx => ?_⟩
    obtain ⟨eq, eq'⟩ := Prod.mk.inj (same (K, x) (mem_product.2 ⟨hK, hx⟩))
    exact eq.trans ((explains x hx).trans eq'.symm)

end OneKey
