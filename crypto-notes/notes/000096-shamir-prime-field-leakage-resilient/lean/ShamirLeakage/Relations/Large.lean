import ShamirLeakage.Statements
import ShamirLeakage.Background.Spectrum
import ShamirLeakage.Relations.Count
import ShamirLeakage.Relations.Term

/-!
# A leakage can use few relations (Lemma 11.14)

A large term needs almost every function to correlate with its party's phase. Each function correlates with only a short
list of phases, and few relations take almost all their entries from short lists.
-/

namespace ShamirLeakage

open Finset Polynomial

/-- **Lemma 11.14(a).** A large relation takes almost all its phases from the functions' lists. -/
theorem Relation.IsLarge.card_unlisted_le {p : ℕ} [Fact p.Prime] {I : Finset (ZMod p)} {d k N A : ℕ} {C : ℝ}
    {R : Relation I d k} {ψ : ZMod p → ZMod p → ℂ} (large : R.IsLarge C ψ) (hC : C ≤ N) (hA : 7 * (N + 1) ≤ A)
    (hψ : ∀ z x, ‖ψ z x‖ ≤ 1) : #{z ∈ I | R.poly z ∉ largeSpectrum d (2⁻¹ ^ A) (ψ z)} ≤ k / 6 := by
  have cost := (Nat.mul_le_mul_right _ hA).trans (R.card_uncorrelated_le hψ ((half_pow_le_rpow hC k).trans large) A)
  have weak : #{z ∈ I | R.modulus.eval z ≠ 0 ∧ ‖corr (ψ z) (R.poly z)‖ < 2⁻¹ ^ A} ≤ k / 7 :=
    (Nat.le_div_iff_mul_le (by norm_num)).2 (Nat.le_of_mul_le_mul_left (c := N + 1) (by linarith) N.succ_pos)
  refine card_le_of_imp_or R.card_roots_le weak fun z _ => ?_
  simp only [mem_largeSpectrum, R.isPhase, true_and, not_le]
  tauto

/-- **Lemma 11.14(b),** as it is used. A party's list is the union of the lists of all its functions. -/
theorem few_large_relations : FewLargeRelations := by
  obtain ⟨a, h⟩ := ((lists_give_few fun d C => 2 ^ C * (2 * 4 ^ (7 * (C + 1))) + (d + 1)).and
    (.le fun d C => d * (2 * 4 ^ (7 * (C + 1))) ^ 2 ^ d)).exists_const
  refine ⟨a, fun d k C hd hC large p _ I config Ψ size bounded => ?_⟩
  obtain ⟨count, large⟩ := h d k C hd hC large
  have size (z) : #(Ψ z) ≤ 2 ^ ⌈C⌉₊ := by
    have := (size z).trans (Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil C))
    rw [Real.rpow_natCast] at this
    exact_mod_cast this
  let list z := (Ψ z).biUnion (largeSpectrum d (2⁻¹ ^ (7 * (⌈C⌉₊ + 1))))
  have short (z) : #(list z) ≤ 2 ^ ⌈C⌉₊ * (2 * 4 ^ (7 * (⌈C⌉₊ + 1))) :=
    (card_biUnion_le_card_mul _ _ _ fun φ hφ =>
      card_largeSpectrum_le (large.trans_lt config.lt_prime) (bounded z φ hφ)).trans (Nat.mul_le_mul_right _ (size z))
  have listed (R : Relation I d k) : (∃ ψ : ZMod p → ZMod p → ℂ, (∀ z, ψ z ∈ Ψ z) ∧ R.IsLarge C ψ) →
      #{z ∈ I | R.poly z ∉ list z} ≤ k / 4 := fun ⟨ψ, mem, large⟩ =>
    card_le_of_imp (large.card_unlisted_le (Nat.le_ceil C) le_rfl fun z => bounded z _ (mem z))
      fun z _ => mt fun listed => mem_biUnion.2 ⟨_, mem z, listed⟩
  obtain ⟨𝓡, all, card⟩ := (count p I config).relations (Nat.le_add_left _ _) list
    (fun z => Nat.le_add_right_of_le (short z)) _ listed
  exact ⟨𝓡, card, fun ψ mem => ⟨all.distinct, fun R large => all.complete R ⟨ψ, mem, large⟩⟩⟩

end ShamirLeakage
