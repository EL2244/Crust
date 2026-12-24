import BraidConjugacy.LowerBound.Markings
import BraidConjugacy.LowerBound.Primes
import BraidConjugacy.Braids.Presentation
import BraidConjugacy.Statements

/-!
# Pairs of braids with only long conjugators

This is Proposition 6.2. We choose primes with a large product, and take the marking that is hardest to reach.
-/

noncomputable section

namespace BraidConjugacy

open Finset

/-- A set of odd primes, listed in increasing order. -/
theorem exists_oddPrimes {S : Finset ℕ} (h : ∀ p ∈ S, p.Prime ∧ 2 < p) (three : 3 ≤ #S) :
    ∃ p, OddPrimes p #S ∧ offset p #S = ∑ p ∈ S, p ∧ ∏ k ∈ range #S, p k = ∏ p ∈ S, p := by
  choose p mem rank using fun k => exists_rankIn_eq (S := S) (Nat.mod_lt k (by omega : 0 < #S))
  have inj : Set.InjOn p (range #S : Finset ℕ) := fun k hk k' hk' e => by
    rw [← Nat.mod_eq_of_lt (mem_range.1 hk), ← rank, e, rank, Nat.mod_eq_of_lt (mem_range.1 hk')]
  have image : (range #S).image p = S :=
    eq_of_subset_of_card_le (image_subset_iff.2 fun k _ => mem k) (by rw [card_image_of_injOn inj, card_range])
  exact ⟨p, ⟨fun k => (h _ (mem k)).1, fun k => (h _ (mem k)).2,
    fun k hk k' hk' => inj (mem_range.2 hk) (mem_range.2 hk'), three⟩,
    (sum_image (f := fun p => p) inj).symm.trans (by rw [image]),
    (prod_image (f := fun p => p) inj).symm.trans (by rw [image])⟩

/-- **Proposition 6.2.** The pairs consist of the doubled chain and two markings. -/
theorem pairs_with_only_long_conjugators : PairsWithOnlyLongConjugators := by
  obtain ⟨e, few⟩ := prod_le_of_gentle_conjugators
  obtain ⟨c, pos, n₀, beats⟩ := exists_pow_lt_exp (e + 2)
  refine ⟨c, pos, 5, max n₀ (2 ^ 25), fun n hn => ?_⟩
  obtain ⟨S, primes, three, sum, product⟩ := exists_primes_of_large_product (le_of_max_le_right hn)
  obtain ⟨p, h, sum_eq, product_eq⟩ := exists_oddPrimes primes three
  rw [← sum_eq] at sum
  rw [← product_eq] at product
  have chain := (h.onStrands.mono le_rfl sum).letters_ofLetters
  have marks := fun t => ((onStrands_marking h.pos t).mono le_rfl sum).letters_ofLetters
  have conjugator (φ : BraidGroup n) (t : ℕ) : IsConjugator φ
      [(.ofLetters n (chainWord p #S), .ofLetters n (chainWord p #S)),
        (.ofLetters n (marking p #S 0), .ofLetters n (marking p #S t))] ↔
      Commute (artinAction n φ) (braid (chainWord p #S)) ∧
        artinAction n φ * braid (marking p #S 0) = braid (marking p #S t) * artinAction n φ := by
    obtain ⟨φ, rfl⟩ := BraidWord.value_surjective φ
    rw [isConjugator_iff, List.forall_mem_cons, List.forall_mem_singleton]
    simp only [chain, marks, artinAction_value]
    rfl
  -- Not every marking has a small conjugator, since the product of the primes is too large.
  obtain ⟨t, long⟩ : ∃ t, ∀ φ, Gentle ((n + 2) * ⌊Real.exp (c * √(n * Real.log n))⌋₊) φ →
      Commute φ (braid (chainWord p #S)) → φ * braid (marking p #S 0) ≠ braid (marking p #S t) * φ := by
    by_contra! small
    have bound (ℓ : ℕ) : (5 * n + 2) ^ e * ((n + 2) * ℓ + (n + 2) * ℓ + 4) ≤ (5 * n + ℓ + 2) ^ (e + 2) := by
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) e)
        (Nat.le.intro (k := 25 * n ^ 2 + ℓ ^ 2 + 8 * n * ℓ + 20 * n) (by ring))
    exact (beats n (le_of_max_le_left hn) _ (Nat.floor_le (Real.exp_pos _).le)).not_ge
      (product.trans (Nat.cast_le.2 ((few p _ n _ h sum small).trans (bound _))))
  refine ⟨.ofLetters n (chainWord p #S), .ofLetters n (marking p #S 0), .ofLetters n (marking p #S t), ?_,
    ⟨_, (conjugator (BraidWord.value (.ofLetters n (powWord (chainWord p #S) t))) t).2 ?_⟩,
    fun φ hφ => not_lt.1 fun short => ?_⟩
  · have := h.length_chainWord_le; have := h.le_offset
    rw [← BraidWord.length_letters, ← BraidWord.length_letters, ← BraidWord.length_letters, chain, marks, marks]
    simp only [marking, List.length_map, List.length_range]
    omega
  · rw [artinAction_value, ((h.onStrands.mono le_rfl sum).powWord t).letters_ofLetters, braid_powWord]
    exact ⟨(Commute.refl _).pow_left t, pow_mul_marking h.pos t⟩
  · obtain ⟨comm, conj⟩ := (conjugator φ.value t).1 hφ
    exact long _ (φ.gentle.mono (Nat.mul_le_mul_left _ (Nat.le_floor short.le))) comm conj

end BraidConjugacy
