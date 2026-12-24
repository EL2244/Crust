import MerklePuzzles.Graphs.Cuts.Splitting
import Shared.Algebra.Primes.Bertrand
import Shared.Probability.Basic

/-!
# A random modulus shortens the weights (Lemma 12.11, second part)

If no assignment has the target weight, then few primes divide any of the differences. The paper draws a random prime.
Here the modulus is any random number: it is a good prime often enough, and so no test for primality is needed.
-/

noncomputable section
namespace MerklePuzzles.Cuts
open Finset

variable {m q t H : ℕ} {f : Terms m ℕ}

/-- Some assignment has the weight `t` modulo `q`. -/
def AttainedMod (q : ℕ) (f : Terms m ℕ) (t : ℕ) : Prop := ∃ x, total f x % q = t % q

theorem Attained.mod (h : Attained f t) (q : ℕ) : AttainedMod q f t :=
  let ⟨x, eq⟩ := h
  ⟨x, by rw [eq]⟩

/-- The reduced terms have to add up to one of a few short targets. -/
theorem attainedMod_iff (pos : 0 < q) :
    AttainedMod q f t ↔ ∃ i : Fin (m * m + 1), Attained (fun u v a b => f u v a b % q) (t % q + q * i) := by
  have same (x) : total f x % q = total (fun u v a b => f u v a b % q) x % q :=
    (ZMod.natCast_eq_natCast_iff' ..).1 (by simp [total])
  constructor
  · rintro ⟨x, eq⟩
    have le : total (fun u v a b => f u v a b % q) x ≤ m * m * q := sum_pairs_le fun _ _ => (Nat.mod_lt _ pos).le
    exact ⟨⟨_, Nat.lt_succ_of_le (Nat.div_le_of_le_mul (le.trans_eq (mul_comm ..)))⟩, x, by
      rw [← eq, same, Nat.mod_add_div]⟩
  · rintro ⟨i, x, eq⟩
    exact ⟨x, by simp [same x, eq]⟩

/-- Two different numbers of `H` bits are congruent modulo at most `H` primes. -/
theorem card_congruent_le {a b : ℕ} (ne : a ≠ b) (ha : a ≤ 2 ^ H) (hb : b ≤ 2 ^ H) {s : Finset ℕ}
    (h : ∀ p ∈ s, p.Prime ∧ a % p = b % p) : #s ≤ H := by
  wlog lt : b < a
  · exact this ne.symm hb ha (fun p mem => (h p mem).imp_right Eq.symm) (by omega)
  have := Nat.pow_card_le_of_primes_dvd (n := a - b) (Q := 2) (by omega)
    (fun p mem => ⟨(h p mem).1, Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (h p mem).2)⟩)
    fun p mem => (h p mem).1.two_le
  exact (Nat.pow_le_pow_iff_right one_lt_two).1 (by omega)

open Classical in
/-- All but `2 ^ m * H` of the primes up to `Q` show that the target is not attained. -/
theorem card_primes_le (no : ¬ Attained f t) (hf : ∀ x, total f x ≤ 2 ^ H) (ht : t ≤ 2 ^ H) (Q : ℕ) :
    #{p ∈ range (Q + 1) | p.Prime} ≤ #{r : Fin Q | ¬ AttainedMod (r + 1) f t} + 2 ^ m * H := by
  have cover : {p ∈ range (Q + 1) | p.Prime} ⊆
      image (fun r : Fin Q => r.val + 1) {r : Fin Q | ¬ AttainedMod (r + 1) f t} ∪
        univ.biUnion fun x => {p ∈ range (Q + 1) | p.Prime ∧ total f x % p = t % p} := by
    intro p mem
    obtain ⟨small, prime⟩ := mem_filter.1 mem
    by_cases bad : AttainedMod p f t
    · obtain ⟨x, eq⟩ := bad
      exact mem_union_right _ (mem_biUnion.2 ⟨x, mem_univ _, mem_filter.2 ⟨small, prime, eq⟩⟩)
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one.2 prime.pos
      exact mem_union_left _ (mem_image.2 ⟨⟨r, by simpa using small⟩, by simpa using bad, rfl⟩)
  have few (x) : #{p ∈ range (Q + 1) | p.Prime ∧ total f x % p = t % p} ≤ H :=
    card_congruent_le (fun eq => no ⟨x, eq⟩) (hf x) ht fun p mem => (mem_filter.1 mem).2
  refine (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add card_image_le (card_biUnion_le.trans ?_)))
  exact (sum_le_sum fun x _ => few x).trans (by simp)

/-- By Chebyshev's estimate, a random modulus of `ℓ` bits is such a prime with probability at least `1 / (2 ℓ)`. -/
theorem pr_attainedMod_le {ℓ : ℕ} (no : ¬ Attained f t) (hf : ∀ x, total f x ≤ 2 ^ H) (ht : t ≤ 2 ^ H)
    (long : 2 * (ℓ + 1 + ℓ * (2 ^ m * H)) ≤ 2 ^ ℓ) :
    ((unif (Fin (2 ^ ℓ))).pr fun r => AttainedMod (r + 1) f t) ≤ 1 - 1 / (2 * ℓ : ℕ) := by
  classical
  have chebyshev : 2 ^ ℓ ≤ ℓ + 1 + ℓ * #{p ∈ range (2 ^ ℓ + 1) | p.Prime} := by
    refine (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.two_pow_le_mul_pow_card_primes (Nat.two_pow_pos ℓ)).trans ?_)
    rw [pow_add, pow_mul]
    exact Nat.mul_le_mul_right _ (by have := Nat.two_pow_pos ℓ; omega)
  have many : 2 ^ ℓ ≤ #{r : Fin (2 ^ ℓ) | ¬ AttainedMod (r + 1) f t} * (2 * ℓ) := by
    have := Nat.mul_le_mul_left ℓ (card_primes_le no hf ht (2 ^ ℓ))
    linarith
  have pos : 0 < ℓ := Nat.pos_of_ne_zero (by rintro rfl; simp at long)
  have good : 1 / ((2 * ℓ : ℕ) : ℝ) ≤ (unif (Fin (2 ^ ℓ))).pr fun r => ¬ AttainedMod (r + 1) f t := by
    rw [pr_unif, Fintype.card_fin, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast many
  rw [Law.pr_not] at good
  linarith

/-- The test that tries `2 ℓ R` random moduli errs with probability at most `e ^ (-R)`. -/
theorem pr_test_wrong {ℓ : ℕ} (hf : ∀ x, total f x ≤ 2 ^ H) (ht : t ≤ 2 ^ H)
    (long : 2 * (ℓ + 1 + ℓ * (2 ^ m * H)) ≤ 2 ^ ℓ) (R : ℕ) :
    ((unif (Fin (2 * ℓ * R) → Fin (2 ^ ℓ))).pr fun r => ¬ ((∀ j, AttainedMod (r j + 1) f t) ↔ Attained f t)) ≤
      Real.exp (-1) ^ R := by
  by_cases yes : Attained f t
  · simpa [yes, yes.mod] using pow_nonneg (Real.exp_pos (-1)).le R
  have pos : 0 < ℓ := Nat.pos_of_ne_zero (by rintro rfl; simp at long)
  have one := (pr_attainedMod_le yes hf ht long).trans ((sub_eq_neg_add ..).trans_le (Real.add_one_le_exp _))
  simp only [yes, iff_false, not_not]
  rw [unif_fun, Law.pr_pi_forall _ fun _ (r : Fin (2 ^ ℓ)) => AttainedMod (r + 1) f t, prod_const, card_univ,
    Fintype.card_fin]
  refine (pow_le_pow_left₀ (Law.pr_nonneg ..) one _).trans_eq ?_
  rw [pow_mul, ← Real.exp_nat_mul, mul_neg, mul_one_div_cancel (by positivity)]

end MerklePuzzles.Cuts
