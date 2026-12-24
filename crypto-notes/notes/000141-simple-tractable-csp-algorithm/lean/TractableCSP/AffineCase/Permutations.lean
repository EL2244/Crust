import Mathlib

/-! # Textbook facts about finite groups of permutations -/

namespace TractableCSP.AffineCase
variable {G : Type} [Group G] [Finite G] {p : ℕ}

/-- In a finite group, inverses are powers. So a set that contains 1 and is closed under products is a subgroup. -/
def finiteSubgroup (M : Submonoid G) : Subgroup G := subgroupOfIdempotent M ⟨1, M.one_mem⟩ M.coe_mul_self_eq

/-- By Cauchy's theorem, a group with no elements of any other prime order is a p-group. -/
theorem isPGroup_of_orders (orders : ∀ g : G, (orderOf g).Prime → orderOf g = p) : IsPGroup p G := by
  refine IsPGroup.of_card (Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' fun {q} prime divides => ?_)
  have := Fact.mk prime
  obtain ⟨g, rfl⟩ := exists_prime_orderOf_dvd_card' q divides
  exact orders g prime

/-- By Legendre's formula, a power of p that divides d! is at most p^(d/(p-1)), and so at most 2^d. -/
theorem pow_le_of_dvd_factorial {n d : ℕ} (prime : p.Prime) (divides : p ^ n ∣ d.factorial) : p ^ n ≤ 2 ^ d := by
  rw [prime.pow_dvd_iff_le_factorization d.factorial_ne_zero] at divides
  have legendre : n ≤ d / (p - 1) := divides.trans (Nat.factorization_factorial_le_div_pred prime d)
  calc p ^ n ≤ (2 ^ (p - 1)) ^ n := Nat.pow_le_pow_left (Nat.le_of_pred_lt Nat.lt_two_pow_self) n
    _ ≤ 2 ^ d := pow_mul' 2 n _ ▸ Nat.pow_le_pow_right two_pos (Nat.mul_le_of_le_div _ _ _ legendre)

/-- A p-group of permutations of d points has at most 2^d elements. -/
theorem card_le_two_pow {A : Type} [Finite A] (prime : p.Prime) {P : Subgroup (Equiv.Perm A)} (pGroup : IsPGroup p P) :
    Nat.card P ≤ 2 ^ Nat.card A := by
  have := Fact.mk prime
  obtain ⟨n, order⟩ := IsPGroup.iff_card.1 pGroup
  have divides := P.card_subgroup_dvd_card
  rw [order, Nat.card_perm] at divides
  exact order ▸ pow_le_of_dvd_factorial prime divides

end TractableCSP.AffineCase
