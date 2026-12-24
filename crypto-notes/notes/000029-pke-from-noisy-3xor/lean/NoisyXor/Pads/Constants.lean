import NoisyXor.Pads.Identity
import NoisyXor.Pads.Splitting.ThreeParts

/-! # The constants close up

The constants depend on each other in a circle. The number `ω = 2 ^ j` fixes how long the pointers can be. That fixes the
identity, and with it the number `T` of blocks and the ratio `2 ^ e` of addresses to pointers. That fixes the number `K` of
lookups. Finally `ω` has to exceed the overhead of all these. It does, because they are all `2 ^ o(j)`. -/

noncomputable section
namespace NoisyXor.Pads
open Filter
open Generic (E segments)

/-- Reducing `T ≤ 2 ^ 2 ^ v` factors leaves `g = O(8 ^ v)` of them, and splitting these costs `g ^ O(g)`. -/
theorem exists_few_factors {T v : ℕ} (pos : 0 < T) (few : T ≤ 2 ^ 2 ^ v) :
    ∃ g, 32 * (T.log2 + 2) ^ 3 ≤ g ∧ g ^ (8 * g) ≤ 2 ^ (180224 * ((v + 1) * 8 ^ v)) := by
  have log : T.log2 < 2 ^ v + 1 := (Nat.log2_lt pos.ne').2 (few.trans_lt (Nat.pow_lt_pow_right one_lt_two (by omega)))
  have := Nat.two_pow_pos v
  refine ⟨2 ^ (3 * v + 11), ?_, ?_⟩
  · exact (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left (show _ ≤ 4 * 2 ^ v by omega) 3)).trans (le_of_eq (by ring))
  · rw [← pow_mul]
    refine Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_right _ (show _ ≤ 11 * (v + 1) by omega)).trans (le_of_eq ?_))
    rw [pow_add, pow_mul]
    ring

/-- Every large `ω` has room for an identity, for `E j` rounds of it and for its `K = 2 ^ (x (e + 3))` lookups. -/
theorem exists_constants {κ : ℕ} (hκ : 0 < κ) (x : ℕ) :
    ∀ᶠ j in atTop, ∃ T e K, 0 < T ∧ K = 2 ^ (x * (e + 3)) ∧ e + 2 ≤ j ∧ 3 * (E κ * j) + 1 ≤ 2 ^ j ∧
      ∀ᶠ z in atTop, Splitting.Room κ j z (E κ * j * T + 1) (K * 2 ^ (e + 2)) ∧
        ∀ l f, z ≤ f → f ≤ l → l ≤ 2 ^ (E κ * j) * z → Nonempty (Identity K T l f (2 ^ e * l) z) := by
  obtain ⟨c, for_rounds, for_lookups, for_factors⟩ : ∃ c, E κ ≤ c ∧ 6 * (x + 1) ≤ c ∧ 2 * 180224 ≤ c :=
    ⟨E κ + 6 * (x + 1) + 2 * 180224, by omega, by omega, by omega⟩
  have linear (R E : ℕ) : ∀ᶠ j : ℕ in atTop, R * (R + E * j + 2) ≤ 2 ^ j ∧ 3 * (E * j) + 1 ≤ 2 ^ j := by growth
  filter_upwards [identities_exist c (E κ), linear (segments κ) (E κ)]
  rintro j ⟨T, e, v, hT, short, few, small, identity⟩ ⟨tree, rounds⟩
  have lookups : 2 * (x * (e + 3) + (e + 3)) ≤ j :=
    le_trans (by nlinarith) ((Nat.mul_le_mul_right _ for_lookups).trans short)
  have factors := (Nat.mul_le_mul_right _ for_factors).trans small
  replace identity := identity (2 ^ (x * (e + 3))) (Nat.two_pow_pos _) (Nat.pow_le_pow_right two_pos (by omega))
  obtain ⟨g, enough, cost⟩ := exists_few_factors (T := E κ * j * T + 1) (by omega)
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ for_rounds)).trans_lt few)
  have overhead : 2 ^ (x * (e + 3)) * 2 ^ (e + 2) < 2 ^ (x * (e + 3) + (e + 3)) :=
    (pow_add ..).symm.trans_lt (Nat.pow_lt_pow_right one_lt_two (by omega))
  have columns : _ ≤ 2 ^ j :=
    (Nat.mul_le_mul cost overhead).trans ((pow_add ..).ge.trans (Nat.pow_le_pow_right two_pos (by omega)))
  refine ⟨T, e, _, hT, rfl, by omega, rounds, ?_⟩
  filter_upwards [identity, eventually_gt_atTop 0, eventually_ge_atTop (256 * (E κ * j * T + 1 + 1) ^ 3)]
    with z identity hz terms
  exact ⟨⟨hκ, by omega, by omega, tree, ⟨g, enough, columns⟩, terms.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos j))⟩,
    fun l f lo mid hi => identity l f (lo.trans mid) hi mid⟩

end NoisyXor.Pads
