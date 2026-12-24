import NearLinearGoldreich.Conditions

/-! # A wide family has enough columns (Section 9.2)

With B = N₁², all the numbers of blocks and of products are fixed powers of B. So are the numbers of columns that they call for,
up to powers of the sizes of the earlier sets. -/
open scoped Classical

noncomputable section
namespace NearLinearGoldreich.IsWide
open Finset Pke

variable {X : Type} {c₁ c₂ ℓ B : ℕ} {Y : Finset X} {G : Fin 8 → Partitioned X}
  (wide : IsWide (2 * (c₂ + 3) * (5 * (c₁ + 1))) ℓ Y G) (large : 64 ≤ ℓ)

theorem le_earlier (G : Fin 8 → Partitioned X) {i j : Fin 8} (lt : j < i) : #(G j).set ≤ ∑ j ∈ Iio i, #(G j).set :=
  single_le_sum (f := fun j => #(G j).set) (fun _ _ => Nat.zero_le _) (mem_Iio.2 lt)

include wide large

theorem for_errors {u : ℕ} (hu : u ≤ ℓ) (i : Fin 8) : 16 * (u + 8 * ℓ + #Y + 4) ≤ (G i).columns := by
  refine le_trans ?_ (wide.many i)
  generalize hM : ℓ + #Y + ∑ j ∈ Iio i, #(G j).set = M
  obtain ⟨big, _, _, _⟩ : 64 ≤ M ∧ u ≤ M ∧ ℓ ≤ M ∧ #Y ≤ M := by omega
  exact le_trans (by monomial_bound big) (Nat.pow_le_pow_right (i := 1 * 5) (by omega) (Nat.mul_le_mul (by omega) (by omega)) : M ^ 5 ≤ _)

variable (hB : B = (ℓ + #Y + #(G 0).set) ^ 2)
include hB

/-- For the sets after G₀, one number M bounds everything that comes before, and there are many more than M columns. -/
theorem exists_bound {i : Fin 8} (hi : 1 ≤ i) : ∃ M, 64 ≤ M ∧ B ^ 3 * B ^ c₂ ≤ M ∧ B ^ c₂ ≤ M ∧ B ^ 3 ≤ M ∧ ℓ ≤ M ∧ #Y ≤ M ∧
    ∑ j ∈ Iio i, #(G j).set ≤ M ∧ M ^ 5 ≤ (G i).columns ∧ (M ^ 5) ^ c₁ ≤ (G i).columns := by
  have many := wide.many i
  have first := le_earlier G (j := 0) (i := i) hi
  generalize hN : ℓ + #Y + ∑ j ∈ Iio i, #(G j).set = N at many
  have le : N ≤ N ^ (2 * (c₂ + 3)) := Nat.le_self_pow (by omega) N
  have power {k : ℕ} (hk : k ≤ c₂ + 3) : B ^ k ≤ N ^ (2 * (c₂ + 3)) := by
    rw [hB, ← pow_mul]
    exact (Nat.pow_le_pow_left (show _ ≤ N by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  rw [pow_mul N, pow_mul _ 5] at many
  exact ⟨N ^ (2 * (c₂ + 3)), by omega, (pow_add ..).ge.trans (power (by omega)), power (by omega), power (by omega), by omega, by omega, by omega,
    (Nat.le_self_pow c₁.succ_ne_zero _).trans many, (Nat.pow_le_pow_right (Nat.pow_pos (by omega)) c₁.le_succ).trans many⟩

theorem for_short_blocks (i : Fin 8) (hi : 1 ≤ i) :
    (B ^ 3 * B ^ c₂ + (B ^ c₂ + B ^ 3) + 8 * ℓ + #Y + ∑ j ∈ Iio i, #(G j).set + 2) ^ c₁ ≤ (G i).columns := by
  obtain ⟨M, big, _, _, _, _, _, _, -, many⟩ := wide.exists_bound large hB hi
  exact le_trans (Nat.pow_le_pow_left (by monomial_bound big) _) many

theorem for_long_blocks : B ^ 3 * (B ^ c₂ * #(G 4).set) ≤ (G 5).columns := by
  obtain ⟨M, big, -, _, _, -, -, earlier, many, -⟩ := wide.exists_bound large hB (i := 5) (by decide)
  have := (le_earlier G (j := 4) (by decide)).trans earlier
  exact le_trans (by monomial_bound big) many

theorem for_seed (i : Fin 8) (hi : 6 ≤ i) :
    128 * (B ^ 3 * (B ^ c₂ * #(G 4).set * #(G 5).set) + 8 * ℓ + #Y + 2 * ∑ j ∈ Iio i, #(G j).set + 4) ≤ (G i).columns := by
  obtain ⟨M, big, _, -, -, _, _, earlier, many, -⟩ := wide.exists_bound large hB (i := i) (le_trans (by decide) hi)
  have := (le_earlier G (j := 4) (lt_of_lt_of_le (by decide) hi)).trans earlier
  have := (le_earlier G (j := 5) (lt_of_lt_of_le (by decide) hi)).trans earlier
  rw [← mul_assoc, ← mul_assoc]
  exact le_trans (by monomial_bound big) many

end NearLinearGoldreich.IsWide
