import OTCombiners.Attack.SmallLengths
/-!
# The attack (Theorem 6.1)

The candidates are divided between Alice and Bob, and each adversary can invert the ones that its party owns. The
argument is in `Attack/LargeLengths.lean`, which turns the protocol into a conversation that both adversaries can
reconstruct. `Attack/SmallLengths.lean` reduces to that case. It remains to count the queries for the small lengths.
-/
noncomputable section
namespace OTCombiners
open Finset

theorem tableSize_le (n : ℕ) : tableSize n ≤ 260 * (2 ^ n) ^ 4 := by
  have : 2 ^ n ≤ (2 ^ n) ^ 4 := Nat.le_self_pow (by omega) _
  calc tableSize n = 256 * (2 ^ n) ^ 4 + 4 * 2 ^ n := by
        rw [tableSize, Fintype.card_prod, Fintype.card_option, card_word, card_input]; ring
    _ ≤ 260 * (2 ^ n) ^ 4 := by omega

/-- All lengths `n` with `2 ^ n < Λ` are read with polynomially many queries. -/
theorem sum_tableSize_le (m Λ : ℕ) :
    ∑ i ∈ (univ : Finset (Fin m)) ×ˢ (range Λ).filter (2 ^ · < Λ), tableSize i.2 ≤ m * (260 * Λ ^ 5) :=
  calc _ ≤ ∑ _i ∈ (univ : Finset (Fin m)) ×ˢ (range Λ).filter (2 ^ · < Λ), 260 * Λ ^ 4 :=
        sum_le_sum fun i hi => (tableSize_le _).trans <| by
          gcongr
          exact (mem_filter.1 (mem_product.1 hi).2).2.le
    _ ≤ m * Λ * (260 * Λ ^ 4) := by
        rw [sum_const, card_product, card_univ, Fintype.card_fin, smul_eq_mul]
        gcongr
        exact (card_filter_le _ _).trans (card_range Λ).le
    _ = m * (260 * Λ ^ 5) := by ring

/-- **Theorem 6.1.** Against any protocol with few queries there are an Alice and a Bob, who make polynomially many
queries and invert only their own candidates, with `α + β + e ≥ 1/2 - O(1/t)` on average over the oracle. -/
theorem attack {m : ℕ} (owner : Fin m → Party) {K : Type} [Finite K] {s : Shape} {κ t : ℕ} (pos : 0 < t)
    {P : World (Prod.snd : Fin m × ℕ → ℕ) × (K → Bool) → OT s} (few : FewQueries P κ t) :
    ∃ Z : World (Prod.snd : Fin m × ℕ → ℕ) × (K → Bool) → Party → View → Bool,
      (∀ p v, Computes (withHash fun i => owner i.1 = p) (Z · p v) ((m + 1) * (3 * t) ^ 51)) ∧
      1 / 2 - 300 / (t : ℝ) ≤
        ∫ π, (unif (K → Bool)).ex (fun H => (P (π, H)).insecurity (Z (π, H)) κ) ∂randomWorld := by
  obtain ⟨Z, queries, succeeds⟩ := attack_of_small (fun i => owner i.1) pos
    (univ ×ˢ (range ((3 * t) ^ 9)).filter (2 ^ · < (3 * t) ^ 9))
    (fun i hi => not_lt.1 fun h => hi (by simp [h, Nat.lt_two_pow_self.trans h])) few
  refine ⟨Z, fun p v => (queries p v).mono ?_, succeeds⟩
  have : 260 ≤ (3 * t) ^ 6 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 3 ≤ 3 * t by omega) 6)
  calc _ ≤ m * ((3 * t) ^ 6 * ((3 * t) ^ 9) ^ 5) + (3 * t) ^ 51 :=
        add_le_add ((sum_tableSize_le m _).trans (by gcongr)) (Nat.pow_le_pow_right (by omega) (by omega))
    _ = (m + 1) * (3 * t) ^ 51 := by ring

end OTCombiners
