import PlainMinRank.Decomposition
import PlainMinRank.Generator.Lengthen

/-!
# Planted low-rank systems from planted relations (Section 22)

A planted system needs many more equations than its matrices have rows. Given pads and hinting circuits, it is enough to have one
secret relation among families with few members: a decomposition lengthens the families, and each member then gives an equation.
These two steps are in `Lengthen`, and this file chooses the sizes.
-/

noncomputable section
namespace PlainMinRank
open Exponents

/-- **Lemma 22.2.** The relation needs as many members as the decomposition has uniform matrices, and it must be short enough that
the noise of `I + 1` decompositions stays below full rank. -/
theorem Tests.PlantedRelation.plantedSystem {𝒟 : Tests} {ε : ℝ} {ρ lam c M F ν z H d I l : ℕ}
    (relation : 𝒟.PlantedRelation ε H d I) (can : 𝒟.CanDecompose ε ρ lam c M F ν z) (members : 3 * ν ≤ d) (ends : ν ≤ H)
    (small : 10 * H ≤ l) (fits : 4 * l ≤ F * ν) (short : I ^ 2 ≤ 2 ^ z) :
    𝒟.PlantedSystem ((2 ^ l : ℕ) * ε) (8 / 5) (1 / 4) l := by
  have hz := can.z_large
  have hν := can.z_le
  have hε := can.nonneg
  -- The long families have `2 ^ (2e)` members, which is about `2 ^ (1.6 l)`.
  obtain ⟨e, low, high⟩ : ∃ e, 4 * l ≤ 5 * e ∧ 5 * e ≤ 4 * l + 4 := ⟨(4 * l + 4) / 5, by omega⟩
  have count : I + 1 ≤ 2 ^ (z + 1) := by have := Nat.le_self_pow two_ne_zero I; have := z.two_pow_pos; omega
  have cuts : 2 * ((I + 1) * (e + (e + e + e) + 1)) ≤ 2 ^ z := by
    have width : e + (e + e + e) + 1 ≤ F * ν := by omega
    have square : max I (16 * (F * ν)) ^ 2 ≤ 2 ^ z := by
      rcases max_choice I (16 * (F * ν)) with h | h <;> rw [h]
      exacts [short, can.width_small]
    have := Nat.mul_le_mul (show I + 1 ≤ 2 * max I (16 * (F * ν)) by omega)
      (show 4 * (e + (e + e + e) + 1) ≤ max I (16 * (F * ν)) by omega)
    linarith
  have long := Relations.lengthen (e := e) relation (can.decomposition (by omega) ends (by omega)) (by simpa using le members)
  refine ((Relations.system long ?thin ?equations ?fits).mono ?loss).weaken fun _ ⟨W, solves, ne, rank⟩ => ⟨W, solves, ne, ?rank⟩
  case thin =>
    simp only [Fintype.card_prod, Fintype.card_fin]
    refine Nat.mul_lt_mul_of_pos_right ?_ e.two_pow_pos
    have := Nat.mul_le_mul_right (2 ^ (H - z)) cuts
    rw [← pow_add, show z + (H - z) = H by omega, mul_assoc, mul_assoc] at this
    have := H.two_pow_pos
    omega
  case equations =>
    rw [Fintype.card_fin, power_eq, Nat.ceil_le]
    have : (4 * l : ℝ) ≤ 5 * e := by exact_mod_cast low
    exact rpow_le (by push_cast; linarith)
  case fits =>
    simp only [Fintype.card_prod, Fintype.card_fin, ← pow_add]
    exact (Nat.mul_le_mul_right _ count).trans (pow_add 2 (z + 1) _ ▸ le (by omega))
  case loss =>
    have hybrids : (I + 1) * 2 ^ (3 * H) + 1 ≤ 2 ^ l :=
      (mul_le (b := 3 * H) count le_rfl le_rfl).trans_lt (Nat.pow_lt_pow_right one_lt_two (by omega))
    exact loss_le hε hybrids (by push_cast; ring)
  case rank =>
    have : ((10 * (z + 1) : ℕ) : ℝ) ≤ l := Nat.cast_le.2 (by omega)
    exact (Nat.cast_le.2 (rank.trans count)).trans (le_rpow (by push_cast at this ⊢; linarith))

end PlainMinRank
