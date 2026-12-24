import ShannonKEM.DecryptionFailures.OneBlock.Ranks
import ShannonKEM.DecryptionFailures.PackedTables.Checks
/-! This file bounds the average of a function `f` over a uniform tie-breaking value of `h ≥ 4` bits
by splitting the range of values into 16 equal parts. The main result, `padMean`, shows that if `ψ`
is nonnegative and, for each `j < 16`, `ψ j` bounds `f` from above on all values up to
`(j + 1) * 2 ^ h / 16`, then the average of `f` is at most the mean of `ψ 0`, ..., `ψ 15`. -/
noncomputable section
namespace ShannonKEM.ReedSolomon
open Classical Counting ShannonKEM.Tables.Metrics
theorem padMean {h : ℕ} (h4 : 4 ≤ h) (f : Symbol h → ℚ) (ψ : ℕ → ℚ) (ψ0 : ∀ j, 0 ≤ ψ j) (e : ∀ pad j, j < 16 → val pad * 16 ≤ (j + 1) * 2 ^ h → f pad ≤ ψ j) : avg f * 16 ≤ ∑ i ∈ Finset.range 16, ψ i := by
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 4 := ⟨h - 4, by omega⟩
  have p := Nat.two_pow_pos k
  have a : avg f ≤ avg fun pad : Symbol (k + 4) => ∑ j ∈ Finset.range 16, ψ j * ind (val pad / 2 ^ k = j) := avg_le fun pad => by
    have l : val pad < 2 ^ k * 16 := Nat.pow_add 2 k 4 ▸ Scheme.num_lt _ _
    have j : val pad / 2 ^ k < 16 := Nat.div_lt_of_lt_mul l
    rw [sum_range_mul_ind, ite_eq_left j]
    refine e _ _ j ?_
    rw [Nat.pow_add, ← Nat.mul_assoc, Nat.mul_comm _ (2 ^ k)]
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt (Nat.lt_mul_div_succ _ p))
  refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_right a (by decide)) ?_
  rw [avg_sum, Rat.mul_comm, Finset.mul_sum]
  refine sum_range_le _ fun j _ => ?_
  have c := cast_card_le (fun v : {v : Symbol (k + 4) // val v / 2 ^ k = j} => (⟨val v.1 % 2 ^ k, Nat.mod_lt _ p⟩ : Fin (2 ^ k))) fun a b q => Subtype.ext (val_inj (by
    rw [← Nat.div_add_mod (val a.1) (2 ^ k), ← Nat.div_add_mod (val b.1) (2 ^ k), a.2, b.2]; exact congrArg _ (congrArg (·.1) q)))
  rw [cast_card_subtype, Nat.card_fin] at c
  have part : (avg fun v : Symbol (k + 4) => ind (val v / 2 ^ k = j)) ≤ 1 / 16 := by
    rw [avg_def, mul_inv_le_iff₀ cast_card_pos]
    exact c.trans_eq (by simp [pow_add]; ring)
  rw [avg_mul]
  linarith [mul_le_mul_of_nonneg_left part (ψ0 j)]
end ShannonKEM.ReedSolomon
