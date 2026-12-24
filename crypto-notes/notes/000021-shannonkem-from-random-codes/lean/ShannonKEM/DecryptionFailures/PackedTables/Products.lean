import ShannonKEM.DecryptionFailures.Steps.BlockBounds
import ShannonKEM.DecryptionFailures.NoiseWeight.Coarse.Conditions
/-! A mean over two independent tables of masses, of a nonnegative function of the sum, is at most
its mean over their convolution (`conv_le`). -/
noncomputable section
namespace ShannonKEM.ReedSolomon
open Classical Counting ShannonKEM.NoiseLaw ShannonKEM.Tables.Metrics Scheme
variable {Ω κ : Type} {b l m G s : ℕ} {x y : ℕ → ℕ} {σ : ℚ} {W : Ω → ℕ} {φ ψ : ℕ → ℚ}
/-- A number that fits in one digit is the table with that single entry. -/
theorem has_pt (τ : ℕ) : NoiseLaw.Has b ⟨τ, τ⟩ fun i => if i = 0 then τ else 0 := fun (q : τ < _) i => by
  cases i with
  | zero => exact ⟨Nat.mod_eq_of_lt q, Nat.le_refl _⟩
  | succ i => exact ⟨by show Packed.dig b τ _ = 0; rw [dig_succ, Nat.div_eq_of_lt q, dig_nil], Nat.zero_le _⟩
theorem rs_nn {f : ℕ → ℚ} (h : ∀ j, 0 ≤ f j) (n : ℕ) : 0 ≤ ∑ i ∈ Finset.range n, f i :=
  Finset.sum_nonneg fun j _ => h j
/-- A double sum over two tables, of a nonnegative function of `j + i`, is at most the single sum
over their convolution. -/
theorem conv_le (ψ0 : ∀ d, 0 ≤ ψ d) (N : ℕ) : ∀ n, n + m ≤ N → ∑ j ∈ Finset.range n, x j * (∑ i ∈ Finset.range (m + 1), y i * ψ (j + i)) ≤ ∑ d ∈ Finset.range N, cv x y n d * ψ d
  | 0, _ => rs_nn (fun _ => Rat.mul_nonneg Rat.natCast_nonneg (ψ0 _)) _
  | n + 1, q => by
    obtain ⟨r, rfl⟩ : ∃ r, N = n + (m + 1) + r := ⟨N - (n + (m + 1)), by omega⟩
    let new (d : ℕ) : ℚ := (if d < n then 0 else x n * y (d - n) : ℕ) * ψ d
    have z (d) : 0 ≤ new d := mul_nonneg (Nat.cast_nonneg _) (ψ0 _)
    have more (d) : cv x y (n + 1) d * ψ d = cv x y n d * ψ d + new d := by
      simp only [new, ← add_mul, ← Nat.cast_add]; rfl
    have middle (i) : new (n + i) = x n * (y i * ψ (n + i)) := by simp [new, mul_assoc]
    simp only [more, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ _ n]
    refine add_le_add (conv_le ψ0 _ n (by omega)) ?_
    rw [Finset.sum_range_add new, Finset.sum_range_add new, Finset.mul_sum]
    simp only [middle]
    linarith [rs_nn z n, rs_nn (fun j => z (n + (m + 1) + j)) r]
end ShannonKEM.ReedSolomon
