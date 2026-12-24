import ShannonKEM.Background.NoiseBits
/-! The Hamming weight of a vector as a count of its ones, and two rules for counts. -/
noncomputable section
namespace ShannonKEM.Overlaps
open Classical Counting Basic
variable {κ : Type}
/-- The number of ones. -/
def wt (f : κ → Bit) : ℕ := cn fun x => f x = 1
theorem cn_mono [Fintype κ] {p q : κ → Prop} (h : ∀ x, p x → q x) : cn p ≤ cn q := Rat.natCast_le_natCast.1 (by rw [cn_eq, cn_eq]; exact Finset.sum_le_sum fun x _ => ind_le (h x))
theorem cn_none [Fintype κ] {p : κ → Prop} (h : ∀ x, ¬ p x) : cn p = 0 := Rat.natCast_inj.1 (by rw [cn_eq]; exact Fintype.sum_eq_zero _ fun x => ind_neg (h x))
end ShannonKEM.Overlaps
