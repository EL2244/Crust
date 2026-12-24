import SecretSBoxes.Basic
import Shared.Probability.Fourier.Binary

/-!
# The Walsh transform and the linearity of an S-box

The *linearity* of an S-box measures its best linear approximation: how strongly some parity of the output can be
correlated with a parity of the input.
-/

noncomputable section
namespace SecretSBoxes.LowDegree
open Matrix Finset

variable {w : ℕ}

/-- The Fourier transform on words, without normalization. -/
def walsh (f : Word w → ℝ) (α : Word w) : ℝ := ∑ x, f x * bitSign (α ⬝ᵥ x)

theorem parseval (f : Word w → ℝ) : ∑ α, walsh f α ^ 2 = N w * ∑ x, f x ^ 2 := by
  simpa [walsh] using Cube.parseval_sum f

theorem walsh_const (c : ℝ) {β : Word w} (ne : β ≠ 0) : walsh (fun _ => c) β = 0 := by
  simp [walsh, ← mul_sum, Cube.sum_bitSign_dotProduct, ne]

theorem walsh_shift (f : Word w → ℝ) (c α : Word w) : walsh (fun x => f (x + c)) α = bitSign (α ⬝ᵥ c) * walsh f α := by
  simp only [walsh, Cube.sum_mul_bitSign, Cube.coeffAt_comp_add]
  ring

theorem walsh_sub (f g : Word w → ℝ) (α : Word w) : walsh (fun x => f x - g x) α = walsh f α - walsh g α := by
  simp only [walsh, sub_mul, sum_sub_distrib]

theorem walsh_sum (c : Word w → ℝ) (f : Word w → Word w → ℝ) (α : Word w) :
    walsh (fun x => ∑ d, c d * f d x) α = ∑ d, c d * walsh (f d) α := by
  simp only [walsh, sum_mul, mul_sum, mul_assoc]
  exact sum_comm

/-- `N` times the correlation of the parity `α` of an input of `T` with the parity `β` of its output. -/
def correlation (T : Table w) (α β : Word w) : ℝ := walsh (fun b => bitSign (β ⬝ᵥ T b)) α

/-- The largest of these over `β ≠ 0`, which is `N Λ` in the paper. -/
def linearity (T : Table w) : ℝ := ⨆ p : Word w × {β : Word w // β ≠ 0}, |correlation T p.1 p.2|

end SecretSBoxes.LowDegree
