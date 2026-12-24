import AaronsonAmbainis.Determinant.InnerEdges
import AaronsonAmbainis.Determinant.Shortcuts

/-!
# The determinant lemma

Section 5 of the paper: a set that is hard to get into is easy to fall out of, even if every point has its own shortcuts.

We count in two ways the roots at zero of the determinant of the matrix of agreements. Where the paper takes the order of the
determinant, we take the cost of any one of its lowest monomials. This saves showing that the factors from the inner edges
of different directions are coprime.
-/

noncomputable section
namespace AaronsonAmbainis
open Finset Determinant

/-- **Lemma 5.1.** -/
theorem determinant_lemma : DeterminantLemma := by
  intro ι _ _ A a Q κ nonneg stays_in stays_out
  -- Take a lowest monomial `ν` of `det K`. It survives the column operations.
  obtain ⟨ν, lowest⟩ := exists_minimal (MvPolynomial.support_nonempty.2 (det_ne_zero A))
  have survives : ν ∈ MvPolynomial.support (agreementMatrix A * shortcutMatrix A Q).det := by
    rw [Matrix.det_mul]
    exact mem_support_mul_of_lowest lowest (constantCoeff_det_shortcutMatrix A Q)
  -- Each column `s` adds at least `κ s` to its cost,
  have lower : ∑ s ∈ A, κ s ≤ ∑ j, a j * ν j := by
    have cost : ∑ s : A, κ s ≤ ν.weight a :=
      det_mem_orderAtLeast (fun u s => order_of_column A Q nonneg u s (stays_in s s.2) (stays_out s s.2)) survives
    simpa only [sum_coe_sort, Finsupp.weight_eq_sum, nsmul_eq_mul'] using cost
  -- and it has at most one variable for each edge that leaves `A`.
  have upper (j : ι) : (ν j : ℝ) ≤ #{s ∈ A | flipBits {j} s ∉ A} := Nat.cast_le.2 (exponent_le_boundary A j lowest)
  exact lower.trans (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (upper j) (nonneg j))

/-- **Inequality (3.1)**, the case without shortcuts. If the antipode of each `s ∈ A` is at Hamming distance at least `κ s`
from `A`, then the `κ s` add up to at most the number of edges that leave `A`. -/
theorem sum_distance_le_boundary {ι : Type} [Fintype ι] [DecidableEq ι] (A : Finset (ι → Bool)) (κ : (ι → Bool) → ℕ)
    (far : ∀ s ∈ A, ∀ u ∈ A, κ s ≤ hammingDist u sᶜ) :
    ∑ s ∈ A, κ s ≤ ∑ j, #{s ∈ A | flipBits {j} s ∉ A} := by
  have bound := determinant_lemma ι A (fun _ => 1) (fun _ => ∅) (fun s => κ s) (fun _ => zero_le_one)
    (fun s hs S _ sub => by
      convert hs using 1
      exact funext fun j => by simp [flipBits, subset_empty.1 sub])
    (fun s hs S cheap _ mem => by
      have flipped : ({j | flipBits S sᶜ j ≠ sᶜ j} : Finset ι) = S := by
        ext j
        by_cases h : j ∈ S <;> simp [flipBits, h]
      exact (far s hs _ mem).not_gt (by rw [hammingDist, flipped]; simpa using cheap))
  simp only [one_mul] at bound
  exact_mod_cast bound

end AaronsonAmbainis
