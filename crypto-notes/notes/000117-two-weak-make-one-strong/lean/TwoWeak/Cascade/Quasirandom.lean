import Shared.Algebra.Representations.Plancherel
import Shared.Algebra.Representations.Young.LeastDimension
import Shared.LinearAlgebra.Frobenius
import Shared.Probability.Basic
import Shared.Quantum.Queries.Degree

/-!
# The symmetric group is quasirandom

This is Step 1 of the proof of Lemma 10.4. Apart from the trivial representation and the sign, the irreducible representations
of the symmetric group on `N ≥ 5` points have dimension at least `N - 1`. A function of mean zero and of degree at most `N - 2`
has no part in those two. By Plancherel's formula, convolution with it shrinks every function by a factor `√(N - 1)`.
-/

noncomputable section
namespace TwoWeak.Cascade
open Equiv Finset Fintype Matrix Shared.Quantum
variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} {f : Perm V → ℝ}

/-- The sign of a permutation is unbiased given all but two of its values. -/
theorem sum_mul_sign (degree : DegreeIn (fun π : Perm V => ⇑π) d f) (low : d + 2 ≤ card V) :
    ∑ π, f π * (Perm.sign π : ℤ) = 0 := by
  induction degree with
  | add _ _ first second => simp only [add_mul, sum_add_distrib, first, second, add_zero]
  | @reads f S small reads =>
    obtain ⟨x, hx, y, hy, ne⟩ := one_lt_card.1 (show 1 < #Sᶜ by rw [card_compl]; omega)
    have unread (π : Perm V) : f (π * swap x y) = f π := reads _ _ fun z hz =>
      congrArg π (swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hz (mem_compl.1 hx)) (ne_of_mem_of_not_mem hz (mem_compl.1 hy)))
    have flipped := Equiv.sum_comp (.mulRight (swap x y)) fun π => f π * (Perm.sign π : ℤ)
    simp [unread, ne] at flipped
    linarith

/-- The squared length of the Fourier transform of `f` at the representation `ρ`. -/
def weight {k : ℕ} (ρ : UnitaryRep (Perm V) (Fin k)) (f : Perm V → ℝ) : ℝ := (ρ.fourier fun π => f π).frobeniusNorm ^ 2

/-- The Fourier transform turns convolution into multiplication. -/
theorem weight_convolution_le {k : ℕ} (ρ : UnitaryRep (Perm V) (Fin k)) (φ f : Perm V → ℝ) :
    (weight ρ fun y => ∑ x, φ x * f (x⁻¹ * y)) ≤ weight ρ φ * weight ρ f := by
  simp only [weight, ← mul_pow]
  push_cast
  rw [← ρ.fourier_mul_fourier (fun π => φ π) fun π => f π]
  exact pow_le_pow_left₀ (frobeniusNorm_nonneg _) (frobeniusNorm_mul_le _ _) 2

variable (large : 5 ≤ card V) (degree : DegreeIn (fun π : Perm V => ⇑π) d f) (low : d + 2 ≤ card V)
  (centred : (unif (Perm V)).ex f = 0)
include large degree low centred

/-- All the weight of `f` is on representations of dimension at least `N - 1`. -/
theorem weight_eq_zero_or_le {k : ℕ} {ρ : UnitaryRep (Perm V) (Fin k)} (irreducible : ρ.IsIrreducible) :
    weight ρ f = 0 ∨ (card V - 1 : ℝ) ≤ k := by
  have scalar (χ : Perm V → ℝ) (acts : ∀ π, ρ π = (χ π : ℂ) • 1) (orthogonal : ∑ π, f π * χ π = 0) : weight ρ f = 0 := by
    have orthogonal : ∑ π, (f π * χ π : ℂ) = 0 := by exact_mod_cast orthogonal
    simp only [weight, UnitaryRep.fourier, acts, smul_smul, ← sum_smul, orthogonal]
    simp
  rcases irreducible.trivial_or_sign_or_le large with trivial | sign | dimension
  · exact .inl (scalar 1 (by simpa using trivial) (by simp [sum_eq_card_mul_ex_unif f, centred]))
  · exact .inl (scalar _ (by simpa using sign) (sum_mul_sign degree low))
  · exact .inr (sub_le_iff_le_add.2 (by exact_mod_cast (by simpa using dimension : card V ≤ k + 1)))

theorem sum_convolution_sq_le (φ : Perm V → ℝ) :
    (card V - 1) * ∑ y, (∑ x, φ x * f (x⁻¹ * y)) ^ 2 ≤ card (Perm V) * (∑ x, φ x ^ 2) * ∑ x, f x ^ 2 := by
  obtain ⟨ι, _, k, ρ, complete⟩ := UnitaryRep.exists_isCompleteFamily (G := Perm V)
  have plancherel (ψ : Perm V → ℝ) : ∑ i, k i * weight (ρ i) ψ = card (Perm V) * ∑ x, ψ x ^ 2 := by
    simpa [weight, frobeniusNorm_sq] using complete.plancherel fun π => ψ π
  have nonneg (ψ : Perm V → ℝ) (i : ι) : 0 ≤ k i * weight (ρ i) ψ := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have flat (i : ι) : (card V - 1) * weight (ρ i) f ≤ card (Perm V) * ∑ x, f x ^ 2 := by
    refine le_trans ?_ ((single_le_sum (fun i _ => nonneg f i) (mem_univ i)).trans_eq (plancherel f))
    rcases weight_eq_zero_or_le large degree low centred (complete.isIrreducible i) with zero | le
    · simp [zero]
    · exact mul_le_mul_of_nonneg_right le (sq_nonneg _)
  have many : (0 : ℝ) ≤ card V - 1 := sub_nonneg.2 (by exact_mod_cast (by omega : 1 ≤ card V))
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 (card_pos (α := Perm V)))
  calc _ = (card V - 1) * ∑ i, k i * weight (ρ i) fun y => ∑ x, φ x * f (x⁻¹ * y) := by rw [plancherel]; ring
    _ ≤ (card V - 1) * ∑ i, k i * (weight (ρ i) φ * weight (ρ i) f) := by gcongr; exact weight_convolution_le _ φ f
    _ = ∑ i, k i * weight (ρ i) φ * ((card V - 1) * weight (ρ i) f) := by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ i, k i * weight (ρ i) φ * (card (Perm V) * ∑ x, f x ^ 2) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (flat i) (nonneg φ i)
    _ = _ := by rw [← sum_mul, plancherel]; ring

/-- The operator with the kernel `f (x y)` has norm at most `‖f‖ / √(N - 1)`. -/
theorem quasirandom (φ : Perm V → ℝ) :
    (card V - 1) * ((unif (Perm V)).ex fun y => ((unif (Perm V)).ex fun x => φ x * f (x * y)) ^ 2) ≤
      ((unif (Perm V)).ex fun x => φ x ^ 2) * (unif (Perm V)).ex fun x => f x ^ 2 := by
  have order : (0 : ℝ) < card (Perm V) := Nat.cast_pos.2 card_pos
  have inverse (ψ : Perm V → ℝ) : ((unif (Perm V)).ex fun x => ψ x⁻¹) = (unif (Perm V)).ex ψ := ex_unif_comp law_inv ψ
  have bound := sum_convolution_sq_le large degree low centred fun x => φ x⁻¹
  simp only [sum_eq_card_mul_ex_unif, inverse fun x => φ x ^ 2, fun y => inverse fun x => φ x * f (x * y), mul_pow,
    Law.ex_const_mul] at bound
  exact le_of_mul_le_mul_left (by linarith) (pow_pos order 3)

end TwoWeak.Cascade
