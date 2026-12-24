import FeistelBeyondBirthday.Degree.Polynomials
import Shared.Algebra.Groups.PermCounting

/-! # Splitting a polynomial into its terms

A polynomial of degree `t` is a sum of terms, one for each set `I` of `t` plaintexts. The terms are not unique, and they can be chosen
so that their squared norms add up to at most the squared norm of the polynomial.

The paper gets this from the representations of the symmetric group, by counting Young tableaux. Here is a direct argument. Let
`E_I` be the conditional mean given the ciphertexts of `I`, and let `S` be the sum of the projections `E_I`. By symmetry `S` commutes
with each `E_I`, and therefore `S E_I ≥ E_I` and `S² ≥ S`. So solve `P = S Q`, and take the terms `E_I Q`. -/

noncomputable section
namespace FeistelBeyondBirthday
open Equiv Finset Function Shared.Quantum
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {t : ℕ} {I : Finset V} {P Q : Perm V → ℝ}

/-- The mean of `P` over the permutations that agree with a given one on `I`. -/
def condMean (I : Finset V) : (Perm V → ℝ) →ₗ[ℝ] (Perm V → ℝ) where
  toFun P σ := 𝔼 π ∈ {π : Perm V | ∀ x ∈ I, π x = σ x}, P π
  map_add' _ _ := funext fun _ => expect_add_distrib ..
  map_smul' _ _ := funext fun _ => (mul_expect ..).symm

theorem condMean_apply (I : Finset V) (P : Perm V → ℝ) (σ : Perm V) :
    condMean I P σ = (∑ π with ∀ x ∈ I, π x = σ x, P π) / (Fintype.card V - #I).factorial := by
  have count := Perm.card_filter_forall_mem_apply_eq I (x := id) (y := σ) (by simp)
  simp only [id, image_id] at count
  exact count ▸ expect_eq_sum_div_card ..

/-! ## The conditional mean is an orthogonal projection -/

theorem readsOnly_condMean (I : Finset V) (P : Perm V → ℝ) : ReadsOnly (fun π : Perm V => ⇑π) I (condMean I P) :=
  fun σ σ' same => by
    rw [condMean_apply, condMean_apply, filter_congr fun π _ => forall₂_congr fun x hx => by
      rw [show σ x = σ' x from same x hx]]

theorem condMean_eq_self (h : ReadsOnly (fun π : Perm V => ⇑π) I P) : condMean I P = P := funext fun σ =>
  (expect_congr rfl fun π hπ => h π σ (mem_filter.1 hπ).2).trans (expect_const ⟨σ, by simp⟩ _)

theorem condMean_condMean (I : Finset V) (P : Perm V → ℝ) : condMean I (condMean I P) = condMean I P :=
  condMean_eq_self (readsOnly_condMean I P)

theorem condMean_dotProduct (I : Finset V) (P Q : Perm V → ℝ) : condMean I P ⬝ᵥ Q = P ⬝ᵥ condMean I Q := by
  simp only [dotProduct, condMean_apply, sum_filter, sum_div, sum_mul, mul_sum]
  refine sum_comm.trans (sum_congr rfl fun π _ => sum_congr rfl fun σ _ => ?_)
  simp only [eq_comm (a := π _)]
  split_ifs <;> ring

theorem dotProduct_condMean_self (I : Finset V) (P : Perm V → ℝ) : P ⬝ᵥ condMean I P = condMean I P ⬝ᵥ condMean I P := by
  rw [condMean_dotProduct I P, condMean_condMean]

/-! ## Symmetry under renaming the plaintexts -/

/-- The conditional mean shuffles the plaintexts outside `I`. -/
theorem condMean_eq_shuffle (I : Finset V) (P : Perm V → ℝ) : condMean I P =
    ((Fintype.card V - #I).factorial : ℝ)⁻¹ • ∑ τ : Perm V with ∀ x ∈ I, τ x = x, fun σ => P (σ * τ) := funext fun σ => by
  rw [condMean_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, inv_mul_eq_div, sum_filter, sum_filter,
    ← Equiv.sum_comp (Equiv.mulLeft σ)]
  simp

theorem condMean_mem_polynomials (I : Finset V) (hP : P ∈ polynomials V t) : condMean I P ∈ polynomials V t :=
  condMean_eq_shuffle I P ▸ Submodule.smul_mem _ _ (Submodule.sum_mem _ fun τ _ => mul_right_mem_polynomials hP τ)

theorem condMean_mem_perp (I : Finset V) (hP : P ∈ (polynomials V t).perp) : condMean I P ∈ (polynomials V t).perp :=
  Submodule.mem_perp.2 fun Q hQ => condMean_dotProduct I Q P ▸ Submodule.mem_perp.1 hP _ (condMean_mem_polynomials I hQ)

/-- The sum `S` of the conditional means over all sets of `t` plaintexts. -/
def sumOfMeans (V : Type) [Fintype V] [DecidableEq V] (t : ℕ) : (Perm V → ℝ) →ₗ[ℝ] (Perm V → ℝ) :=
  ∑ I ∈ powersetCard t univ, condMean I

theorem sumOfMeans_apply (P : Perm V → ℝ) : sumOfMeans V t P = ∑ I ∈ powersetCard t univ, condMean I P :=
  LinearMap.sum_apply _ _ _

theorem sumOfMeans_mul_right (P : Perm V → ℝ) (τ : Perm V) :
    sumOfMeans V t (fun σ => P (σ * τ)) = fun σ => sumOfMeans V t P (σ * τ) := funext fun σ => by
  simp only [sumOfMeans_apply, Finset.sum_apply]
  refine (sum_equiv τ.finsetCongr (fun I => by simp) fun I _ => ?_).symm
  simp only [condMean_apply, sum_filter, finsetCongr_apply, card_map, forall_mem_map]
  rw [← Equiv.sum_comp (Equiv.mulRight τ)]
  rfl

theorem sumOfMeans_condMean (I : Finset V) (P : Perm V → ℝ) :
    sumOfMeans V t (condMean I P) = condMean I (sumOfMeans V t P) := by
  simp only [condMean_eq_shuffle, map_smul, map_sum, sumOfMeans_mul_right]

/-! ## The terms -/

theorem dotProduct_sumOfMeans (Q : Perm V → ℝ) :
    Q ⬝ᵥ sumOfMeans V t Q = ∑ I ∈ powersetCard t univ, condMean I Q ⬝ᵥ condMean I Q := by
  simp only [sumOfMeans_apply, dotProduct_sum, dotProduct_condMean_self]

/-- `S ≥ E_I`. -/
theorem le_dotProduct_sumOfMeans (hI : I ∈ powersetCard t univ) (Q : Perm V → ℝ) :
    condMean I Q ⬝ᵥ condMean I Q ≤ Q ⬝ᵥ sumOfMeans V t Q := by
  rw [dotProduct_sumOfMeans]
  exact single_le_sum (f := fun I => condMean I Q ⬝ᵥ condMean I Q) (fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _) hI

/-- `S² ≥ S`. -/
theorem sum_condMean_sq_le (Q : Perm V → ℝ) :
    ∑ I ∈ powersetCard t univ, condMean I Q ⬝ᵥ condMean I Q ≤ sumOfMeans V t Q ⬝ᵥ sumOfMeans V t Q := by
  conv_rhs => lhs; rw [sumOfMeans_apply]
  rw [sum_dotProduct]
  refine sum_le_sum fun I hI => ?_
  have := le_dotProduct_sumOfMeans hI (condMean I Q)
  rwa [sumOfMeans_condMean, ← condMean_dotProduct I _ (sumOfMeans V t Q), condMean_condMean] at this

/-- The polynomials of degree `t + 1` that are orthogonal to those of degree `t`. -/
abbrev homogeneous (V : Type) [Fintype V] [DecidableEq V] (t : ℕ) : Submodule ℝ (Perm V → ℝ) :=
  polynomials V (t + 1) ⊓ (polynomials V t).perp

theorem eq_zero_of_sumOfMeans (hQ : Q ∈ homogeneous V t) (zero : sumOfMeans V (t + 1) Q = 0) : Q = 0 := by
  suffices ∀ P ∈ polynomials V (t + 1), P ⬝ᵥ Q = 0 from dotProduct_self_eq_zero.1 (this Q hQ.1)
  intro P hP
  induction hP with
  | @add P P' _ _ h h' => exact (add_dotProduct P P' Q).trans (by rw [h, h', add_zero])
  | @reads P I hI reads =>
    obtain lt | eq := hI.lt_or_eq
    · exact Submodule.mem_perp.1 hQ.2 P (DegreeIn.reads I (by omega) reads)
    · have le := le_dotProduct_sumOfMeans (mem_powersetCard.2 ⟨subset_univ I, eq⟩) Q
      rw [zero, dotProduct_zero] at le
      rw [← condMean_eq_self reads, condMean_dotProduct,
        dotProduct_self_eq_zero.1 (le.antisymm (sum_nonneg fun _ _ => mul_self_nonneg _)), dotProduct_zero]

/-- **A homogeneous polynomial is a sum of terms whose squared norms add up to at most its own.** -/
theorem exists_terms (hP : P ∈ homogeneous V t) : ∃ Q ∈ (polynomials V t).perp,
    P = ∑ I ∈ powersetCard (t + 1) univ, condMean I Q ∧
      ∑ I ∈ powersetCard (t + 1) univ, condMean I Q ⬝ᵥ condMean I Q ≤ P ⬝ᵥ P := by
  have invariant (Q) (hQ : Q ∈ homogeneous V t) : sumOfMeans V (t + 1) Q ∈ homogeneous V t := by
    rw [sumOfMeans_apply]
    exact Submodule.sum_mem _ fun I _ => ⟨condMean_mem_polynomials I hQ.1, condMean_mem_perp I hQ.2⟩
  have injective : Injective ((sumOfMeans V (t + 1)).restrict invariant) :=
    (injective_iff_map_eq_zero _).2 fun Q h => Subtype.ext (eq_zero_of_sumOfMeans Q.2 (congrArg Subtype.val h))
  obtain ⟨Q, hQ⟩ := LinearMap.injective_iff_surjective.1 injective ⟨P, hP⟩
  obtain rfl : sumOfMeans V (t + 1) Q = P := congrArg Subtype.val hQ
  exact ⟨Q, Q.2.2, sumOfMeans_apply _, sum_condMean_sq_le _⟩

end FeistelBeyondBirthday
