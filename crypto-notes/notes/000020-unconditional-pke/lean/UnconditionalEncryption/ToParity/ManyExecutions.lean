import UnconditionalEncryption.Degree.Bias
import UnconditionalEncryption.Degree.Rows

/-!
# The parity of many keys

Given their tables, the executions are independent, so the bias of a parity of their keys is a product. Write each factor as its
part of high degree plus a small error, and expand. The terms with few parts of high degree are negligible, and in the others the
degrees add up. So the degree grows linearly with the number of keys, while the error falls exponentially.
-/

noncomputable section
namespace UnconditionalEncryption
open Finset Cube

variable {ι T C : Type} [Fintype ι]

/-- The product of one family for each execution, as a family on all the messages and all the tables. -/
def product (D : ι → Family T C) : Family (ι → T) (ι × C) := fun t b => ∏ i, D i (t i) fun c => b (i, c)

theorem keyBias_parity {Ω : Type} [Finite Ω] [Nonempty Ω] (τ : (C → ZMod 2) → Ω → T) (κ : (C → ZMod 2) → Ω → ZMod 2)
    (ζ : ι → ZMod 2) :
    keyBias (fun b (ω : ι → Ω) i => τ (fun c => b (i, c)) (ω i)) (fun b ω => ζ ⬝ᵥ fun i => κ (fun c => b (i, c)) (ω i)) =
      product fun i => keyBias τ fun b ω => ζ i * κ b ω := by
  classical
  funext t b
  refine (Law.ex_congr _ fun ω => ?_).trans (ex_unif_prod _)
  rw [Fintype.prod_ite_zero, ← bitSign_sum]
  simp only [funext_iff, dotProduct]

variable [DecidableEq ι]

/-- Expanding a product of sums. The set `s` says where the first summand is taken. -/
theorem prod_add_eq_sum (f g : ι → ℝ) : ∏ i, (f i + g i) = ∑ s : Finset ι, ∏ i, if i ∈ s then f i else g i := by
  rw [Fintype.prod_add]
  refine sum_congr rfl fun s _ => ?_
  rw [← prod_mul_prod_compl s, prod_congr rfl fun i mem => ite_eq_left mem, prod_congr rfl fun i mem => ite_eq_right (mem_compl.1 mem)]

theorem product_eq_sum (D ψ : ι → Family T C) :
    product D = ∑ s : Finset ι, product fun i => if i ∈ s then ψ i else D i - ψ i := by
  funext t b
  simp only [Finset.sum_apply, product, ite_apply, Pi.sub_apply]
  rw [← prod_add_eq_sum]
  simp only [add_sub_cancel]

/-- A Chernoff bound for the terms with fewer than `ℓ` first summands. -/
theorem sum_few_le {f g : ι → ℝ} (f_nonneg : ∀ i, 0 ≤ f i) (g_nonneg : ∀ i, 0 ≤ g i) (ℓ : ℕ) :
    (∑ s : Finset ι with #s < ℓ, ∏ i, if i ∈ s then f i else g i) ≤ 32 ^ ℓ * ∏ i, (f i / 32 + g i) := by
  have nonneg (s : Finset ι) : 0 ≤ ∏ i, if i ∈ s then f i / 32 else g i :=
    prod_nonneg fun i _ => by split_ifs; exacts [div_nonneg (f_nonneg i) (by norm_num), g_nonneg i]
  have rescale (s : Finset ι) : (∏ i, if i ∈ s then f i else g i) = 32 ^ #s * ∏ i, if i ∈ s then f i / 32 else g i := by
    rw [← prod_const, ← Fintype.prod_ite_mem s, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by split_ifs <;> ring
  rw [prod_add_eq_sum, mul_sum]
  refine (sum_le_sum fun s few => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun s _ _ => mul_nonneg (by positivity) (nonneg s))
  rw [rescale]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (mem_filter.1 few).2.le) (nonneg s)

variable [Fintype T] [Fintype C]

theorem familyNorm_product (D : ι → Family T C) : familyNorm (product D) = ∏ i, familyNorm (D i) := by
  simp only [familyNorm, product, abs_prod]
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun t _ => ex_prod_rows fun i b => |D i (t i) b|

/-- If `3ℓ` of the factors need degree `d` up to the error 1/16, the product needs degree `ℓ d` up to the error `16⁻ˡ`. -/
theorem needsDegree_product {D : ι → Family T C} {hard : Finset ι} {ℓ : ℕ} {d : ℝ} (nonneg : 0 ≤ d) (many : 3 * ℓ ≤ #hard)
    (norm : ∀ i, familyNorm (D i) ≤ 1) (degree : ∀ i ∈ hard, NeedsDegree (D i) (1 / 16) d) :
    NeedsDegree (product D) ((1 / 16) ^ ℓ) (ℓ * d) := by
  -- In the other factors, the part of high degree is taken to be 0.
  have parts (i : ι) : ∃ ψ : Family T C, (familyNorm ψ / 32 + familyNorm (D i - ψ) ≤ if i ∈ hard then 1 / 8 else 1) ∧
      ∀ t ξ, hammingNorm ξ < d → coeffAt (ψ t) ξ = 0 := by
    split_ifs with mem
    · obtain ⟨ψ, close, high⟩ := degree i mem
      exact ⟨ψ, by linarith [familyNorm_le_add (D i) ψ, norm i], high⟩
    · exact ⟨0, by simpa using norm i, fun t ξ _ => by simp [coeffAt]⟩
  choose ψ small high using parts
  let term (s : Finset ι) := product fun i => if i ∈ s then ψ i else D i - ψ i
  refine ⟨∑ s : Finset ι with ¬#s < ℓ, term s, ?close, fun t ξ low => ?high⟩
  case close =>
    rw [product_eq_sum D ψ, ← sum_filter_add_sum_filter_not univ (fun s : Finset ι => #s < ℓ), add_sub_cancel_right]
    calc familyNorm (∑ s : Finset ι with #s < ℓ, term s)
        ≤ ∑ s : Finset ι with #s < ℓ, ∏ i, if i ∈ s then familyNorm (ψ i) else familyNorm (D i - ψ i) :=
          (familyNorm_sum_le _ _).trans_eq (by simp only [term, familyNorm_product, apply_ite familyNorm])
      _ ≤ 32 ^ ℓ * ∏ i, (familyNorm (ψ i) / 32 + familyNorm (D i - ψ i)) :=
          sum_few_le (fun _ => familyNorm_nonneg _) (fun _ => familyNorm_nonneg _) ℓ
      _ ≤ 32 ^ ℓ * ∏ i, if i ∈ hard then 1 / 8 else 1 :=
          mul_le_mul_of_nonneg_left (prod_le_prod₀
            (fun i _ => by linarith [familyNorm_nonneg (ψ i), familyNorm_nonneg (D i - ψ i)])
            fun i _ => small i) (by positivity)
      _ ≤ 32 ^ ℓ * (1 / 8) ^ (3 * ℓ) := by
          rw [Fintype.prod_ite_mem, prod_const]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) many) (by positivity)
      _ = (1 / 16) ^ ℓ := by rw [pow_mul, ← mul_pow]; norm_num
  case high =>
    rw [Finset.sum_apply, sum_fn, coeffAt_sum]
    refine sum_eq_zero fun s enough => ?_
    obtain ⟨i, mem, light⟩ : ∃ i ∈ s, (hammingNorm fun c => ξ (i, c)) < d := by
      by_contra none
      have heavy : #s * d ≤ hammingNorm ξ := le_hammingNorm_of_rows fun i mem => not_lt.1 fun light => none ⟨i, mem, light⟩
      have : (ℓ : ℝ) ≤ #s := Nat.cast_le.2 (not_lt.1 (mem_filter.1 enough).2)
      linarith [mul_le_mul_of_nonneg_right this nonneg]
    refine (coeffAt_prod_rows (fun i => (if i ∈ s then ψ i else D i - ψ i) (t i)) ξ).trans (prod_eq_zero (mem_univ i) ?_)
    rw [ite_eq_left mem]
    exact high i _ _ light

end UnconditionalEncryption
