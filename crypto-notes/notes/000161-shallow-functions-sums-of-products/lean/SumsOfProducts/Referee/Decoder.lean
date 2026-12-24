import SumsOfProducts.Knowledge
import Shared.Algebra.Hamming
import Shared.Algebra.Codes.GilbertVarshamov

/-!
# A decoder as a polynomial (Lemmas 7.4 and 7.5)

Suppose that each bit of a codeword is multiplied by a bit `α k` and then disturbed by an error `ε k`. A decoder that
corrects `e` errors can be written as a polynomial that returns any function of the message, times the product of all
the `α k`, plus terms that each have more than `e` errors as factors.
-/

noncomputable section

namespace SumsOfProducts

open Finset

variable {𝒳 κ : Type*} [Fintype κ] {e : ℕ}

/-- A function of the message can be read off any word that is close to the codeword. -/
theorem exists_decoder (φ : 𝒳 → 𝔽₂) (ℓ : 𝒳 → κ → 𝔽₂) (far : ∀ x x', x ≠ x' → 2 * e < hammingDist (ℓ x) (ℓ x')) :
    ∃ decode : (κ → 𝔽₂) → 𝔽₂, ∀ x ξ, hammingDist ξ (ℓ x) ≤ e → decode ξ = φ x := by
  classical
  refine ⟨fun ξ => if h : ∃ x, hammingDist ξ (ℓ x) ≤ e then φ h.choose else 0, fun x ξ near => ?_⟩
  have h : ∃ x, hammingDist ξ (ℓ x) ≤ e := ⟨x, near⟩
  have same : h.choose = x := by
    by_contra ne
    have := (far _ _ ne).trans_le (hammingDist_triangle_left _ _ ξ)
    have := h.choose_spec
    omega
  simp only [dite_eq_left h, same]

/-- **Lemma 7.4**, the decoder identity. -/
theorem decoder_identity [DecidableEq κ] (φ : 𝒳 → 𝔽₂) (ℓ : 𝒳 → κ → 𝔽₂)
    (far : ∀ x x', x ≠ x' → 2 * e < hammingDist (ℓ x) (ℓ x')) :
    ∃ (Θ : (κ → 𝔽₂) → (κ → 𝔽₂) → 𝔽₂) (ψ : Finset κ → 𝒳 → 𝔽₂), ∀ (x : 𝒳) (α ε : κ → 𝔽₂),
      Θ α (fun k => α k * ℓ x k + ε k) =
        φ x * ∏ k, α k + ∑ A : Finset κ with e < #A, ψ A x * ((∏ k ∈ A, ε k) * ∏ k ∈ Aᶜ, α k) := by
  obtain ⟨decode, correct⟩ := exists_decoder φ ℓ far
  -- the test whether `ξ` agrees with the codeword outside `A`
  let agrees (A : Finset κ) (x : 𝒳) (ξ : κ → 𝔽₂) : 𝔽₂ := ∏ k ∈ Aᶜ, (ξ k + ℓ x k + 1)
  have count (A x) : ∑ ξ, agrees A x ξ = if A = ∅ then 1 else 0 := by
    have one : ∀ c : 𝔽₂, ∑ b : 𝔽₂, (b + c + 1) = 1 := by decide
    have two : ∑ _b : 𝔽₂, (1 : 𝔽₂) = 0 := by decide
    have factored : ∑ ξ, agrees A x ξ = ∏ k, ∑ b : 𝔽₂, if k ∈ Aᶜ then b + ℓ x k + 1 else 1 := by
      simp only [prod_univ_sum, Fintype.piFinset_univ, prod_ite_mem, univ_inter, agrees]
    rw [factored]
    obtain rfl | ⟨k, hk⟩ := A.eq_empty_or_nonempty
    · simp [one]
    · rw [ite_eq_right (ne_empty_of_mem hk)]
      exact prod_eq_zero (mem_univ k) (by simp only [mem_compl, hk, not_true_eq_false, ite_false, two])
  have few_errors (A : Finset κ) (x) (small : #A ≤ e) :
      ∑ ξ, decode ξ * agrees A x ξ = φ x * if A = ∅ then 1 else 0 := by
    rw [← count A x, mul_sum]
    refine sum_congr rfl fun ξ _ => ?_
    by_cases h : ∀ k ∉ A, ξ k = ℓ x k
    · rw [correct x ξ ((hammingDist_le_card h).trans small)]
    · obtain ⟨k, hk, ne⟩ : ∃ k ∉ A, ξ k ≠ ℓ x k := by simpa using h
      have differ : ∀ a b : 𝔽₂, a ≠ b → a + b + 1 = 0 := by decide
      rw [show agrees A x ξ = 0 from prod_eq_zero (mem_compl.2 hk) (differ _ _ ne), mul_zero, mul_zero]
  refine ⟨fun α v => ∑ ξ, decode ξ * ∏ k, (v k + α k * (ξ k + 1)), fun A x => ∑ ξ, decode ξ * agrees A x ξ,
    fun x α ε => ?_⟩
  have factor (ξ : κ → 𝔽₂) (k) : α k * ℓ x k + ε k + α k * (ξ k + 1) = ε k + α k * (ξ k + ℓ x k + 1) := by ring
  have expand : ∑ ξ, decode ξ * ∏ k, (ε k + α k * (ξ k + ℓ x k + 1)) =
      ∑ A : Finset κ, (∑ ξ, decode ξ * agrees A x ξ) * ((∏ k ∈ A, ε k) * ∏ k ∈ Aᶜ, α k) := by
    simp only [Fintype.prod_add, mul_sum, sum_mul, prod_mul_distrib, agrees]
    exact sum_comm.trans (sum_congr rfl fun A _ => sum_congr rfl fun ξ _ => by ring)
  simp only [factor]
  rw [expand, ← sum_filter_add_sum_filter_not univ fun A : Finset κ => e < #A, add_comm]
  congr 1
  rw [sum_eq_single ∅]
  · simp [few_errors ∅ x (by simp)]
  · intro A hA ne
    simp [few_errors A x (by simpa using hA), ne]
  · simp

/-- **Lemma 7.5**, the Gilbert–Varshamov bound: a linear code of length `8 (N + e)` for `N` bits corrects `e` errors. -/
theorem exists_linear_code (ι κ : Type*) [Fintype ι] [Fintype κ] (e : ℕ)
    (long : 8 * (Fintype.card ι + e) ≤ Fintype.card κ) :
    ∃ G : ι → κ → 𝔽₂, ∀ x x' : ι → 𝔽₂, x ≠ x' →
      2 * e < hammingDist (fun k => ∑ i, G i k * x i) (fun k => ∑ i, G i k * x' i) := by
  classical
  have volume (N μ : ℕ) (long : 8 * (N + e) ≤ μ) : 2 ^ N * Code.ballVolume 2 μ (2 * e) < 2 ^ (μ + 1) := by
    have ball : (Code.ballVolume 2 μ (2 * e) : ℝ) * (1 / 16) ^ e ≤ (5 / 4) ^ μ := by
      have := Code.ballVolume_mul_pow_le 2 μ (2 * e) (z := 1 / 4) (by norm_num) (by norm_num)
      rwa [pow_mul, show ((1 : ℝ) / 4) ^ 2 = 1 / 16 by norm_num,
        show (1 : ℝ) + (2 - 1 : ℕ) * (1 / 4) = 5 / 4 by norm_num] at this
    suffices (2 : ℝ) ^ N * Code.ballVolume 2 μ (2 * e) ≤ 2 ^ μ from
      lt_of_le_of_lt (by exact_mod_cast this) (Nat.pow_lt_pow_succ (by omega))
    have cancel : (16 : ℝ) ^ e * (1 / 16) ^ e = 1 := by rw [← mul_pow]; norm_num
    calc (2 : ℝ) ^ N * Code.ballVolume 2 μ (2 * e)
        = 2 ^ N * 16 ^ e * (Code.ballVolume 2 μ (2 * e) * (1 / 16) ^ e) := by rw [mul_mul_mul_comm, cancel, mul_one]
      _ ≤ ((8 / 5) ^ 8) ^ N * ((8 / 5) ^ 8) ^ e * (5 / 4) ^ μ := by gcongr <;> norm_num
      _ = (8 / 5) ^ (8 * (N + e)) * (5 / 4) ^ μ := by rw [← pow_add, ← pow_mul]
      _ ≤ (8 / 5) ^ μ * (5 / 4) ^ μ := by gcongr; norm_num
      _ = 2 ^ μ := by rw [← mul_pow]; norm_num
  obtain ⟨G, heavy⟩ := LinearCode.exists_generator_weight 𝔽₂ κ (k := Fintype.card ι) (r := 2 * e)
    (by simpa only [ZMod.card] using volume _ _ long)
  let index := Fintype.equivFin ι
  refine ⟨fun i => G (index i), fun x x' ne => ?_⟩
  refine (heavy (fun j => x (index.symm j) - x' (index.symm j)) fun zero => ne (funext fun i => ?_)).trans_eq ?_
  · simpa [sub_eq_zero] using congrFun zero (index i)
  · rw [hammingDist_eq_hammingNorm_sub]
    refine congrArg hammingNorm (funext fun k => ?_)
    simp only [Matrix.vecMul, dotProduct, Pi.sub_apply, ← sum_sub_distrib]
    exact (Fintype.sum_equiv index _ _ fun i => by rw [Equiv.symm_apply_apply]; ring).symm

end SumsOfProducts
