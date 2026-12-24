import Mathlib
import Foundations.Bits.Degree
import Foundations.Math.Codes
import Foundations.Extra

/-! For every Boolean function `φ` of `n` bits and `m ≥ 8(n + e)`, there are `m` linear forms `ℓᵢ` and functions
`Θ`, `ψ_T` such that `Θ(α, (αᵢℓᵢ(t) + wᵢ)ᵢ)` equals `φ(t) ∏ᵢ αᵢ` plus the sum over `|T| > e` of `ψ_T(t) ∏_{i∈T} wᵢ
∏_{i∉T} αᵢ` (`exists_decoder`). -/

open scoped Classical

noncomputable section

namespace Pke.NormalForm

open Finset

/-- There exist linear forms `ℓ` and functions `ψ`, `Θ` satisfying the decoder identity for `φ`. -/
theorem exists_decoder {ι : Type} [Fintype ι] {e m : ℕ} (h : 8 * (Fintype.card ι + e) ≤ m)
    (φ : (ι → F2) → F2) :
    ∃ (ℓ : Fin m → (ι → F2) →ₗ[F2] F2) (ψ : Finset (Fin m) → (ι → F2) → F2)
      (Θ : (Fin m → F2) → (Fin m → F2) → F2), ∀ (t : ι → F2) (α w : Fin m → F2),
      Θ α (fun i => α i * ℓ i t + w i) =
        (∏ i, α i) * φ t + ∑ T : Finset (Fin m) with e < #T, ψ T t * (∏ i ∈ T, w i) * ∏ i ∈ Tᶜ, α i := by
  classical
  obtain ⟨ℓ, hℓ⟩ := exists_linearCode h
  obtain ⟨Φ, hΦ⟩ := exists_decoding hℓ φ
  -- `ψ T t` sums `Φ` over all words that coincide with the code word of `t` outside `T`
  let ψ (T : Finset (Fin m)) (t : ι → F2) : F2 := ∑ z, Φ z * ∏ i ∈ Tᶜ, if ℓ i t = z i then 1 else 0
  have hψ (T : Finset (Fin m)) (t : ι → F2) (hT : #T ≤ e) : ψ T t = if T = ∅ then φ t else 0 := by
    have h1 : ψ T t = φ t * ∑ z : Fin m → F2, ∏ i, if i ∈ T then 1 else if ℓ i t = z i then 1 else 0 := by
      rw [mul_sum]
      refine sum_congr rfl fun z _ => ?_
      have hp : (∏ i, if i ∈ T then 1 else if ℓ i t = z i then 1 else 0 : F2) =
          ∏ i ∈ Tᶜ, if ℓ i t = z i then 1 else 0 := by
        rw [prod_ite, prod_const_one, one_mul]
        exact prod_congr (by ext; simp) fun _ _ => rfl
      rw [hp, prod_boole]
      split_ifs with hz
      · rw [hΦ t z ((card_le_card fun i hi => ?_).trans hT)]
        by_contra hi'
        exact (mem_filter.1 hi).2 (hz i (mem_compl.2 hi'))
      · rw [mul_zero, mul_zero]
    rw [h1, ← Fintype.piFinset_univ,
      ← prod_univ_sum (fun _ => univ) fun i a => if i ∈ T then (1 : F2) else if ℓ i t = a then 1 else 0]
    split_ifs with h0
    · simp [h0]
    · obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.2 h0
      rw [prod_eq_zero (mem_univ i), mul_zero]
      simp only [hi, ite_true]
      decide
  -- the polynomial, linear in every pair, whose value at `α = 1` is `Φ`
  refine ⟨ℓ, ψ, fun α b => ∑ z, Φ z * ∏ i, (b i + α i * (z i + 1)), fun t α w => ?_⟩
  have hbit (a y v z : F2) : a * y + v + a * (z + 1) = v + a * if y = z then 1 else 0 := by
    revert a y v z
    decide
  have hexp : ∑ z, Φ z * ∏ i, (α i * ℓ i t + w i + α i * (z i + 1)) =
      ∑ T : Finset (Fin m), ψ T t * (∏ i ∈ T, w i) * ∏ i ∈ Tᶜ, α i := by
    simp only [hbit, Fintype.prod_add, ψ, mul_sum, sum_mul, prod_mul_distrib]
    rw [sum_comm]
    exact sum_congr rfl fun T _ => sum_congr rfl fun z _ => by ring
  refine hexp.trans ?_
  rw [← sum_filter_add_sum_filter_not univ fun T => #T ≤ e]
  congr 1
  · rw [sum_eq_single_of_mem ∅ (by simp) fun T hT h0 => by simp [hψ T t (mem_filter.1 hT).2, h0]]
    simp [hψ ∅ t (Nat.zero_le e), mul_comm]
  · simp only [not_le]

end Pke.NormalForm
