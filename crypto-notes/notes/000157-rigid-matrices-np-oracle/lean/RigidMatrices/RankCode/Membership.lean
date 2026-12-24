import RigidMatrices.RankCode.Words
import RigidMatrices.RankCode.Weights

/-!
# The membership test

A matrix with `β` diagonals is a codeword if each diagonal lists the values of a polynomial of low degree.
Multiplication by `β` columns of a Vandermonde matrix turns the diagonals into columns, and the parity checks of the
Reed–Solomon code can then be applied from the left. The result has fewer entries than the band has. This small saving
is what the test is for.
-/

noncomputable section

namespace RigidMatrices.RankCode

open Finset

variable {L : Type} [Field L] {ω : L} {S β C u v : ℕ} {μ : ℕ → L} {M : Matrix ℕ ℕ L}

/-- The matrix whose first `S - C` rows and `β` columns the test inspects. -/
def syndrome (ω : L) (S β : ℕ) (μ : ℕ → L) (M : Matrix ℕ ℕ L) : Matrix ℕ ℕ L :=
  mulBelow S (scaledVandermonde ω 1 μ) (mulBelow (S + β) M (scaledVandermonde ω⁻¹ 1 1))

/-- The first `S` rows of `M` lie on the diagonals `0, …, β - 1`. -/
def Banded (S β : ℕ) (M : Matrix ℕ ℕ L) : Prop := ∀ u < S, ∀ v < S + β, v < u ∨ u + β ≤ v → M u v = 0

namespace Banded

/-- A banded matrix is the sum of its diagonals. -/
theorem apply_eq (h : Banded S β M) (hu : u < S) (hv : v < S + β) :
    M u v = ∑ j ∈ range β, if u + j = v then M u (u + j) else 0 := by
  by_cases off : v < u ∨ u + β ≤ v
  · rw [h u hu v hv off, sum_eq_zero fun j hj => ite_eq_right (by have := mem_range.1 hj; omega)]
  · obtain ⟨j, rfl⟩ : ∃ j, v = u + j := ⟨v - u, by omega⟩
    simp [show j < β by omega]

/-- Up to a power of `ω`, a column of the product with the Vandermonde matrix is a combination of the diagonals. -/
theorem column (h : Banded S β M) (ne : ω ≠ 0) (hu : u < S) (y : ℕ) : ∑ j ∈ range β, M u (u + j) * (ω⁻¹ ^ y) ^ j =
    ω ^ (u * y) * mulBelow (S + β) M (scaledVandermonde ω⁻¹ 1 1) u y := by
  rw [mulBelow_apply, sum_congr (s₁ := range (S + β)) rfl fun v hv => by rw [h.apply_eq hu (mem_range.1 hv), sum_mul],
    sum_comm, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have inside : u + j < S + β := by have := mem_range.1 hj; omega
  have cancel : ω ^ (u * y) * ω⁻¹ ^ (u * y) = 1 := by rw [← mul_pow, mul_inv_cancel₀ ne, one_pow]
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_range, ite_eq_left inside, scaledVandermonde_apply, Pi.one_apply]
  generalize ω⁻¹ = θ at cancel ⊢
  linear_combination (-(M u (u + j) * (θ ^ y) ^ j)) * cancel

/-- If each diagonal lists the values of a polynomial of degree less than `z`, the matrix is a word. -/
theorem word {ι : Type} {I : Finset ι} {z : ℕ} (h : Banded S β M) (c : ℕ → ι → L) (e : ι → ℕ) (low : ∀ t ∈ I, e t < z)
    (diagonals : ∀ u < S, ∀ j < β, M u (u + j) = ∑ t ∈ I, c j t * ω ^ (u * e t)) :
    Word ω S (fun i j => i < z ∧ j < β) M := by
  refine Word.congr (M := ∑ j ∈ range β, ∑ t ∈ I, c j t • pauli ω (e t) j)
    (.sum fun j hj => .sum fun t ht => .term _ ⟨low t ht, mem_range.1 hj⟩) fun u hu v hv => ?_
  rw [h.apply_eq hu (by omega)]
  simp only [Matrix.sum_apply, Matrix.smul_apply, pauli_apply, smul_eq_mul]
  refine sum_congr rfl fun j hj => ?_
  split_ifs
  · exact diagonals u hu j (mem_range.1 hj)
  · simp

end Banded

/-- **A banded matrix that passes the test is a word.** -/
theorem word_of_syndrome (ne : ω ≠ 0) (powers : DistinctPowers ω S) (detects : Detects ω S (S - 1) μ) (le : β ≤ S)
    (banded : Banded S β M) (passes : ∀ x, x + C < S → ∀ y < β, syndrome ω S β μ M x y = 0) :
    Word ω S (fun i j => i < β + C ∧ j < β) M := by
  -- Each column of the product with the Vandermonde matrix has low degree.
  choose! c columns using fun y (hy : y < β) => detects.low_degree powers (C := C)
    (g := fun u => mulBelow (S + β) M (scaledVandermonde ω⁻¹ 1 1) u y) fun x hx => by
      simpa only [syndrome, mulBelow_apply (S := S), scaledVandermonde_apply, Pi.one_apply, one_mul]
        using passes x hx y hy
  -- Each diagonal is a combination of these columns.
  choose w hw using exists_weights (range β) (fun y => ω⁻¹ ^ y) fun y hy y' hy' e =>
    powers y ((mem_range.1 hy).trans_le le) y' ((mem_range.1 hy').trans_le le) (by simpa using e)
  refine banded.word (I := range β ×ˢ range C) (fun j t => w j t.1 * c t.1 t.2) (fun t => t.1 + t.2)
    (fun t ht => by simp only [mem_product, mem_range] at ht; omega) fun u hu j hj => ?_
  calc M u (u + j)
    _ = ∑ j' ∈ range β, M u (u + j') * ∑ y ∈ range β, w j y * (ω⁻¹ ^ y) ^ j' := by
      rw [sum_congr rfl fun j' hj' => by rw [hw j j' (by simpa using hj')]]
      simp [hj]
    _ = ∑ y ∈ range β, w j y * ∑ j' ∈ range β, M u (u + j') * (ω⁻¹ ^ y) ^ j' := by
      simp only [mul_sum, mul_left_comm (M u _)]
      exact sum_comm
    _ = _ := by
      rw [sum_product]
      refine sum_congr rfl fun y hy => ?_
      rw [banded.column ne hu, columns y (mem_range.1 hy) u hu, mul_sum, mul_sum]
      exact sum_congr rfl fun i _ => by ring

/-- **Words pass the test**, if their exponents of `x` lie between `β` and `C`. -/
theorem Word.syndrome_eq_zero (h : Word ω (S + β) (fun i j => β ≤ i ∧ i < C ∧ j < β) M) (ne : ω ≠ 0)
    (detects : Detects ω S (S - 1) μ) {x y : ℕ} (hx : x + C < S) (hy : y < β) : syndrome ω S β μ M x y = 0 := by
  induction h with
  | zero => simp [syndrome, mulBelow_apply]
  | add _ _ h h' =>
    simp only [syndrome, mulBelow_apply, Matrix.add_apply, add_mul, sum_add_distrib, mul_add] at h h' ⊢
    rw [h, h', add_zero]
  | congr _ e h =>
    refine Eq.trans ?_ h
    exact mulBelow_congr (fun _ _ => rfl) fun u hu => mulBelow_congr (e u (by omega)) fun _ _ => rfl
  | @term a i j e =>
    obtain ⟨i, rfl⟩ : ∃ i', i = y + i' := ⟨i - y, by omega⟩
    calc _ = a * ω⁻¹ ^ (j * y) * ∑ u ∈ range S, μ u * ω ^ (u * (x + i)) := by
          rw [syndrome, mulBelow_apply, mul_sum]
          refine sum_congr rfl fun u hu => ?_
          have cancel : ω ^ (u * y) * ω⁻¹ ^ (u * y) = 1 := by rw [← mul_pow, mul_inv_cancel₀ ne, one_pow]
          rw [mulBelow_pauli_left (by have := mem_range.1 hu; omega)]
          simp only [scaledVandermonde_apply, Pi.one_apply]
          generalize ω⁻¹ = θ at cancel ⊢
          linear_combination (a * θ ^ (j * y) * μ u * ω ^ (u * (x + i))) * cancel
      _ = 0 := by rw [detects _ (by omega), ite_eq_right (by omega), mul_zero]

end RigidMatrices.RankCode
