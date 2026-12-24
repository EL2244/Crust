import AC0OfParities.Mask
import Shared.LinearAlgebra.Rank

/-!
# From the matching to the errors

If half of the inputs could be matched so that partners have opposite values of `f` but the same value of `P`, then `P` would
be wrong on one input of each pair. A `Switch` is the linear counterpart of such a matching (Section 3.1). This file shows
that it forces just as many errors (Section 3.3, and Step 4 of the proof of Lemma 3.1). `OnePart` and `TwoParts` construct it.
-/

noncomputable section

namespace AC0OfParities

open Submodule Module Matrix

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {D : ℕ} {f : Ω → ZMod 2} {T : Matrix Ω Ω ℝ}

/-! ## Operators that preserve a lattice -/

/-- The operators that preserve `M`. In a basis of `M` they would be the matrices with entries in `𝓡`. -/
def integralOn (M : Submodule (𝓡 D) (Ω → ℝ)) : Subring (Matrix Ω Ω ℝ) where
  carrier := {T | ∀ x ∈ M, T *ᵥ x ∈ M}
  zero_mem' _ _ := by simp
  one_mem' _ hx := by simpa using hx
  add_mem' hS hT x hx := by simpa only [add_mulVec] using add_mem (hS x hx) (hT x hx)
  neg_mem' hT x hx := by simpa only [neg_mulVec] using neg_mem (hT x hx)
  mul_mem' hS hT x hx := by simpa only [mulVec_mulVec] using hS _ (hT x hx)

theorem mem_integralOn_span {s : Set (Ω → ℝ)} (h : ∀ x ∈ s, T *ᵥ x ∈ span (𝓡 D) s) : T ∈ integralOn (span (𝓡 D) s) :=
  fun _ hx => (span_le (p := (span (𝓡 D) s).comap (T.mulVecLin.restrictScalars (𝓡 D)))).2 h hx

theorem smul_mem_integralOn {M : Submodule (𝓡 D) (Ω → ℝ)} {r : ℝ} (hr : r ∈ 𝓡 D) (hT : T ∈ integralOn M) : r • T ∈ integralOn M :=
  fun x hx => by simpa only [smul_mulVec] using smul_mem_of_mem hr (hT x hx)

/-- An operator that is the identity modulo `ϖ` on a lattice has full rank. -/
theorem rank_one_add [NeZero D] {M : Submodule (𝓡 D) (Ω → ℝ)} (lattice : M.IsLattice ℝ) (hT : T ∈ integralOn M) :
    (1 + ϖ D • T).rank = Fintype.card Ω := by
  have onto : LinearMap.range (1 + ϖ D • T).mulVecLin = ⊤ := nakayama (D := D) (s := M) (by rwa [span_eq]) fun x hx =>
    ⟨_, subset_span (hT x hx), x, by rw [mulVecLin_apply, add_mulVec, one_mulVec, smul_mulVec]⟩
  rw [Matrix.rank, onto, finrank_top, finrank_fintype_fun_eq_card]

/-! ## Switches -/

/-- Multiplication by the sign of `f`. -/
def J (f : Ω → ZMod 2) : Matrix Ω Ω ℝ := diagonal (asSign f)

theorem J_mul_J (f : Ω → ZMod 2) : J f * J f = 1 := by simp [J, asSign]

omit [Fintype Ω] in
theorem J_eq (f : Ω → ZMod 2) : J f = 1 - (2 : ℝ) • diagonal (asBit f) := by
  ext z z'
  by_cases h : z = z' <;> simp [J, asSign_eq, h]

/-- The operator exchanges the functions supported on `f = 0` with those supported on `f = 1`. -/
def Flips (f : Ω → ZMod 2) (T : Matrix Ω Ω ℝ) : Prop := T * J f = -(J f * T)

theorem Flips.mul_bit (h : Flips f T) : T * diagonal (asBit f) = T - diagonal (asBit f) * T := by
  simp only [Flips, J_eq, mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc] at h
  linear_combination (norm := module) (-1 / 2 : ℝ) • h

/-- A switch that flips `f`, commutes with the functions in `Λ` modulo `c ^ 2`, and leaves over a fraction `q` of the
dimensions. -/
structure Switch (D : ℕ) (c : ℝ) (Λ : Set (Ω → ℝ)) (f : Ω → ZMod 2) (q : ℝ) where
  M : Submodule (𝓡 D) (Ω → ℝ)
  isLattice : M.IsLattice ℝ
  /-- The paper's `∂`, which follows the arrows of the matching. -/
  d : Matrix Ω Ω ℝ
  /-- This follows the arrows backwards. -/
  σ : Matrix Ω Ω ℝ
  /-- What is at neither end of an arrow. -/
  leftover : Matrix Ω Ω ℝ
  d_mul_d : d * d = 0
  homotopy : d * σ + σ * d + leftover = 1
  rank_leftover : (leftover.rank : ℝ) / Fintype.card Ω = q
  d_flips : Flips f d
  σ_flips : Flips f σ
  d_mem : d ∈ integralOn M
  σ_mem : σ ∈ integralOn M
  bit_mem : diagonal (asBit f) ∈ integralOn M
  nearly_commutes : ∀ p ∈ Λ, diagonal p ∈ integralOn M ∧ (c ^ 2)⁻¹ • (d * diagonal p - diagonal p * d) ∈ integralOn M

namespace Switch

variable {Λ : Set (Ω → ℝ)} {c q : ℝ} (s : Switch D c Λ f q)

theorem J_mem : J f ∈ integralOn s.M := by
  rw [J_eq, two_smul]
  exact sub_mem (one_mem _) (add_mem s.bit_mem s.bit_mem)

/-- The change of basis by `1 + ∂ / c`. -/
def conjugate (T : Matrix Ω Ω ℝ) : Matrix Ω Ω ℝ := (1 + c⁻¹ • s.d) * T * (1 - c⁻¹ • s.d)

theorem conjugate_eq (T : Matrix Ω Ω ℝ) :
    s.conjugate T = T + c⁻¹ • (s.d * T - T * s.d) + s.d * (c ^ 2)⁻¹ • (s.d * T - T * s.d) := by
  simp only [conjugate, add_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, ← mul_assoc, s.d_mul_d, zero_mul]
  module

/-- The members of `Λ` still preserve the lattice, since we divide by `c` at most twice. -/
theorem conjugate_mem (hc : c ∈ 𝓡 D) (ne : c ≠ 0) {p : Ω → ℝ} (hp : p ∈ Λ) : s.conjugate (diagonal p) ∈ integralOn s.M := by
  obtain ⟨mem, commutator⟩ := s.nearly_commutes p hp
  rw [conjugate_eq, show c⁻¹ = c * (c ^ 2)⁻¹ by field_simp, ← smul_smul]
  exact add_mem (add_mem mem (smul_mem_integralOn hc commutator)) (mul_mem s.d_mem commutator)

/-- The hard function acquires the denominator `c` on every arrow. -/
theorem conjugate_bit : s.conjugate (diagonal (asBit f)) = diagonal (asBit f) + c⁻¹ • (J f * s.d) := by
  have commutator : s.d * diagonal (asBit f) - diagonal (asBit f) * s.d = J f * s.d := by
    rw [s.d_flips.mul_bit, J_eq, sub_mul, one_mul, smul_mul_assoc]
    module
  rw [conjugate_eq, commutator, mul_smul_comm, ← mul_assoc, s.d_flips]
  simp [mul_assoc, s.d_mul_d]

variable {κ : ℕ} {P : Ω → ℝ}

/-- In the new basis, `c (f - P)` is `J ∂` modulo `ϖ`. So `∂` is congruent to an operator whose rank is at most the number of
errors. -/
theorem exists_congruent (s : Switch D (ϖ D ^ (κ + 1)) Λ f q) (hP : ϖ D ^ κ • P ∈ Λ) :
    ∃ Y ∈ integralOn s.M, (s.d + ϖ D • Y).rank ≤ (diagonal (asBit f - P)).rank := by
  have ne : ϖ D ^ (κ + 1) ≠ 0 := pow_ne_zero _ ϖ_ne_zero
  let Y := J f * (ϖ D ^ κ • diagonal (asBit f) - s.conjugate (diagonal (ϖ D ^ κ • P)))
  have linear : s.conjugate (diagonal (asBit f - P)) = s.conjugate (diagonal (asBit f)) - s.conjugate (diagonal P) := by
    rw [conjugate, conjugate, conjugate, ← sub_mul, ← mul_sub, diagonal_sub]
    rfl
  have scale : s.conjugate (diagonal (ϖ D ^ κ • P)) = ϖ D ^ κ • s.conjugate (diagonal P) := by
    simp only [conjugate, diagonal_smul, mul_smul_comm, smul_mul_assoc]
  have eq : s.d + ϖ D • Y = ϖ D ^ (κ + 1) • J f * s.conjugate (diagonal (asBit f - P)) := by
    simp only [Y, linear, scale, conjugate_bit, mul_sub, mul_add, smul_mul_assoc, mul_smul_comm, ← mul_assoc, J_mul_J, one_mul,
      inv_smul_smul₀ ne]
    module
  refine ⟨Y, mul_mem s.J_mem (sub_mem (smul_mem_integralOn (ϖ_pow_mem κ) s.bit_mem) (s.conjugate_mem (ϖ_pow_mem _) ne hP)), ?_⟩
  rw [eq]
  exact (rank_mul_le_right _ _).trans ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))

/-- **There is an error for every arrow.** -/
theorem pr_eq_bit_le [NeZero D] [Nonempty Ω] (s : Switch D (ϖ D ^ (κ + 1)) Λ f q) (hP : ϖ D ^ κ • P ∈ Λ) :
    ((unif Ω).pr fun z => P z = asBit f z) ≤ 1 / 2 + q / 2 := by
  obtain ⟨Y, hY, errors⟩ := s.exists_congruent hP
  set X := s.d + ϖ D • Y with hX
  have full : (X * s.σ + s.σ * X + s.leftover).rank = Fintype.card Ω := by
    rw [← rank_one_add s.isLattice (add_mem (mul_mem hY s.σ_mem) (mul_mem s.σ_mem hY)), ← s.homotopy, hX]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    congr 1
    module
  have count : Fintype.card Ω ≤ 2 * (diagonal (asBit f - P)).rank + s.leftover.rank := by
    linarith [rank_add_le (X * s.σ + s.σ * X) s.leftover, rank_add_le (X * s.σ) (s.σ * X), rank_mul_le_left X s.σ,
      rank_mul_le_right s.σ X]
  have := (one_le_div (Nat.cast_pos.2 Fintype.card_pos)).2 (Nat.cast_le (α := ℝ).2 count)
  rw [Nat.cast_add, add_div, s.rank_leftover, Nat.cast_mul, mul_div_assoc, Nat.cast_ofNat] at this
  rw [pr_eq_eq_one_sub_rank]
  linarith

end Switch

end AC0OfParities
