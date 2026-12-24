import MatchingSDP.Formulations.Basic
import MatchingSDP.Formulations.Duality
import Shared.LinearAlgebra.PositiveMatrices

/-!
# A formulation is a proof (Lemma 5.2)

A formulation of size `r` gives a psd factorization of size `r + 1` of any slack matrix. Duality needs a positive
definite feasible point. The paper gets one by restricting all matrices to the range of a feasible `Y₀` of largest rank.
Here `Y₀` is the average of the feasible points that matter, and we substitute `Y = √Y₀ Z √Y₀`. This keeps the order of
the matrices and makes `Z = 1` feasible.
-/

namespace MatchingSDP

open Matrix

section
variable {m κ : Type} [Fintype m] [DecidableEq m]

/-- A psd matrix below a multiple of `Y₀` has its range in that of `Y₀`, so it has the form `√Y₀ Z √Y₀`. -/
theorem exists_eq_sqrt_conj {Y Y₀ : Matrix m m ℝ} {c : ℝ} (hY : Y.PosSemidef) (h₀ : Y₀.PosSemidef)
    (le : (c • Y₀ - Y).PosSemidef) : ∃ Z : Matrix m m ℝ, Z.PosSemidef ∧ Y₀.sqrt * Z * Y₀.sqrt = Y := by
  -- `N` is the pseudo-inverse of `√Y₀`, and `Q` is the projection on its kernel.
  let N := cfc (fun x : ℝ => (√x)⁻¹) Y₀
  let Q := cfc (fun x : ℝ => 1 - √x * (√x)⁻¹) Y₀
  have h := h₀.isHermitian
  have hQ : Q.PosSemidef := h.posSemidef_cfc fun _ => sub_nonneg.2 mul_inv_le_one
  have left : Y₀.sqrt * N = 1 - Q := by
    rw [show Q = _ from h.cfc_sub .., h.cfc_one, h.cfc_mul, sub_sub_cancel, h₀.sqrt_eq_cfc]
  have right : N * Y₀.sqrt = 1 - Q := by rw [← left, h₀.sqrt_eq_cfc, cfc_commute_cfc]
  have kills₀ : Y₀ * Q = 0 := by
    rw [h.self_mul_cfc, ← h.cfc_zero]
    refine h₀.cfc_congr fun x hx => ?_
    obtain rfl | pos := hx.eq_or_lt
    · simp
    · simp [(Real.sqrt_pos.2 pos).ne']
  have orthogonal : (Y * Q).trace = 0 :=
    (hY.trace_mul_nonneg hQ).antisymm' (by simpa [sub_mul, kills₀] using le.trace_mul_nonneg hQ)
  have YQ : Y * Q = 0 := (hY.trace_mul_eq_zero_iff hQ).1 orthogonal
  have QY : Q * Y = 0 := (hQ.trace_mul_eq_zero_iff hY).1 ((trace_mul_comm ..).trans orthogonal)
  refine ⟨Nᴴ * Y * N, hY.conjTranspose_mul_mul_same N, ?_⟩
  calc Y₀.sqrt * (Nᴴ * Y * N) * Y₀.sqrt = Y₀.sqrt * N * Y * (N * Y₀.sqrt) := by
        simp only [show Nᴴ = N from isHermitian_cfc .., Matrix.mul_assoc]
    _ = Y := by simp [left, right, sub_mul, mul_sub, YQ, QY]

/-- Finitely many feasible points can be written as `R Z R` with `Z` psd, where `R R` is feasible too. -/
theorem exists_strictly_feasible [Finite κ] [Nonempty κ] {L : AffineSubspace ℝ (Matrix m m ℝ)}
    {Y : κ → Matrix m m ℝ} (mem : ∀ j, Y j ∈ L) (psd : ∀ j, (Y j).PosSemidef) :
    ∃ R : Matrix m m ℝ, Rᴴ = R ∧ R * R ∈ L ∧ ∀ j, ∃ Z : Matrix m m ℝ, Z.PosSemidef ∧ R * Z * R = Y j := by
  classical
  have := Fintype.ofFinite κ
  have pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  let Y₀ := ∑ j, (Fintype.card κ : ℝ)⁻¹ • Y j
  have h₀ : Y₀.PosSemidef := posSemidef_sum _ fun j _ => (psd j).smul (inv_nonneg.2 pos.le)
  refine ⟨Y₀.sqrt, conjTranspose_sqrt _, ?_, fun j => exists_eq_sqrt_conj (c := Fintype.card κ) (psd j) h₀ ?_⟩
  · rw [h₀.sqrt_mul_self]
    exact L.convex.sum_mem (fun _ _ => inv_nonneg.2 pos.le) (by simp) fun j _ => mem j
  · simp only [Y₀, Finset.smul_sum, smul_inv_smul₀ pos.ne']
    rw [← Finset.sum_erase_eq_sub (Finset.mem_univ j)]
    exact posSemidef_sum _ fun k _ => psd k

end

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {ι κ : Type} {K : Set E} {r r' : ℕ}

/-- Psd rank is subadditive: take direct sums of the factors. -/
theorem HasPsdFactorization.add {S S' : Matrix ι κ ℝ} (h : HasPsdFactorization S r) (h' : HasPsdFactorization S' r') :
    HasPsdFactorization (S + S') (r + r') := by
  obtain ⟨A, B, hA, hB, hS⟩ := h
  obtain ⟨A', B', hA', hB', hS'⟩ := h'
  let e : Fin (r + r') ≃ Fin r ⊕ Fin r' := finSumFinEquiv.symm
  refine ⟨fun i => (fromBlocks (A i) 0 0 (A' i)).submatrix e e, fun j => (fromBlocks (B j) 0 0 (B' j)).submatrix e e,
    fun i => (posSemidef_fromBlocks_zero_iff.2 ⟨hA i, hA' i⟩).submatrix e,
    fun j => (posSemidef_fromBlocks_zero_iff.2 ⟨hB j, hB' j⟩).submatrix e, fun i j => ?_⟩
  rw [submatrix_mul_equiv, fromBlocks_multiply, trace, ← e.symm.sum_comp]
  simp [hS, hS', trace]

variable [Finite κ]

/-- **Lemma 5.2.** If `K` has a formulation of size `r`, then the slacks of valid inequalities `s i ≥ 0` at points
`x j` of `K` form a matrix of psd rank at most `r + 1`. -/
theorem HasFormulation.hasPsdFactorization (h : HasFormulation K r) (s : ι → E →ᵃ[ℝ] ℝ) (x : κ → E)
    (valid : ∀ i, ∀ y ∈ K, 0 ≤ s i y) (mem : ∀ j, x j ∈ K) :
    HasPsdFactorization (of fun i j => s i (x j)) (r + 1) := by
  obtain _ | _ := isEmpty_or_nonempty κ
  · exact ⟨0, 0, fun _ => .zero, fun _ => .zero, fun _ => isEmptyElim⟩
  obtain ⟨_, ψ, ⟨L, rfl⟩, rfl⟩ := h
  choose Y feasible lifts using mem
  -- Substitute `Y = R Z R`, and apply duality to the program in `Z`.
  obtain ⟨R, symm, one, conj⟩ := exists_strictly_feasible (fun j => (feasible j).1) fun j => (feasible j).2
  choose Z hZ conj using conj
  let subst := (LinearMap.mulLeftRight ℝ (R, R)).toAffineMap
  choose A μ hA hμ certificate using fun i =>
    exists_certificate (L := L.comap subst) (s := (s i).comp (ψ.comp subst)) (by simpa [subst] using one)
      fun Z hZ psd => valid i _ ⟨R * Z * R, ⟨hZ, by simpa only [symm] using psd.conjTranspose_mul_mul_same R⟩, rfl⟩
  have traces : HasPsdFactorization (of fun i j => (A i * Z j).trace) r := ⟨A, Z, hA, hZ, fun _ _ => rfl⟩
  have constants : HasPsdFactorization (of fun i (_ : κ) => μ i) 1 :=
    ⟨fun i => μ i • 1, fun _ => 1, fun i => PosSemidef.one.smul (hμ i), fun _ => .one, by simp⟩
  convert traces.add constants using 1
  ext i j
  simpa [subst, conj, lifts] using certificate i (Z j) (by simpa [subst, conj] using (feasible j).1) (hZ j)

/-- Lemma 5.2 as it is used: a lower bound on the psd rank of a slack matrix, less one, bounds every formulation. -/
theorem PsdRankAtLeast.needsSize {S : Matrix ι κ ℝ} {t : ℝ} (h : PsdRankAtLeast S t) (s : ι → E →ᵃ[ℝ] ℝ) (x : κ → E)
    (valid : ∀ i, ∀ y ∈ K, 0 ≤ s i y) (mem : ∀ j, x j ∈ K)
    (entry : ∀ i j, S i j = s i (x j)) : NeedsSize K (t - 1) := fun r hr => by
  obtain rfl : S = of fun i j => s i (x j) := ext entry
  simpa using h _ (hr.hasPsdFactorization s x valid mem)

end MatchingSDP
