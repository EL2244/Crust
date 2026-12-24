import ShiftConjugacy.PolynomialGraphs.Moves.MatrixClasses
import ShiftConjugacy.PolynomialGraphs.Moves.Recodings
/-!
Cutting the edges of a polynomial graph into unit steps. A *realization* of a matrix A ≥ 0 is a way to do this, written
as in linear systems theory: A = D + t V (I - tM)⁻¹ U. Realizations can be put in parallel and in series, and so by
Horner's rule every polynomial graph has one.
-/
namespace ShiftConjugacy.Moves
open PowerSeries Matrix Finset Filter
noncomputable section
variable {ι κ μ ν : Type}

theorem coeff_zero_split (D : Matrix ι κ ℕ) (B : Matrix ι κ Series) (i j) :
    coeff 0 ((natMatrix D + (X : Series) • B) i j) = D i j := by
  change coeff 0 (C (D i j : ℤ) + X * B i j) = _
  rw [map_add, coeff_zero_C, coeff_zero_X_mul, add_zero]

theorem coeff_succ_split (D : Matrix ι κ ℕ) (B : Matrix ι κ Series) (k i j) :
    coeff (k + 1) ((natMatrix D + (X : Series) • B) i j) = coeff k (B i j) := by
  change coeff (k + 1) (C (D i j : ℤ) + X * B i j) = _
  rw [map_add, coeff_succ_C, coeff_succ_X_mul, zero_add]

variable [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

/-- A = D + t V (I - tM)⁻¹ U, where `M` has no cycle. The edges of length 0 are `D`, and `κ` is the set of unit steps.
Any other edge begins by `V`, goes from step to step by `M`, and ends by `U`. The series `Y` counts the ways to finish
an edge from a given step. -/
def Realization (A : SeriesMatrix ι) (D : Matrix ι ι ℕ) (V : Matrix ι κ ℕ) (M : Matrix κ κ ℕ)
    (U : Matrix κ ι ℕ) : Prop :=
  NoCycles M ∧ ∃ Y : Matrix κ ι Series,
    Y = (X : Series) • (natMatrix U + natMatrix M * Y) ∧ A = natMatrix D + natMatrix V * Y

variable {A A' x : SeriesMatrix ι} {D D' : Matrix ι ι ℕ} {V Z : Matrix ι κ ℕ} {M : Matrix κ κ ℕ} {U : Matrix κ ι ℕ}
  {V' : Matrix ι μ ℕ} {M' : Matrix μ μ ℕ} {U' : Matrix μ ι ℕ}

/-- Taking the first step off every edge gives a realization of (A - D) / t. -/
theorem Realization.tail (h : Realization A D V M U) :
    ∃ B, A = natMatrix D + (X : Series) • B ∧ Realization B (V * U) (V * M) M U := by
  obtain ⟨hM, Y, hY, rfl⟩ := h
  refine ⟨_, ?_, hM, Y, hY, rfl⟩
  conv_lhs => rw [hY]
  simp only [natMatrix_mul, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_assoc]

theorem Realization.coeff_zero (h : Realization A D V M U) (i j) : coeff 0 (A i j) = D i j := by
  obtain ⟨B, rfl, -⟩ := h.tail
  exact coeff_zero_split ..

theorem Realization.coeff_succ [DecidableEq κ] (h : Realization A D V M U) (k i j) :
    coeff (k + 1) (A i j) = ((V * M ^ k * U) i j : ℕ) := by
  induction k generalizing A D V with
  | zero =>
    obtain ⟨B, rfl, hB⟩ := h.tail
    rw [coeff_succ_split, hB.coeff_zero, pow_zero, Matrix.mul_one]
  | succ k ih =>
    obtain ⟨B, rfl, hB⟩ := h.tail
    rw [coeff_succ_split, ih hB, pow_succ', Matrix.mul_assoc V M]

theorem Realization.const_add (h : Realization A D V M U) (E : Matrix ι ι ℕ) :
    Realization (natMatrix E + A) (E + D) V M U := by
  obtain ⟨hM, Y, hY, rfl⟩ := h
  exact ⟨hM, Y, hY, by rw [natMatrix_add, add_assoc]⟩

/-- Constant matrices act on the two ends of the edges. -/
theorem Realization.conj (h : Realization A D V M U) (p : Matrix ν ι ℕ) (q : Matrix ι ν ℕ) :
    Realization (natMatrix p * A * natMatrix q) (p * D * q) (p * V) M (U * q) := by
  obtain ⟨hM, Y, hY, rfl⟩ := h
  refine ⟨hM, Y * natMatrix q, ?_, by simp only [natMatrix_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]⟩
  conv_lhs => rw [hY]
  simp only [natMatrix_mul, Matrix.smul_mul, Matrix.add_mul, Matrix.mul_assoc]

/-- In parallel. -/
theorem Realization.add (h : Realization A D V M U) (h' : Realization A' D' V' M' U') :
    Realization (A + A') (D + D') (fromCols V V') (fromBlocks M 0 0 M') (fromRows U U') := by
  obtain ⟨hM, Y, hY, rfl⟩ := h
  obtain ⟨hM', Y', hY', rfl⟩ := h'
  refine ⟨hM.blocks hM' _, fromRows Y Y', ?_, by rw [natMatrix_add, natMatrix_fromCols, fromCols_mul_fromRows]; abel⟩
  simp only [natMatrix_fromRows, natMatrix_blocks, fromBlocks_mul_fromRows, fromRows_add, fromRows_smul, natMatrix_zero,
    Matrix.zero_mul, add_zero, zero_add]
  rw [← hY, ← hY']

/-- In series. -/
theorem Realization.mul (h : Realization A D V M U) (h' : Realization A' D' V' M' U') :
    Realization (A * A') (D * D') (fromCols V (D * V')) (fromBlocks M (U * V') 0 M') (fromRows (U * D') U') := by
  obtain ⟨hM, Y, hY, rfl⟩ := h
  obtain ⟨hM', Y', hY', e⟩ := h'
  refine ⟨hM.blocks hM' _, fromRows (Y * A') Y', ?_, ?_⟩
  · simp only [natMatrix_fromRows, natMatrix_blocks, fromBlocks_mul_fromRows, fromRows_add, fromRows_smul,
      natMatrix_zero, Matrix.zero_mul, zero_add]
    refine congrArg₂ fromRows ?_ hY'
    conv_lhs => rw [hY, Matrix.smul_mul]
    refine congrArg _ ?_
    simp only [e, natMatrix_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; abel
  · simp only [natMatrix_fromCols, fromCols_mul_fromRows, e, natMatrix_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_assoc]
    abel

variable [DecidableEq ι]

theorem realization_linear (E : Matrix ι ι ℕ) : Realization ((X : Series) • natMatrix E) 0 1 0 E :=
  ⟨.zero, (X : Series) • natMatrix E, by simp, by simp⟩

/-- Every non-negative polynomial matrix has a realization, by induction on the degree. -/
theorem exists_realization (hp : MatrixIn polys A) (hn : EntriesNonneg A) :
    ∃ (κ : Type) (_ : Fintype κ) (D : Matrix ι ι ℕ)
    (V : Matrix ι κ ℕ) (M : Matrix κ κ ℕ) (U : Matrix κ ι ℕ), Realization A D V M U := by
  obtain ⟨K, hK⟩ := exists_degree hp
  clear hp
  induction K generalizing A with
  | zero =>
    obtain rfl : A = (X : Series) • natMatrix 0 := by ext i j k; simp [hK]
    exact ⟨_, _, _, _, _, _, realization_linear 0⟩
  | succ K ih =>
    obtain ⟨B, hB⟩ : ∃ B : SeriesMatrix ι, ∀ k i j, coeff k (B i j) = coeff (k + 1) (A i j) :=
      ⟨of fun i j => PowerSeries.mk fun k => coeff (k + 1) (A i j), fun k i j => by simp⟩
    obtain ⟨κ, _, D, V, M, U, h⟩ :=
      ih (A := B) (fun i j => nonneg_iff_coeff.2 fun k => hB k i j ▸ coeff_nonneg (hn i j) _)
      fun k hk i j => by rw [hB, hK _ (by omega)]
    have e : A = natMatrix (of fun i j => (coeff 0 (A i j)).toNat) +
        (X : Series) • natMatrix (1 : Matrix ι ι ℕ) * B := by
      rw [natMatrix_one, Matrix.smul_mul, Matrix.one_mul]
      ext i j (_ | k)
      · rw [coeff_zero_split, of_apply, Int.toNat_of_nonneg (coeff_nonneg (hn i j) _)]
      · rw [coeff_succ_split, hB]
    rw [e]
    exact ⟨_, _, _, _, _, _, ((realization_linear 1).mul h).const_add _⟩

theorem Realization.noCycles {N : SeriesMatrix ι} (h : Realization (1 - N) D V M U) (hN : Acyclic N) : NoCycles D :=
  hN.imp fun f hf i j hij => by
  have := h.coeff_zero i j
  rw [coeff_zero_eq_constantCoeff, hf i j hij] at this
  omega

/-- In the module of a graph `L`, vertices `J` that lead only to each other, by `M`, and to elements `W`, by `U`, are
equal to t (1 - tM)⁻¹ U W. -/
theorem NoCycles.sameModRows [DecidableEq μ] (hM : NoCycles M) {Y : Matrix κ ι Series}
    (hY : Y = (X : Series) • (natMatrix U + natMatrix M * Y))
    {L : Matrix μ μ ℕ} {J : Matrix κ μ ℕ} {W : Matrix ι μ ℕ} (h : J * L = M * J + U * W) :
    natMatrix J ≡ Y * natMatrix W [ROWS 1 - (X : Series) • natMatrix L] := by
  classical
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = natMatrix J - Y * natMatrix W := ⟨_, rfl⟩
  have once : (X : Series) • natMatrix M * Δ ≡ Δ [ROWS 1 - (X : Series) • natMatrix L] := by
    refine ⟨natMatrix J, natMatrix_polys J, ?_⟩
    conv_lhs => rw [hΔ, hY]
    rw [hΔ, Matrix.mul_sub (natMatrix J), Matrix.mul_smul, ← natMatrix_mul, h]
    simp only [natMatrix_add, natMatrix_mul, Matrix.smul_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_assoc,
      Matrix.mul_one, smul_add, smul_sub]
    abel
  have often (n : ℕ) : (X ^ n : Series) • natMatrix (M ^ n) * Δ ≡ Δ [ROWS 1 - (X : Series) • natMatrix L] := by
    induction n with
    | zero => exact .of_eq (by simp)
    | succ n ih =>
      refine .trans (.of_eq ?_) ((once.mul_left ((natMatrix_polys (M ^ n)).smul (pow_mem X_mem_polys n))).trans ih)
      simp only [pow_succ, natMatrix_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, smul_smul, mul_comm]
  obtain ⟨n, hn⟩ := hM.isNilpotent
  simpa [hn, hΔ] using (often n).symm.add_left (Y * natMatrix W)

/-- So in such a graph, the first steps of the edges of `A` are equal to the whole edges followed by `W`. -/
theorem Realization.sameModRows [DecidableEq μ] (h : Realization A D V M U) {L : Matrix μ μ ℕ} (J : Matrix κ μ ℕ)
    (W : Matrix ι μ ℕ) (leads : J * L = M * J + U * W) :
    natMatrix (D * W + V * J) ≡ A * natMatrix W [ROWS 1 - (X : Series) • natMatrix L] := by
  obtain ⟨hM, Y, hY, rfl⟩ := h
  simpa only [natMatrix_add, natMatrix_mul, Matrix.add_mul, Matrix.mul_assoc] using
    ((hM.sameModRows hY leads).mul_left (natMatrix_polys V)).add_left (natMatrix D * natMatrix W)

end
end ShiftConjugacy.Moves
