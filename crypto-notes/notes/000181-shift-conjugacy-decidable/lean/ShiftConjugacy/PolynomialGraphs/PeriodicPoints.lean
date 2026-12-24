import ShiftConjugacy.PolynomialGraphs.WithoutPositivity
import ShiftConjugacy.PolynomialGraphs.IntegerMatrices
/-!
The paper reads the orbit counts off det N, by (3.1). Here they are read off its logarithmic derivative, which is a
trace and counts the periodic points. Like the determinant, it is not changed by words or by isolated vertices, and its
low coefficients depend only on the short edges.
-/
namespace ShiftConjugacy
open PowerSeries Matrix Finset Filter
noncomputable section
variable {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
variable {N N' x P Q : SeriesMatrix ι} {M : SeriesMatrix κ} {M' : SeriesMatrix μ}

/-- `t d/dt`. -/
def tDeriv : Series →+ Series := .mk' (fun x => X * d⁄dX x) (by simp [mul_add])

theorem coeff_tDeriv (x : Series) (k : ℕ) : coeff k (tDeriv x) = k * coeff k x := by
  cases k <;> simp [tDeriv, coeff_derivative, Int.mul_comm]

theorem tDeriv_mul (x y : Series) : tDeriv (x * y) = tDeriv x * y + x * tDeriv y := by simp [tDeriv]; ring

@[simp] theorem tDeriv_one : tDeriv 1 = 0 := by simp [tDeriv]

theorem map_tDeriv_mul (A : Matrix ι κ Series) (B : Matrix κ μ Series) :
    (A * B).map tDeriv = A.map tDeriv * B + A * B.map tDeriv :=
  Matrix.ext fun i j => by simp [Matrix.mul_apply, tDeriv_mul, sum_add_distrib]

@[simp] theorem map_tDeriv_one : (1 : SeriesMatrix ι).map tDeriv = 0 :=
  Matrix.ext fun i j => by simp [Matrix.one_apply, apply_ite tDeriv]

/-- The series -t (det N)' / det N. Its coefficient k counts the points of period k. -/
def periodicPoints (N : SeriesMatrix ι) : Series := -trace (N⁻¹ * N.map tDeriv)

theorem periodicPoints_mul (h : IsUnit N.det) (h' : IsUnit N'.det) :
    periodicPoints (N * N') = periodicPoints N + periodicPoints N' := by
  simp only [periodicPoints, Matrix.mul_inv_rev, map_tDeriv_mul, mul_add, trace_add, neg_add, mul_assoc,
    nonsing_inv_mul_cancel_left _ _ h]
  rw [trace_mul_comm N'⁻¹]
  simp only [mul_assoc, mul_nonsing_inv _ h', mul_one]

theorem WordWith.periodicPoints_eq {p : Series → Prop} (h : WordWith p P) : periodicPoints P = 0 := by
  induction h with
  | one => simp [periodicPoints]
  | @step i j a P hij ha hP ih =>
    have : (𝐞 i j a).map tDeriv = single i j (tDeriv a) := by rw [transvection, Matrix.map_add _ tDeriv.map_add]; simp
    rw [periodicPoints_mul (WordWith.letter (p := p) hij ha).unit hP.unit, ih, periodicPoints, this, letter_inv hij]
    simp [trace_mul_single, letter_apply, hij, hij.symm]

theorem periodicPoints_pad (h : IsUnit N.det) (e : ι ↪ κ) : periodicPoints (pad e N) = periodicPoints N := by
  have h0 : (inclusion e).map tDeriv = 0 := Matrix.ext fun i j => by simp [inclusion, apply_ite tDeriv]
  have : (pad e N).map tDeriv = inclusion e * N.map tDeriv * (inclusion e)ᵀ := by
    rw [pad, Matrix.map_add _ tDeriv.map_add, map_tDeriv_mul, map_tDeriv_mul, transpose_map, h0,
      Matrix.map_sub _ tDeriv.map_sub]; simp
  rw [periodicPoints, pad_inv h, this, ← Matrix.mul_assoc, ← Matrix.mul_assoc, pad_mul_inclusion, trace_mul_comm,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, inclusion_cancel, one_mul, periodicPoints]

/-- Elimination keeps the numbers of periodic points, whatever the signs on the way. -/
theorem RelatedByWords.periodicPoints_eq {τ : Type} {m : Matrix τ ι Series} {m' : Matrix τ κ Series}
    (h : RelatedByWords N m M m') (hN : IsUnit N.det) (hM : IsUnit M.det) : periodicPoints M = periodicPoints N := by
  obtain ⟨ν, _, _, e, e', P, Q, hP, hQ, h, -⟩ := h
  rw [← periodicPoints_pad hM e', h, periodicPoints_mul (by rw [det_mul]; exact hP.unit.mul (pad_unit hN e)) hQ.unit,
    periodicPoints_mul hP.unit (pad_unit hN e), hP.periodicPoints_eq, hQ.periodicPoints_eq, periodicPoints_pad hN,
      zero_add, add_zero]

/-- Edges of length at least `n` do not affect the shorter periods. -/
theorem periodicPoints_congr {n : ℕ} {E : SeriesMatrix ι} (hN : IsUnit N.det) (hN' : IsUnit N'.det)
    (h : N' = N + (X ^ n : Series) • E) :
    X ^ n ∣ periodicPoints N' - periodicPoints N := by
  obtain ⟨E', hE⟩ := inv_congr hN hN' h
  have : ∀ i j, X ^ n ∣ tDeriv (X ^ n * E i j) := fun i j => X_pow_dvd_iff.2 fun k hk => by
    rw [coeff_tDeriv, X_pow_dvd_iff.1 (dvd_mul_right _ _) k hk, mul_zero]
  choose F hF using this
  have hd : N'.map tDeriv = N.map tDeriv + (X ^ n : Series) • of F := Matrix.ext fun i j => by simp [h, hF]
  refine ⟨-trace (N⁻¹ * of F + E' * N'.map tDeriv), ?_⟩
  simp only [periodicPoints, hE, hd, mul_add, add_mul, Matrix.smul_mul, Matrix.mul_smul, trace_add, trace_smul,
    smul_eq_mul]
  ring

/-- Below degree `k0`, the series `p` counts the periodic points of a system with `o d` orbits of each length `d`. -/
def CountsOrbits (p : Series) (o : ℕ → ℕ) (k0 : ℕ) : Prop :=
  ∀ k, 1 ≤ k → k < k0 → coeff k p = ∑ d ∈ k.divisors, (d * o d : ℤ)

/-- Below some length `k0 > q` the graph has `o d` orbits of each length `d`, and from there on the first returns φ to
one vertex have every length. -/
def HoldsOrbits (W : SeriesMatrix ι) (o : ℕ → ℕ) (q : ℕ) : Prop :=
  ∃ (k0 : ℕ) (v : ι) (φ : Series), q < k0 ∧ CountsOrbits (periodicPoints W) o k0 ∧ W⁻¹ v v * (1 - φ) = 1 ∧
    ∀ k, k0 ≤ k → 0 < coeff k φ

theorem HoldsOrbits.pad {o : ℕ → ℕ} {q : ℕ} (h : HoldsOrbits N o q) (hN : Acyclic N) (e : ι ↪ κ) :
    HoldsOrbits (pad e N) o q := by
  obtain ⟨k0, v, φ, h⟩ := h
  exact ⟨k0, e v, φ, by rw [periodicPoints_pad hN.unit, pad_inv hN.unit, pad_apply]; exact h⟩

/-- For an integer matrix these are the traces of its powers. -/
theorem coeff_periodicPoints (A : Matrix ι ι ℤ) {k : ℕ} (hk : 1 ≤ k) :
    coeff k (periodicPoints (presentationOf A)) = trace (A ^ k) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have e : (presentationOf A).map tDeriv = -(1 - presentationOf A) := by
    nth_rewrite 1 [← sub_sub_cancel 1 (presentationOf A)]
    rw [Matrix.map_sub _ tDeriv.map_sub, map_tDeriv_one, zero_sub, neg_inj]
    ext i j k
    simp only [Matrix.map_apply, one_sub_presentationOf, coeff_tDeriv, coeff_mul_C, coeff_X]
    split_ifs with h <;> simp [h]
  rw [periodicPoints, e, mul_neg, trace_neg, neg_neg, pow_succ]
  simp only [trace, diag_apply, Matrix.mul_apply, one_sub_presentationOf, map_sum, ← mul_assoc, coeff_mul_C,
    coeff_succ_mul_X, coeff_presentationOf_inv]

end
end ShiftConjugacy
