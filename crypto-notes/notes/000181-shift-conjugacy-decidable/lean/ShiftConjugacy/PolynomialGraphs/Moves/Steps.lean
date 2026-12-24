import ShiftConjugacy.PolynomialGraphs.Moves.Invariance
import ShiftConjugacy.PolynomialGraphs.Linearization
/-!
The one `MatrixClass` that is used: the marked matrices to which a strong shift equivalence leads from a given one.
Markings are compared up to a power of t, because the steps RS → SR and back compose to the shift map.
-/
namespace ShiftConjugacy
open PowerSeries Matrix Moves
noncomputable section
variable {τ ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
  {A : Matrix ι ι ℤ} {L : Matrix κ κ ℤ} {m₀ m₁ : Matrix τ ι Series} {m : Matrix τ κ Series}

theorem SameModRows.intertwine {R : Matrix ι κ ℤ} (h : m₀ ≡ m₁ [ROWS presentationOf A]) (e : A * R = R * L) :
    m₀ * toSeries R ≡ m₁ * toSeries R [ROWS presentationOf L] :=
  h.map (toSeries_polys R) (by
    simp only [presentationOf, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, ← toSeries_mul, e])

/-- A strong shift equivalence from `A` to `L` takes `m₀` to `m`, up to a power of t. -/
def StepsTake (A : Matrix ι ι ℤ) (m₀ : Matrix τ ι Series) (L : Matrix κ κ ℤ) (m : Matrix τ κ Series) : Prop :=
  ∃ (R : Matrix ι κ ℤ) (a c : ℕ), PositiveSteps A L R ∧
    (X ^ a : Series) • (m₀ * toSeries R) ≡ m * toSeries (L ^ c) [ROWS presentationOf L]

theorem StepsTake.refl (hA : Nonneg A) : StepsTake A m₀ A m₀ := ⟨_, 0, 0, .pow hA 0, .of_eq (by simp)⟩

theorem StepsTake.step {R : Matrix κ μ ℤ} {Q : Matrix μ κ ℤ} (h : StepsTake A m₀ (R * Q) m) (hR : Nonneg R)
    (hQ : Nonneg Q) : StepsTake A m₀ (Q * R) (m * toSeries R) := by
  obtain ⟨R₀, a, c, steps, h⟩ := h
  refine ⟨R₀ * R, a, c, Steps.trans steps (.step Q hR hQ rfl rfl), ?_⟩
  have := h.intertwine (Matrix.mul_assoc R Q R)
  rwa [Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← toSeries_mul, ← toSeries_mul,
    pow_intertwine (Matrix.mul_assoc R Q R), toSeries_mul R, ← Matrix.mul_assoc] at this

theorem stepsTake_step_iff {R : Matrix κ μ ℤ} {Q : Matrix μ κ ℤ} (hR : Nonneg R) (hQ : Nonneg Q) :
    StepsTake A m₀ (R * Q) m ↔ StepsTake A m₀ (Q * R) (m * toSeries R) := by
  refine ⟨fun h => h.step hR hQ, fun h => ?_⟩
  obtain ⟨R₀, a, c, steps, h⟩ := h.step hQ hR
  exact ⟨R₀, a, c + 1, steps, by simpa only [pow_succ', toSeries_mul, Matrix.mul_assoc] using h⟩

/-- The marked matrices to which a strong shift equivalence leads from `A`. -/
def Moves.classOf (A : Matrix ι ι ℤ) (m₀ : Matrix τ ι Series) : MatrixClass τ where
  has {κ} _ L m := letI := Classical.decEq κ; StepsTake A m₀ (toInt L) m
  step {κ μ} _ _ R Q m := by
    let := Classical.decEq κ
    let := Classical.decEq μ
    rw [toInt_mul, toInt_mul]
    exact stepsTake_step_iff (nonneg_toInt R) (nonneg_toInt Q)
  congr {κ} _ d L m m' h := by
    rw [Subsingleton.elim (Classical.decEq κ) d]
    exact fun ⟨R, a, c, steps, h'⟩ =>
      ⟨R, a, c, steps, h'.trans (SameModRows.intertwine (A := toInt L) h (pow_mul_comm' _ c).symm)⟩

theorem Moves.classOf_has {κ : Type} [Fintype κ] [d : DecidableEq κ] (L : Matrix κ κ ℕ) (m : Matrix τ κ Series) :
    (classOf A m₀).has L m ↔ StepsTake A m₀ (toInt L) m := by
  obtain rfl := Subsingleton.elim (Classical.decEq κ) d; rfl

/-- Any linearization can be used to test whether a graph belongs to the class. -/
theorem Linearization.holds_iff {N : SeriesMatrix μ} {Z : Matrix μ κ ℤ} (h : Linearization N L Z) (hN : Plain N)
    (m : Matrix τ μ Series) : (classOf A m₀).Holds N m ↔ StepsTake A m₀ L (m * toSeries Z) := by
  obtain ⟨M, U, height, hZ, hM, hU, down, rfl, paths⟩ := h
  obtain ⟨Z, rfl⟩ := hZ.exists_nat
  obtain ⟨M, rfl⟩ := hM.exists_nat
  obtain ⟨U, rfl⟩ := hU.exists_nat
  obtain ⟨ν, _, D, V, M', U', h⟩ := exists_realization (MatrixIn.one.sub hN.polys) hN.nonneg
  have := Classical.decEq ν
  obtain rfl : D = 0 := Matrix.ext fun i j => by
    have := h.coeff_zero i j
    rw [coeff_zero_eq_constantCoeff, hN.const] at this
    exact Int.natCast_eq_zero.1 this.symm
  have down : NoCycles M := ⟨height, fun i j hij => Int.natCast_eq_zero.1 (down i j hij)⟩
  rw [MatrixClass.holds_iff _ hN.acyclic h V (by simp), MatrixClass.returns _ h.1 down m (U' := U) (Z' := Z),
    classOf_has, ← toInt_mul]
  · rfl
  · refine fun k => toInt_injective (Matrix.ext fun i j => ?_)
    rw [toInt_apply, ← h.coeff_succ, paths, toInt_mul, toInt_mul, toInt_pow]

/-- The graph tA consists of unit steps already. -/
theorem linearization_presentationOf (hA : Nonneg A) : Linearization (presentationOf A) A 1 := by
  refine ⟨0, A, 0, .one, .zero, hA, fun _ _ _ => rfl, by simp, fun s i j => ?_⟩
  rw [one_sub_presentationOf, coeff_succ_X_mul, coeff_C]
  cases s <;> simp

end
end ShiftConjugacy
