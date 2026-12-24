import ShiftConjugacy.PolynomialGraphs.Linearization
/-!
# Companion matrices and Toeplitz matrices

The residues are defined for integer matrices, and words act on polynomial ones. This file passes between the two.

Let N be a polynomial matrix with N(0) = I. Its companion matrix is the operator v ↦ (v - N v(0)) / t on the columns of
degree less than D. As a graph, it is I - N with the edges cut into unit steps. The vertex (s, i) lies at level s above
i. A path climbs from i one level at a time, and falls from level s to level 0 along an edge of length s + 1.

If P N = N' P(0), then multiplication by P carries the operator of N to that of N'. Its matrix is a Toeplitz matrix.
-/
namespace ShiftConjugacy.Companion
open PowerSeries Matrix Finset Filter
noncomputable section
variable {ι κ μ : Type} {D E : ℕ}

/-- Every entry is a polynomial of degree less than `D`. -/
def DegreeLT (D : ℕ) (F : Matrix ι κ Series) : Prop := ∀ i j d, D ≤ d → coeff d (F i j) = 0

/-- An integer matrix as a matrix of constant series. -/
def ofInt (R : Matrix ι κ ℤ) : Matrix ι κ Series := R.map (C : ℤ →+* Series)

/-- F(0). -/
def atZero (F : Matrix ι κ Series) : Matrix ι κ Series := F.map ((C : ℤ →+* Series).comp constantCoeff)

/-- The coordinates of the columns of `F`. -/
def coeffs (D : ℕ) (F : Matrix ι κ Series) : Matrix (Fin D × ι) κ ℤ := of fun p j => coeff p.1 (F p.2 j)

/-- The basis t^s e_i, for s < D, as the columns of a matrix. -/
def monomials (D : ℕ) (ι : Type) [DecidableEq ι] : Matrix ι (Fin D × ι) Series :=
  of fun i p => if i = p.2 then X ^ p.1.1 else 0

/-- (F - N F(0)) / t. -/
def advance [Fintype ι] (N : SeriesMatrix ι) (F : Matrix ι κ Series) : Matrix ι κ Series :=
  (F - N * atZero F).map fun x => PowerSeries.mk fun d => coeff (d + 1) x

/-- The matrix of v ↦ (v - N v(0)) / t, on the columns of degree less than `D`. -/
def companion [Fintype ι] [DecidableEq ι] (D : ℕ) (N : SeriesMatrix ι) := coeffs D (advance N (monomials D ι))

/-- The matrix of v ↦ P v, from the columns of degree less than `D` to the columns modulo t^E. -/
def toeplitz [Fintype ι] [DecidableEq ι] (E D : ℕ) (P : Matrix κ ι Series) := coeffs E (P * monomials D ι)

variable {F F' : Matrix ι κ Series} {N : SeriesMatrix ι}

theorem DegreeLT.mono (h : DegreeLT D F) (le : D ≤ E) : DegreeLT E F := fun i j d hd => h i j d (le.trans hd)

theorem eventually_degreeLT [Fintype ι] [Fintype κ] (h : MatrixIn polys F) : ∀ᶠ D in atTop, DegreeLT D F :=
  eventually_all.2 fun i => eventually_all.2 fun j => eventually_forall_ge_atTop.2 (mem_polys.1 (h i j))

theorem atZero_apply (i : ι) (j : κ) : atZero F i j = C (constantCoeff (F i j)) := rfl

@[simp] theorem atZero_mul [Fintype κ] (G : Matrix κ μ Series) : atZero (F * G) = atZero F * atZero G := Matrix.map_mul

@[simp] theorem atZero_one [DecidableEq ι] : atZero (1 : SeriesMatrix ι) = 1 := map_one_matrix _

@[simp] theorem atZero_ofInt (R : Matrix ι κ ℤ) : atZero (ofInt R) = ofInt R :=
  Matrix.ext fun _ _ => congrArg C (constantCoeff_C _)

@[simp] theorem atZero_atZero : atZero (atZero F) = atZero F := atZero_ofInt (F.map constantCoeff)

theorem polys_atZero : MatrixIn polys (atZero F) := fun _ _ => C_mem_polys _

theorem coeff_mul_ofInt [Fintype κ] (R : Matrix κ μ ℤ) (d : ℕ) (i : ι) (j : μ) :
    coeff d ((F * ofInt R) i j) = ∑ l, coeff d (F i l) * R l j := by
  simp only [Matrix.mul_apply, map_sum, ofInt, Matrix.map_apply, coeff_mul_C]

theorem coeffs_mul [Fintype κ] (R : Matrix κ μ ℤ) : coeffs D F * R = coeffs D (F * ofInt R) :=
  Matrix.ext fun _ _ => (coeff_mul_ofInt ..).symm

variable [DecidableEq ι]

theorem coeff_monomials (d : ℕ) (i : ι) (p : Fin D × ι) :
    coeff d (monomials D ι i p) = if i = p.2 ∧ d = p.1 then 1 else 0 := by
  by_cases h : i = p.2 <;> simp [monomials, h, coeff_X_pow]

theorem degreeLT_monomials (h : D ≤ E) : DegreeLT E (monomials D ι) :=
  fun i p d hd => by rw [coeff_monomials, ite_eq_right (by omega)]

theorem polys_monomials : MatrixIn polys (monomials D ι) := fun _ _ => ite_mem' (pow_mem X_mem_polys _) (zero_mem _)

variable [Fintype ι]

theorem coeff_monomials_mul (d : ℕ) (i : ι) (j : κ) :
    coeff d ((monomials D ι * ofInt (coeffs D F)) i j) = if d < D then coeff d (F i j) else 0 := by
  simp only [coeff_mul_ofInt, coeff_monomials]
  split_ifs with h
  · rw [Fintype.sum_eq_single (⟨d, h⟩, i) fun p hp => by
      rw [ite_eq_right fun e => hp (Prod.ext (Fin.ext e.2.symm) e.1.symm), zero_mul]]
    simp [coeffs]
  · exact sum_eq_zero fun p _ => by rw [ite_eq_right (by omega), zero_mul]

theorem DegreeLT.monomials_mul (h : DegreeLT D F) : monomials D ι * ofInt (coeffs D F) = F := by
  ext i j d
  rw [coeff_monomials_mul, ite_eq_left_iff]
  exact fun hd => (h i j d (not_lt.1 hd)).symm

/-! ## The operator -/

theorem smul_advance (hN : atZero N = 1) : (X : Series) • advance N F = F - N * atZero F := by
  ext i j (_ | d)
  · have := congrArg constantCoeff (congrFun₂ (show atZero (N * atZero F) = atZero F by simp [hN]) i j)
    simp only [atZero_apply, constantCoeff_C] at this
    simp [this]
  · simp [advance]

omit [DecidableEq ι] in
theorem advance_eq (h : (X : Series) • F' = F - N * atZero F) : advance N F = F' := by
  ext i j d; simp [advance, ← h]

theorem degreeLT_advance (hN : DegreeLT (D + 1) N) : DegreeLT D (advance N (monomials D ι)) := fun i p d hd => by
  have := coeff_mul_ofInt (F := N) ((monomials D ι).map constantCoeff) (d + 1) i p
  simp only [hN i _ (d + 1) (by omega), zero_mul, sum_const_zero] at this
  rw [advance, Matrix.map_apply, coeff_mk, Matrix.sub_apply, map_sub, degreeLT_monomials le_rfl i p _ (by omega),
    sub_eq_zero]
  exact this.symm

theorem companion_mul (hN : atZero N = 1) (h : DegreeLT D F) : companion D N * coeffs D F = coeffs D (advance N F) := by
  rw [companion, coeffs_mul]
  refine congrArg _ (advance_eq ?_).symm
  rw [← Matrix.smul_mul, smul_advance hN, Matrix.sub_mul, Matrix.mul_assoc, h.monomials_mul, ← atZero_ofInt,
    ← atZero_mul, h.monomials_mul]

/-- The edges of the companion matrix: a fall to level 0, or a climb by one level. -/
theorem companion_apply (p q : Fin D × ι) :
    companion D N p q =
      if q.1.1 = 0 then -coeff (p.1 + 1) (N p.2 q.2) else if p.2 = q.2 ∧ p.1 + 1 = q.1.1 then 1 else 0 := by
  have : coeff _ ((N * atZero (monomials D ι)) _ _) = _ :=
    coeff_mul_ofInt ((monomials D ι).map constantCoeff) (p.1 + 1) p.2 q
  rw [companion, coeffs, of_apply, advance, Matrix.map_apply, coeff_mk, Matrix.sub_apply, map_sub, this]
  simp only [Matrix.map_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_monomials]
  by_cases h : q.1.1 = 0
  · simp [h]
  · simp [h, Ne.symm h]

/-! ## Multiplication -/

theorem toeplitz_apply (P : Matrix κ ι Series) (p : Fin E × κ) (q : Fin D × ι) :
    toeplitz E D P p q = if q.1.1 ≤ p.1 then coeff (p.1 - q.1.1) (P p.2 q.2) else 0 := by
  simp [toeplitz, coeffs, monomials, Matrix.mul_apply, coeff_mul_X_pow']

theorem toeplitz_mul (P : Matrix μ ι Series) (h : DegreeLT D F ∨ E ≤ D) :
    toeplitz E D P * coeffs D F = coeffs E (P * F) := by
  rw [toeplitz, coeffs_mul, Matrix.mul_assoc]
  rcases h with h | h
  · rw [h.monomials_mul]
  ext p j
  change coeff p.1 ((P * (monomials D ι * ofInt (coeffs D F))) p.2 j) = coeff p.1 ((P * F) p.2 j)
  simp only [Matrix.mul_apply (M := P), map_sum, coeff_mul_range, coeff_monomials_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [ite_eq_left (by omega)]

/-- Toeplitz matrices multiply as the polynomials do, unless the cut in the middle loses something. -/
theorem toeplitz_comp [Fintype κ] [DecidableEq κ] {E' : ℕ} (P' : Matrix μ κ Series) {P : Matrix κ ι Series}
    (h : DegreeLT E (P * monomials D ι) ∨ E' ≤ E) : toeplitz E' E P' * toeplitz E D P = toeplitz E' D (P' * P) :=
  (toeplitz_mul P' h).trans (congrArg _ (Matrix.mul_assoc ..).symm)

/-- A polynomial matrix with constant term I. Its coefficients may have either sign. -/
structure Normal (N : SeriesMatrix ι) : Prop where
  polynomial : MatrixIn polys N
  const : atZero N = 1

/-- **If P N = N' P(0), the Toeplitz matrix of P intertwines the companion matrices.** -/
theorem companion_mul_toeplitz [Fintype κ] [DecidableEq κ] {N' : SeriesMatrix κ} {P : Matrix κ ι Series} (hN : Normal N)
    (hN' : Normal N') (eq : P * N = N' * atZero P) (hD : DegreeLT (D + 1) N) (hE : DegreeLT E (P * monomials D ι)) :
    companion E N' * toeplitz E D P = toeplitz E D P * companion D N := by
  have commutes : advance N' (P * monomials D ι) = P * advance N (monomials D ι) := advance_eq <| by
    rw [← Matrix.mul_smul, smul_advance hN.const, Matrix.mul_sub, ← Matrix.mul_assoc, eq, atZero_mul, Matrix.mul_assoc]
  calc companion E N' * toeplitz E D P
    _ = coeffs E (advance N' (P * monomials D ι)) := companion_mul hN'.const hE
    _ = coeffs E (P * advance N (monomials D ι)) := by rw [commutes]
    _ = toeplitz E D P * companion D N := (toeplitz_mul P (.inl (degreeLT_advance hD))).symm

/-- The operator divides by t. -/
theorem companion_pow_mul_smul (hN : atZero N = 1) {m : ℕ} (h : DegreeLT D F) (le : D + m ≤ E) :
    companion E N ^ m * coeffs E ((X ^ m : Series) • F) = coeffs E F := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Matrix.mul_assoc, companion_mul hN, advance_eq (F' := (X ^ m : Series) • F), ih (by omega)]
    · rw [show atZero ((X ^ (m + 1) : Series) • F) = 0 from Matrix.ext (by simp [atZero_apply]), smul_smul, pow_succ']
      simp
    · intro i j d hd
      rw [Matrix.smul_apply, smul_eq_mul, coeff_X_pow_mul', h i j _ (by omega), ite_self]

/-- It is nilpotent on the multiples of N. -/
theorem companion_pow_mul_multiple (hN : atZero N = 1) (hD : DegreeLT D N) {m : ℕ} (h : DegreeLT m F) (le : D + m ≤ E) :
    companion E N ^ m * coeffs E (N * F) = 0 := by
  induction m generalizing F with
  | zero =>
    obtain rfl : F = 0 := by ext i j d; exact h i j d d.zero_le
    ext; simp [coeffs]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_assoc, companion_mul hN, advance_eq (F' := N * advance 1 F), ih _ (by omega)]
    · intro i j d hd
      simp only [advance, Matrix.one_mul, Matrix.map_apply, coeff_mk, Matrix.sub_apply, map_sub, atZero_apply, coeff_C]
      simp [h i j (d + 1) (by omega)]
    · rw [← Matrix.mul_smul, smul_advance atZero_one]; simp [Matrix.mul_sub, hN]
    · intro i j d hd
      simp only [Matrix.mul_apply, map_sum, coeff_mul_range]
      refine sum_eq_zero fun l _ => sum_eq_zero fun s _ => ?_
      by_cases hs : D ≤ s
      · rw [hD i l s hs, zero_mul]
      · rw [h l j _ (by omega), mul_zero]

end
end ShiftConjugacy.Companion
