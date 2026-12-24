import Mathlib

/-! Integer matrices among the rational ones. A rational trace that is a sum of roots of unity is an integer. -/

noncomputable section
namespace WorstCaseEquivalence
open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The integers, as a part of the rationals. -/
abbrev integers : Subring ℚ := ⊥

theorem mul_mem_integers_of_den_dvd {x : ℚ} {N : ℕ} (h : x.den ∣ N) : N * x ∈ integers := by
  obtain ⟨c, rfl⟩ := h
  exact Subring.mem_bot.2 ⟨x.num * c, by push_cast; rw [← Rat.den_mul_eq_num]; ring⟩

/-- An integer matrix, read in the ring `R`. -/
def castMatrix (R : Type) [CommRing R] : Matrix ι ι ℤ →+* Matrix ι ι R := (Int.castRingHom R).mapMatrix

@[simp] theorem castMatrix_apply {R : Type} [CommRing R] (X : Matrix ι ι ℤ) (i j : ι) : castMatrix R X i j = X i j := rfl

/-- The matrices with integer entries, as a part of the rational ones. -/
def integerMatrices : Subring (Matrix ι ι ℚ) := integers.matrix

theorem mem_integerMatrices {X : Matrix ι ι ℚ} : X ∈ integerMatrices ↔ ∃ Y, castMatrix ℚ Y = X := by
  refine ⟨fun h => ?_, fun ⟨Y, h⟩ i j => h ▸ intCast_mem integers (Y i j)⟩
  choose Y hY using fun i j => Subring.mem_bot.1 (h i j)
  exact ⟨of Y, Matrix.ext hY⟩

theorem smul_mem_integerMatrices {c : ℚ} {X : Matrix ι ι ℚ} (hc : c ∈ integers) (hX : X ∈ integerMatrices) :
    c • X ∈ integerMatrices := fun i j => integers.mul_mem hc (hX i j)

theorem smul_mem_integerMatrices_of_dvd {a b : ℕ} {X : Matrix ι ι ℚ} (h : (a : ℚ) • X ∈ integerMatrices) (dvd : a ∣ b) :
    (b : ℚ) • X ∈ integerMatrices := by
  obtain ⟨c, rfl⟩ := dvd
  rw [mul_comm, Nat.cast_mul, mul_smul]
  exact smul_mem_integerMatrices (natCast_mem _ c) h

theorem trace_mem_integers {X : Matrix ι ι ℚ} (hX : X ∈ integerMatrices) : X.trace ∈ integers := sum_mem fun i _ => hX i i

/-- A common denominator of the entries. It is simpler to compute than the least one, `X.den`. -/
def commonDenominator (X : Matrix ι ι ℚ) : ℕ := ∏ p : ι × ι, (X p.1 p.2).den

omit [DecidableEq ι] in
theorem commonDenominator_pos (X : Matrix ι ι ℚ) : 0 < commonDenominator X := Finset.prod_pos fun _ _ => Rat.den_pos _

theorem commonDenominator_smul_mem (X : Matrix ι ι ℚ) : (commonDenominator X : ℚ) • X ∈ integerMatrices :=
  fun i j => mul_mem_integers_of_den_dvd (Finset.dvd_prod_of_mem (fun p : ι × ι => (X p.1 p.2).den) (Finset.mem_univ (i, j)))

/-- A map of finite order, after a projection that commutes with it, satisfies a monic equation over the integers. -/
theorem isIntegral_projection_mul {A : Type} [Ring A] {P T : A} (idem : IsIdempotentElem P) (hT : IsOfFinOrder T)
    (comm : Commute P T) : IsIntegral ℤ (P * T) := by
  refine .of_pow hT.orderOf_pos ?_
  rw [comm.mul_pow, pow_orderOf_eq_one, mul_one, idem.pow_eq hT.orderOf_pos.ne']
  exact ⟨.X ^ 2 - .X, by monicity!, by simp [Polynomial.eval₂_sub, sq P, idem.eq]⟩

/-- **A rational matrix that satisfies such an equation has an integer trace,** since its eigenvalues are algebraic integers. -/
theorem trace_mem_integers_of_isIntegral {X : Matrix ι ι ℚ} (h : IsIntegral ℤ X) : X.trace ∈ integers := by
  suffices IsIntegral ℤ X.trace from Subring.mem_bot.2 (IsIntegrallyClosed.isIntegral_iff.1 this)
  obtain ⟨p, monic, root⟩ := map_isIntegral_int (algebraMap ℚ ℂ).mapMatrix h
  rw [← isIntegral_algebraMap_iff (B := ℂ), AddMonoidHom.map_trace, trace_eq_sum_roots_charpoly]
  refine .multiset_sum fun μ hμ => ⟨p, monic, ?_⟩
  have mem := spectrum.subset_polynomial_aeval _ (p.map (algebraMap ℤ ℂ))
    ⟨μ, mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots hμ), rfl⟩
  rw [Polynomial.aeval_map_algebraMap, show Polynomial.aeval (X.map (algebraMap ℚ ℂ)) p = 0 from root, spectrum.mem_iff,
    sub_zero] at mem
  by_contra ne
  exact mem ((isUnit_iff_ne_zero.2 (by simpa only [Polynomial.eval_map] using ne)).map _)

theorem operator_trace_mem_integers {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] {P T : V →ₗ[ℚ] V}
    (idem : IsIdempotentElem P) (hT : IsOfFinOrder T) (comm : Commute P T) : LinearMap.trace ℚ V (P * T) ∈ integers := by
  rw [LinearMap.trace_eq_matrix_trace ℚ (Module.finBasis ℚ V)]
  exact trace_mem_integers_of_isIntegral
    (map_isIntegral_int (LinearMap.toMatrixAlgEquiv (Module.finBasis ℚ V)) (isIntegral_projection_mul idem hT comm))

end WorstCaseEquivalence
