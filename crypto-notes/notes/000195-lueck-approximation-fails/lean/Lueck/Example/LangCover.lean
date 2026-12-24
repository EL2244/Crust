import Mathlib

/-!
# Lang's equation defines a finite étale cover

The equations `w = w^(q) B` are étale, because their Jacobian matrix is the identity. They are finite, because they
express the `q`th power of each unknown linearly in the unknowns. Inverting `det w` only selects some of the components,
since `det w = (det w) ^ q det B`.
-/

noncomputable section

open MvPolynomial Submodule

namespace Lueck

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {q : ℕ}

/-- If the `q`th powers of the generators are linear in the generators, the monomials with exponents below `q` span. -/
theorem finite_of_pow_mem_span {ι : Type} [Fintype ι] (hq : 1 < q) (f : MvPolynomial ι R →ₐ[R] A)
    (onto : Function.Surjective f) (h : ∀ i, f (X i) ^ q ∈ span R (.range fun j => f (X j))) : Module.Finite R A := by
  classical
  let power (e : ι → ℕ) := ∏ i, f (X i) ^ e i
  have raise (e i t) : power (e + Pi.single i t) = power e * f (X i) ^ t := by
    simp [power, pow_add, Finset.prod_mul_distrib, Pi.single_apply, -mul_ite]
  have reduce (e) : power e ∈ span R (.range fun e : ι → Fin q => power fun i => e i) := by
    induction e using (measure fun e : ι → ℕ => ∑ i, e i).wf.induction with | _ e lower
    obtain small | ⟨i, large⟩ := forall_or_exists_not (e · < q)
    · exact subset_span ⟨fun i => ⟨e i, small i⟩, rfl⟩
    obtain ⟨e, rfl⟩ : ∃ e', e = e' + Pi.single i q := ⟨e - Pi.single i q, by ext j; simp [Pi.single_apply]; grind⟩
    obtain ⟨c, linear⟩ := (mem_span_range_iff_exists_fun R).1 (h i)
    rw [raise, ← linear, Finset.mul_sum]
    refine sum_mem fun j _ => ?_
    have smaller : Finset.univ.sum (e + Pi.single j 1) < Finset.univ.sum (e + Pi.single i q) := by
      simpa [Finset.sum_add_distrib]
    simpa [raise] using smul_mem _ (c j) (lower _ smaller)
  refine ⟨fg_def.2 ⟨_, Set.finite_range fun e : ι → Fin q => power fun i => e i, eq_top_iff'.2 ?_⟩⟩
  refine onto.forall.2 fun P => ?_
  rw [aeval_unique f, aeval_def, eval₂_eq']
  exact sum_mem fun e _ => Algebra.smul_def (A := A) (P.coeff e) _ ▸ smul_mem _ _ (reduce e)

variable {n : Type} [Fintype n] [DecidableEq n]

local notation "w" => Matrix.mvPolynomialX n n R

/-- The entries of `w - w^(q) B`. -/
def langEquations (q : ℕ) (B : Matrix n n R) (ij : n × n) : MvPolynomial (n × n) R :=
  X ij - ∑ l, X (ij.1, l) ^ q * C (B l ij.2)

/-- The ring of all the solutions, invertible or not. -/
abbrev LangRing (q : ℕ) (B : Matrix n n R) : Type := MvPolynomial (n × n) R ⧸ Ideal.span (.range (langEquations q B))

theorem etale_langRing (char : (q : R) = 0) (B : Matrix n n R) : Algebra.Etale R (LangRing q B) := by
  let P := Algebra.PreSubmersivePresentation.naive (v := langEquations q B) id Function.injective_id
  have char : (q : MvPolynomial (n × n) R) = 0 := by simpa using congrArg (C (σ := n × n)) char
  have jacobian : P.jacobiMatrix = 1 := Matrix.ext fun i j => by
    rw [Algebra.PreSubmersivePresentation.jacobiMatrix_naive]
    simp [langEquations, char, Matrix.one_apply, Pi.single_apply, eq_comm]
  exact Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.2 ⟨_, _, _, inferInstance,
    ⟨P, by simp [P.jacobian_eq_jacobiMatrix_det, jacobian]⟩, by simp [Algebra.Presentation.dimension]⟩

omit [Algebra R A] in
/-- There are invertible solutions: above a point at which `B = 1`, the identity matrix is one. -/
theorem nontrivial_away_det [Nontrivial A] (hq : q ≠ 0) {B : Matrix n n R} (point : R →+* A) (hB : B.map point = 1) :
    Nontrivial (Localization.Away (Ideal.Quotient.mk _ (w).det : LangRing q B)) := by
  let identity := eval₂Hom point fun ij : n × n => (1 : Matrix n n A) ij.1 ij.2
  have solves : Ideal.span (.range (langEquations q B)) ≤ RingHom.ker identity :=
    Ideal.span_le.2 <| Set.range_subset_iff.2 fun (i, j) => by
      simpa [identity, langEquations, Matrix.one_apply, hq, sub_eq_zero] using (congrFun₂ hB i j).symm
  have det : identity (w).det = 1 :=
    (identity.map_det w).trans ((congrArg _ (Matrix.mvPolynomialX_map_eval₂ point 1)).trans Matrix.det_one)
  exact (IsLocalization.Away.lift (Ideal.Quotient.mk _ (w).det : LangRing q B)
    (g := Ideal.Quotient.lift _ identity solves) ⟨1, det.symm⟩).domain_nontrivial

/-- **The invertible solutions of Lang's equation form a finite étale cover.** -/
theorem lang_covers (F : Type) [Field F] [Fintype F] [Algebra F R] (card : Fintype.card F = q) {B : Matrix n n R}
    (hB : IsUnit B) :
    let Surface := Localization.Away (Ideal.Quotient.mk _ (w).det : LangRing q B)
    Module.Finite R Surface ∧ Algebra.Etale R Surface := by
  intro Surface
  have hq : 1 < q := card ▸ Fintype.one_lt_card
  have := etale_langRing (by simpa [card] using congrArg (algebraMap F R) (FiniteField.cast_card_eq_zero F)) (q := q) B
  refine ⟨?_, inferInstance⟩
  let f : _ →ₐ[R] LangRing q B := Ideal.Quotient.mkₐ R _
  let W := (w).map f
  have equation : W = W.map (· ^ q) * B.map (algebraMap R (LangRing q B)) := Matrix.ext fun i j => by
    have : f (langEquations q B (i, j)) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨_, rfl⟩)
    simpa [W, langEquations, Matrix.mul_apply, sub_eq_zero] using this
  have : Module.Finite R (LangRing q B) := finite_of_pow_mem_span hq f Ideal.Quotient.mk_surjective fun (i, j) => by
    obtain ⟨B', inverse⟩ := hB.exists_right_inv
    have solved : W.map (· ^ q) = W * B'.map (algebraMap R (LangRing q B)) := by
      conv_rhs => rw [equation, mul_assoc, ← Matrix.map_mul, inverse]
      simp
    rw [show f (X (i, j)) ^ q = _ from congrFun₂ solved i j, Matrix.mul_apply]
    refine sum_mem fun l _ => ?_
    rw [mul_comm, Matrix.map_apply, ← Algebra.smul_def]
    exact smul_mem _ _ (subset_span ⟨(i, l), rfl⟩)
  -- The inverse of the determinant is already a polynomial.
  let d : LangRing q B := Ideal.Quotient.mk _ (w).det
  obtain ⟨c, hc⟩ : d ^ 2 ∣ d := (pow_dvd_pow d hq).trans <| by
    have frobenius : W.det ^ q = (W.map (· ^ q)).det := by
      subst card
      exact (FiniteField.frobeniusAlgHom F (LangRing _ B)).map_det W
    rw [show d = W.det from f.map_det w, frobenius]
    exact ⟨_, (congrArg Matrix.det equation).trans (Matrix.det_mul ..)⟩
  have inverse : algebraMap _ Surface d * algebraMap _ Surface c = 1 :=
    (IsLocalization.Away.algebraMap_isUnit d).mul_left_cancel <| by
      simp only [← map_mul, ← mul_assoc, ← sq, ← hc, mul_one]
  refine .of_surjective (IsScalarTower.toAlgHom R (LangRing q B) Surface).toLinearMap fun z => ?_
  obtain ⟨m, a, e⟩ := IsLocalization.Away.surj d z
  exact ⟨a * c ^ m, by simp [← e, mul_assoc, ← mul_pow, inverse]⟩

end Lueck
