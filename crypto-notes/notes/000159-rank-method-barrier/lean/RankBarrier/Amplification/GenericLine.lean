import RankBarrier.Amplification.LimitGraph
import RankBarrier.Background.RationalFunctions
import Shared.Algebra.MvPolynomial.Basic

/-!
# The matrix along a generic line (Lemma A.1)

Let `M(t) = N(f + tz)`, over the field `K = F(z)`. We study how the limit graph `G_j` of `M` moves with the direction `z`.
Lemma A.1 is proved for the space of linear *equations* of `G_j`, and not for `G_j` itself. This needs neither Plücker
coordinates nor minimal bases: whatever persists along `f + τx` lies in `G_j(z + sx)` for all `s`, as one sees by putting
`τ = st`, so the equations of `G_j(z + sx)` stay inside its annihilator.
-/

noncomputable section

namespace RankBarrier

open Matrix Polynomial Module Filter

variable {F S T n : Type} [Field F] [CommRing S] [CommRing T] {h j : ℕ}

local notation "K" => RationalFn F h

/-! ## Restriction to a line -/

/-- The substitution of the line `b + ty` into a polynomial. -/
def lineSubst (ι : F →+* S) (b y : Fin h → S) : MvPolynomial (Fin h) F →+* S[X] :=
  MvPolynomial.eval₂Hom (C.comp ι) fun i => C (b i) + C (y i) * X

/-- A further substitution that takes one line to another. -/
theorem map_lineSubst_map (N : Matrix n n (MvPolynomial (Fin h) F)) (Φ : S[X] →+* T[X]) {ι : F →+* S} {b y : Fin h → S}
    {ι' : F →+* T} {b' y' : Fin h → T} (constants : ∀ a, Φ (C (ι a)) = C (ι' a))
    (line : ∀ i, Φ (C (b i) + C (y i) * X) = C (b' i) + C (y' i) * X) :
    (N.map (lineSubst ι b y)).map Φ = N.map (lineSubst ι' b' y') := by
  have : Φ.comp (lineSubst ι b y) = lineSubst ι' b' y' :=
    MvPolynomial.ringHom_ext (by simpa [lineSubst] using constants) (by simpa [lineSubst] using line)
  rw [← this]
  rfl

variable (N : Matrix n n (MvPolynomial (Fin h) F)) (f x : Fin h → F)

/-- The matrix `N(f + tz)`. -/
def onGenericLine : Matrix n n K[X] := N.map (lineSubst (algebraMap F K) (fun i => algebraMap F K (f i)) genericPoint)

/-- The matrix `N(f + τx + tz)`. -/
def onMovingLine : Matrix n n K[X][X] :=
  N.map (lineSubst (C.comp (algebraMap F K)) (fun i => C (algebraMap F K (f i)) + X * C (algebraMap F K (x i)))
    fun i => C (genericPoint i))

/-- The matrix `N(f + t(z + sy))`. -/
def onTurningLine (y : Fin h → K) : Matrix n n (PowerSeries K)[X] :=
  N.map (lineSubst (PowerSeries.C.comp (algebraMap F K)) (fun i => PowerSeries.C (algebraMap F K (f i)))
    fun i => PowerSeries.C (genericPoint i) + PowerSeries.C (y i) * PowerSeries.X)

theorem specializeAt_onMovingLine (τ : F) :
    specializeAt (onMovingLine N f x) (algebraMap F K τ) = onGenericLine N (f + τ • x) :=
  map_lineSubst_map N (mapRingHom (evalRingHom (algebraMap F K τ))) (by simp) fun i => by simp [-X_mul_C]

theorem natDegree_onGenericLine_le (b c : n) : (onGenericLine N f b c).natDegree ≤ (N b c).totalDegree := by
  have := MvPolynomial.aeval_natDegree_le _ (MvPolynomial.totalDegree_map_le (algebraMap F K) (N b c))
    (fun i => C (algebraMap F K (f i)) + C (genericPoint i) * X) (n := 1) fun i => by
      rw [add_comm]
      exact natDegree_linear_le
  rwa [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, mul_one] at this

variable [Fintype n]

theorem rank_onGenericLine_zero : ((onGenericLine N f).map (coeff · 0)).rank = (N.map (MvPolynomial.eval f)).rank := by
  have : constantCoeff.comp (lineSubst (algebraMap F K) (fun i => algebraMap F K (f i)) genericPoint) =
      (algebraMap F K).comp (MvPolynomial.eval f) := MvPolynomial.ringHom_ext (by simp [lineSubst]) (by simp [lineSubst])
  rw [← rank_map (algebraMap F K) (N.map (MvPolynomial.eval f))]
  exact congrArg rank (Matrix.ext fun b c => RingHom.congr_fun this (N b c))

/-- A determinant that is nonzero at some point `g` is nonzero on the generic line: put `t = 1` and `z = g - f`. -/
theorem det_onGenericLine_ne_zero [DecidableEq n] {g : Fin h → F} (hg : (N.map (MvPolynomial.eval g)).det ≠ 0) :
    (onGenericLine N f).det ≠ 0 := fun zero => by
  let shift := MvPolynomial.eval₂Hom MvPolynomial.C fun i => (MvPolynomial.C (f i) + .X i : MvPolynomial (Fin h) F)
  have at_one : (algebraMap _ K).comp shift =
      (evalRingHom 1).comp (lineSubst (algebraMap F K) (fun i => algebraMap F K (f i)) genericPoint) :=
    MvPolynomial.ringHom_ext (by simp [lineSubst, shift, algebraMap_C])
      (by simp [lineSubst, shift, algebraMap_C, genericPoint])
  have at_g : MvPolynomial.eval g = (MvPolynomial.eval (g - f)).comp shift :=
    MvPolynomial.ringHom_ext (by simp [shift]) (by simp [shift])
  have : shift N.det = 0 := IsFractionRing.to_map_eq_zero_iff.1 <| (RingHom.congr_fun at_one N.det).trans <| by
    rw [RingHom.comp_apply, (RingHom.map_det _ N).trans zero, map_zero]
  exact hg <| (RingHom.map_det _ N).symm.trans (by rw [at_g, RingHom.comp_apply, this, map_zero])

/-! ## The equations of the limit graph -/

/-- The linear equations of `G_j`. -/
def graphEquations (j : ℕ) : Submodule K (n ⊕ n → K) := (limitGraph (onGenericLine N f) j).perp

/-- **Lemma A.1(a).** The projection `π` induces a map of rank at least `n_j` from the equations to the quotient by them. -/
theorem exponentsEqual_add_finrank_equations_le (j : ℕ) : exponentsEqual (onGenericLine N f) j +
    finrank K (graphEquations N f j ⊓ (graphEquations N f j).comap secondHalf : Submodule K _) ≤
      finrank K (graphEquations N f j) :=
  exponentsEqual_add_finrank_perp_le _ j

variable {N f}

/-- If `φ(z)` is an equation of `G_j(z)`, then `φ(z + sy)` is an equation of `G_j(z + sy)`. -/
theorem sum_alongLine_mul_eq_zero {φ : n ⊕ n → K} (hφ : φ ∈ graphEquations N f j) {y : Fin h → K}
    {g : n ⊕ n → PowerSeries K} (hg : g ∈ limitGraph (onTurningLine N f y) j) : ∑ i, alongLine y (φ i) * g i = 0 := by
  have : (onGenericLine N f).map (Polynomial.map (alongLine y)) = onTurningLine N f y :=
    map_lineSubst_map N (mapRingHom (alongLine y)) (by simp) (by simp)
  exact dotProduct_eq_zero_of_mem_limitGraph_map hφ _ (this ▸ hg)

/-- What persists along `f + τx` lies in `G_j(z + sx)` for all `s`: substitute `τ = st`. -/
theorem const_mem_limitGraph_onTurningLine {g : n ⊕ n → K} (hg : g ∈ persistentGraph (onMovingLine N f x) j) :
    (fun i => PowerSeries.C (g i)) ∈ limitGraph (onTurningLine N f fun i => algebraMap F K (x i)) j := by
  obtain ⟨g, hg, rfl⟩ := hg
  let Φ : K[X][X] →+* (PowerSeries K)[X] := eval₂RingHom (eval₂RingHom (C.comp PowerSeries.C) (C PowerSeries.X * X)) X
  have line : (onMovingLine N f x).map Φ = onTurningLine N f fun i => algebraMap F K (x i) :=
    map_lineSubst_map N Φ (by simp [Φ]) fun i => by simp [Φ]; ring
  have value (p : K[X]) : (Φ (C p)).coeff 0 = PowerSeries.C (p.coeff 0) := by
    conv_lhs => rw [← divX_mul_X_add p]
    simp [Φ]
  rw [← line]
  convert substitute_mem_limitGraph hg Φ (c := 1) (by simp [Φ]) value using 1
  ext1 (_ | _) <;> simp

variable (N f) in
/-- **Lemma A.1(b).** As `z` moves in the direction `x`, the equations of `G_j` sweep out no more new dimensions than the
generic step from `f` in that direction gains modulo `t^j`. -/
theorem eventually_equations_sweep (j : ℕ) : ∀ᶠ τ : F in cofinite, ∃ T : Submodule K (n ⊕ n → K),
    finrank K T + deficit (onGenericLine N (f + τ • x)) j ≤
      finrank K (graphEquations N f j) + deficit (onGenericLine N f) j ∧
    ∀ φ ∈ graphEquations N f j, ∀ k, lineDeriv (fun i => algebraMap F K (x i)) k φ ∈ T := by
  filter_upwards [(algebraMap F K).injective.tendsto_cofinite.eventually
    (eventually_finrank_limitGraph_le (onMovingLine N f x) j)] with τ hτ
  have zero : specializeAt (onMovingLine N f x) 0 = onGenericLine N f := by simpa using specializeAt_onMovingLine N f x 0
  rw [specializeAt_onMovingLine, zero] at hτ
  refine ⟨(persistentGraph (onMovingLine N f x) j).perp, ?_, fun φ hφ k => Submodule.mem_perp'.2 fun g hg => ?_⟩
  · have := Submodule.finrank_add_finrank_perp (persistentGraph (onMovingLine N f x) j)
    have : _ + finrank K (graphEquations N f j) = _ := Submodule.finrank_add_finrank_perp _
    omega
  · simpa [dotProduct, lineDeriv] using
      congrArg (PowerSeries.coeff k) (sum_alongLine_mul_eq_zero hφ (const_mem_limitGraph_onTurningLine x hg))

/-- Stretching `z` by `1 + s` stretches the second half of `G_j` by `(1 + s)^j`. -/
theorem stretch_mem_limitGraph_onTurningLine {g : n ⊕ n → K} (hg : g ∈ limitGraph (onGenericLine N f) j) :
    Sum.elim (fun b => PowerSeries.C (g (.inl b))) (fun b => (1 + PowerSeries.X) ^ j * PowerSeries.C (g (.inr b))) ∈
      limitGraph (onTurningLine N f genericPoint) j := by
  let Φ : K[X] →+* (PowerSeries K)[X] := eval₂RingHom (C.comp PowerSeries.C) (C (1 + PowerSeries.X) * X)
  have line : (onGenericLine N f).map Φ = onTurningLine N f genericPoint :=
    map_lineSubst_map N Φ (by simp [Φ]) fun i => by simp [Φ]; ring
  exact line ▸ substitute_mem_limitGraph hg Φ (eval₂_X _ _) (by simp [Φ])

/-- **Lemma A.1(c).** If `(1 + s)^j = 1 + s^θ q(s)`, then the derivative of order `θ` in the direction `z` acts on the
equations of `G_j`, modulo these equations, as `-q(0) π`. -/
theorem lineDeriv_add_secondHalf_mem {θ : ℕ} {q : PowerSeries K} (hq : (1 + PowerSeries.X) ^ j = 1 + PowerSeries.X ^ θ * q)
    {φ : n ⊕ n → K} (hφ : φ ∈ graphEquations N f j) :
    lineDeriv genericPoint θ φ + PowerSeries.constantCoeff q • secondHalf φ ∈ graphEquations N f j := by
  refine Submodule.mem_perp'.2 fun g hg => ?_
  have := congrArg (PowerSeries.coeff θ) (sum_alongLine_mul_eq_zero hφ (stretch_mem_limitGraph_onTurningLine hg))
  rw [map_sum, map_zero] at this
  refine Eq.trans (Finset.sum_congr rfl ?_) this
  rintro (b | b) -
  · simp [lineDeriv, secondHalf]
  · rw [Sum.elim_inr, ← mul_assoc, PowerSeries.coeff_mul_C, hq, mul_add, mul_one, map_add, mul_left_comm,
      PowerSeries.coeff_X_pow_mul']
    simp [lineDeriv, secondHalf, mul_comm]

end RankBarrier
