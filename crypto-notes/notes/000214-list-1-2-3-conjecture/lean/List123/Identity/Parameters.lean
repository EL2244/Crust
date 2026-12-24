import List123.Identity.Fractions

/-!
# Parameters (Section 5.1)

We add an indeterminate `λ_e` to each exponent. An element `g` of `M = K(y)[λ]` stands for `f^λ g`, so it is differentiated by
`∇_v`, and `M` is a module over `T = K[ξ][λ]`. In both rings, `param e` is `λ_e` and `const` makes an element without parameters.
-/

noncomputable section

open Finset
open MvPolynomial hiding X C
open MvPolynomial renaming X → param, C → const

namespace List123

/-- `M = K(y)[λ]`. -/
abbrev ParamFun (E σ K : Type*) [Field K] := MvPolynomial E (RatFun σ K)

/-- `T = K[ξ][λ]`. -/
abbrev ParamOp (E σ K : Type*) [Field K] := MvPolynomial E (DiffOp σ K)

variable {K σ E : Type*} [Field K] [Fintype σ]

/-! ## Plain derivatives, which treat the parameters as constants -/

/-- `∂_v` on `M`. -/
def plainDeriv (v : σ → K) (g : ParamFun E σ K) : ParamFun E σ K := ξ v • g

section
variable (v : σ → K) (g h : ParamFun E σ K)

@[simp] theorem plainDeriv_add : plainDeriv v (g + h) = plainDeriv v g + plainDeriv v h := smul_add ..

@[simp] theorem plainDeriv_sum {ι : Type*} (s : Finset ι) (g : ι → ParamFun E σ K) :
    plainDeriv v (∑ i ∈ s, g i) = ∑ i ∈ s, plainDeriv v (g i) := smul_sum

@[simp] theorem plainDeriv_mul : plainDeriv v (g * h) = plainDeriv v g * h + g * plainDeriv v h := by
  classical
  exact MvPolynomial.ext _ _ fun d => by
    simp only [plainDeriv, coeff_smul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_mul, smul_sum,
      ξ_smul_mul, sum_add_distrib]

@[simp] theorem plainDeriv_const (s : RatFun σ K) : plainDeriv v (const s : ParamFun E σ K) = const (ξ v • s) :=
  smul_monomial _

@[simp] theorem plainDeriv_param (e : E) : plainDeriv v (param e : ParamFun E σ K) = 0 :=
  (smul_monomial _).trans (by simp)

@[simp] theorem plainDeriv_intCast (k : ℤ) : plainDeriv v (k : ParamFun E σ K) = 0 := by
  rw [← map_intCast (const (σ := E) (R := RatFun σ K)), plainDeriv_const, ← zsmul_one, smul_comm]; simp

end

variable [Arrangement K σ E]

/-! ## The operators `∇_v` -/

/-- The logarithmic derivative of `∏_{e ∈ X} f_e ^ (λ_e + u_e)`. It is the value of the paper's `θ_X` on the vector `v`. -/
def θ (u : E → ℤ) (X : Finset E) (v : σ → K) : ParamFun E σ K :=
  ∑ e ∈ X, (param e + (u e : ParamFun E σ K)) * const (dlog e v)

theorem plainDeriv_θ_comm (u : E → ℤ) (X : Finset E) (v v' : σ → K) :
    plainDeriv v (θ u X v') = plainDeriv v' (θ u X v) := by
  have (e : E) (v v' : σ → K) : ξ v • dlog e v' = -(dlog e v * dlog e v') := by
    have h : dlog e v' = (f e ⬝ᵥ v') • form e ^ (-1 : ℤ) := by simp [dlog, Algebra.smul_def, div_eq_mul_inv]
    rw [h, smul_comm, ξ_smul_form_zpow]; simp
  simp [θ, this, mul_comm (dlog _ v)]

variable [Fintype E]

/-- `∇_v g = f^(-λ) ∂_v (f^λ g)`. -/
def nabla (v : σ → K) : Module.End K (ParamFun E σ K) where
  toFun g := plainDeriv v g + θ 0 univ v * g
  map_add' g h := by rw [plainDeriv_add]; ring
  map_smul' a g := by rw [plainDeriv, plainDeriv, smul_comm (ξ v) a, Algebra.mul_smul_comm, ← smul_add]; rfl

theorem nabla_apply (v : σ → K) (g : ParamFun E σ K) : nabla v g = plainDeriv v g + θ 0 univ v * g := rfl

theorem nabla_sum {ι : Type*} (s : Finset ι) (a : ι → K) (v : ι → σ → K) (g : ParamFun E σ K) :
    nabla (∑ i ∈ s, a i • v i) g = ∑ i ∈ s, a i • nabla (v i) g := by
  have : θ 0 (univ : Finset E) (∑ i ∈ s, a i • v i) = ∑ i ∈ s, a i • θ 0 univ (v i) := by
    simp only [θ, smul_sum, sum_comm (s := s), dlog, dotProduct_sum, map_sum, sum_div, mul_sum]
    refine sum_congr rfl fun e _ => sum_congr rfl fun i _ => ?_
    rw [dotProduct_smul, smul_eq_mul, map_mul, mul_div_assoc, map_mul, mul_left_comm, Algebra.smul_def]; rfl
  simp only [nabla_apply, this, plainDeriv, ξ, map_sum, map_smul, sum_smul, smul_assoc, smul_add, sum_add_distrib,
    sum_mul, Algebra.smul_mul_assoc (R := K)]

theorem commute_nabla (v v' : σ → K) : Commute (nabla (E := E) v) (nabla v') := LinearMap.ext fun g => by
  have : plainDeriv v (plainDeriv v' g) = plainDeriv v' (plainDeriv v g) := smul_comm ..
  simp only [Module.End.mul_apply, nabla_apply, plainDeriv_add, plainDeriv_mul]
  linear_combination this + g * plainDeriv_θ_comm 0 (univ : Finset E) v v'

/-! ## The action of `T` on `M` -/

open Classical in
/-- The operator `P(∇)`. -/
def atNabla : DiffOp σ K →+* Module.End K (ParamFun E σ K) :=
  evalCommuting (algebraMap K _) (fun i => nabla (Pi.single i 1)) (fun _ _ => (commute_nabla ..).eq)
    fun a _ => Algebra.commutes a _

theorem atNabla_ξ (v : σ → K) (g : ParamFun E σ K) : atNabla (ξ v) g = nabla v g := by
  classical
  conv_rhs => rw [pi_eq_sum_univ' v, nabla_sum]
  rw [ξ, linear_apply, map_sum, LinearMap.sum_apply]
  exact sum_congr rfl fun i _ => by rw [← C_mul', map_mul, atNabla, evalCommuting_C, evalCommuting_X]; rfl

theorem commute_atNabla (P : DiffOp σ K) (e : E) : Commute (atNabla P) (LinearMap.mulLeft K (param e : ParamFun E σ K)) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [atNabla, evalCommuting_C]; exact Algebra.commutes a _
  | add P Q hP hQ => rw [map_add]; exact hP.add_left hQ
  | mul_X P i hP => rw [map_mul]; exact hP.mul_left (LinearMap.ext fun g => by simp [atNabla, nabla_apply]; ring)

/-- The operators `∇_v` and the multiplications by the `λ_e` all commute, so `T` acts on `M`. -/
def paramAction : ParamOp E σ K →+* Module.End K (ParamFun E σ K) :=
  evalCommuting atNabla (fun e => LinearMap.mulLeft K (param e)) (fun _ _ => LinearMap.ext fun _ => mul_left_comm ..)
    fun P e => (commute_atNabla P e).eq

instance (priority := high) : SMul (ParamOp E σ K) (ParamFun E σ K) := ⟨fun P g => paramAction P g⟩

instance (priority := high) : Module (ParamOp E σ K) (ParamFun E σ K) :=
  { Module.compHom _ (paramAction (E := E)) with toSMul := inferInstance }

section
variable (g : ParamFun E σ K)

theorem smul_eq_paramAction (P : ParamOp E σ K) : P • g = paramAction P g := rfl

theorem const_const_smul (a : K) : (const (const a) : ParamOp E σ K) • g = const (algebraMap K _ a) * g := by
  rw [smul_eq_paramAction, paramAction, evalCommuting_C, atNabla, evalCommuting_C]
  exact Algebra.smul_def a g

theorem param_smul (e : E) : (param e : ParamOp E σ K) • g = param e * g := by
  rw [smul_eq_paramAction, paramAction, evalCommuting_X, LinearMap.mulLeft_apply]

theorem const_ξ_smul (v : σ → K) : (const (ξ v) : ParamOp E σ K) • g = plainDeriv v g + θ 0 univ v * g := by
  rw [smul_eq_paramAction, paramAction, evalCommuting_C, atNabla_ξ, nabla_apply]

theorem intCast_smul (k : ℤ) : (k : ParamOp E σ K) • g = k * g := by rw [Int.cast_smul_eq_zsmul, zsmul_eq_mul]

end

/-- An additive map that respects the action of the scalars, the `λ_e` and the `∇_v` respects the action of all of `T`. -/
theorem map_smul_of_generators {T N : Type*} [CommRing T] [AddCommGroup N] [Module T N] (τ : ParamOp E σ K →+* T)
    (S : ParamFun E σ K → N) (hadd : ∀ g h, S (g + h) = S g + S h)
    (hconst : ∀ a g, S (const (algebraMap K _ a) * g) = τ (const (const a)) • S g)
    (hparam : ∀ e g, S (param e * g) = τ (param e) • S g)
    (hnabla : ∀ v g, S (plainDeriv v g + θ 0 univ v * g) = τ (const (ξ v)) • S g)
    (P : ParamOp E σ K) (g : ParamFun E σ K) : S (P • g) = τ P • S g := by
  classical
  induction P using MvPolynomial.induction_on generalizing g with
  | add P Q hP hQ => rw [map_add, add_smul, add_smul, hadd, hP, hQ]
  | mul_X P e hP => rw [map_mul, mul_smul, mul_smul, hP, param_smul, hparam]
  | C P =>
    induction P using MvPolynomial.induction_on generalizing g with
    | C a => rw [const_const_smul, hconst]
    | add P Q hP hQ => rw [map_add, map_add, add_smul, add_smul, hadd, hP, hQ]
    | mul_X P i hP => rw [map_mul, map_mul, mul_smul, mul_smul, hP, ← linear_single, const_ξ_smul, hnabla]

/-- The substitution `λ = 0` takes `∇` to `∂`. -/
theorem constantCoeff_smul (P : ParamOp E σ K) (g : ParamFun E σ K) :
    constantCoeff (P • g) = constantCoeff P • constantCoeff g :=
  map_smul_of_generators constantCoeff constantCoeff (map_add _) (by simp [Algebra.smul_def]) (by simp)
    (fun v g => by simp [θ]; exact coeff_smul ..) P g

/-- The shift `g(λ, y) ↦ f^u g(λ + u, y)`. -/
def shift (u : E → ℤ) (g : ParamFun E σ K) : ParamFun E σ K := const (power u) * translate u g

/-- The shift commutes with every `∇_v`, and turns `λ_e` into `λ_e + u_e`. -/
theorem shift_smul (u : E → ℤ) (P : ParamOp E σ K) (g : ParamFun E σ K) :
    shift u (P • g) = translate u P • shift u g := by
  refine map_smul_of_generators (translate u) (shift u) (by simp [shift, mul_add]) (fun a g => ?_) (fun e g => ?_)
    (fun v g => ?_) P g
  · simp only [shift, map_mul, translate_C, const_const_smul]; ring
  · simp only [shift, map_mul, translate_X, add_smul, param_smul, intCast_smul]; ring
  have hderiv : translate u (plainDeriv v g) = plainDeriv v (translate u g) := by
    induction g using MvPolynomial.induction_on <;> simp [*]
  have hθ : translate u (θ 0 univ v) = θ 0 univ v + const (∑ e, u e * dlog e v) := by
    simp [θ, add_mul, sum_add_distrib]
  simp only [shift, map_add, map_mul, translate_C, const_ξ_smul, plainDeriv_mul, plainDeriv_const, ξ_smul_power, hderiv, hθ]
  ring

variable [DecidableEq E]

/-- **Equation (5.1)**, for any exponents `u`. -/
theorem nabla_frac (u : E → ℤ) {C : Finset E} {v : σ → K} (hv : Vanishes C v) :
    (const (ξ v) : ParamOp E σ K) • (const (frac u C) : ParamFun E σ K) = θ u univ v * const (frac u C) := by
  rw [const_ξ_smul, plainDeriv_const, ξ_smul_frac u hv, map_mul, ← add_mul]
  simp [θ, add_mul, sum_add_distrib, add_comm]

/-- `M_u`, the submodule generated by the fractions `f^u / f_B`. -/
def generated (u : E → ℤ) : Submodule (ParamOp E σ K) (ParamFun E σ K) :=
  Submodule.span _ {const (frac u B) | (B) (_ : IsBasis B)}

theorem IsBasis.frac_mem {B : Finset E} (hB : IsBasis B) (u : E → ℤ) : const (frac u B) ∈ generated u :=
  Submodule.subset_span ⟨B, hB, rfl⟩

theorem generated_le {u : E → ℤ} {W : Submodule (ParamOp E σ K) (ParamFun E σ K)}
    (h : ∀ B, IsBasis B → const (frac u B) ∈ W) : generated u ≤ W :=
  Submodule.span_le.2 fun _ ⟨B, hB, hg⟩ => hg ▸ h B hB

omit [DecidableEq E] in
theorem const_smul_mem {W : Submodule (ParamOp E σ K) (ParamFun E σ K)} {a : K} {s : RatFun σ K}
    (h : a ≠ 0 → const s ∈ W) : const (a • s) ∈ W := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [Algebra.smul_def, map_mul, ← const_const_smul]; exact W.smul_mem _ (h ha)

end List123
