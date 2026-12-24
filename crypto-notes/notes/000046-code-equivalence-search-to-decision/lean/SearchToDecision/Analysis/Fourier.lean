import SearchToDecision.Analysis.Mean
import Shared.Probability.Fourier.Abelian

/-!
# Fourier analysis over a finite field

Vectors, matrices and pairs of them all have a dot product, which we write `pair b x`. The characters of such a space are the
functions `x ↦ χ (pair b x)`, for one fixed character `χ` of the field, so a *frequency* `b` is an element of the space itself.
-/

noncomputable section
namespace SearchToDecision
open Matrix ComplexConjugate

/-- A vector space with a chosen bilinear form, which is symmetric and nondegenerate. -/
class Paired (F : outParam Type) (V : Type) [Field F] [AddCommGroup V] [Module F V] where
  /-- The dot product. -/
  pair : LinearMap.BilinForm F V
  isSymm : pair.IsSymm
  separatingLeft : pair.SeparatingLeft

export Paired (pair)

variable {F V W ρ ι : Type} [Field F] [AddCommGroup V] [Module F V] [Paired F V] [AddCommGroup W] [Module F W] [Paired F W]

theorem pair_comm (b x : V) : pair b x = pair x b := Paired.isSymm.eq b x

theorem eq_zero_of_pair (b : V) (h : ∀ x, pair b x = 0) : b = 0 := Paired.separatingLeft b h

theorem pair_surjective {b : V} (nonzero : b ≠ 0) : Function.Surjective (pair b) :=
  LinearMap.surjective fun zero => nonzero (eq_zero_of_pair b (LinearMap.congr_fun zero))

/-- A dot product separates `d` from any vector that is not a multiple of it. -/
theorem exists_pair_separating [FiniteDimensional F V] {d v : V} (independent : v ∉ F ∙ d) :
    ∃ t, pair t d = 0 ∧ pair t v = 1 := by
  obtain ⟨φ, zero, one⟩ := LinearMap.exists_extend_of_notMem 0 independent (1 : F)
  obtain ⟨t, rfl⟩ := (pair.toDual (.ofSeparatingLeft Paired.separatingLeft)).surjective φ
  exact ⟨t, LinearMap.congr_fun zero ⟨d, Submodule.mem_span_singleton_self d⟩, one⟩

instance [Fintype ι] : Paired F (ι → F) := ⟨dotProductBilin F F, ⟨dotProduct_comm⟩, dotProduct_eq_zero⟩

instance [Fintype ρ] [Fintype ι] : Paired F (Matrix ρ ι F) :=
  let entries : Matrix ρ ι F ≃ₗ[F] (ρ × ι → F) := (ofLinearEquiv F).symm.trans (LinearEquiv.curry F F ρ ι).symm
  { pair := pair.compl₁₂ entries.toLinearMap entries.toLinearMap
    isSymm := ⟨fun _ _ => pair_comm (V := ρ × ι → F) _ _⟩
    separatingLeft := fun _ h => entries.map_eq_zero_iff.1 (eq_zero_of_pair _ (entries.surjective.forall.2 h)) }

instance : Paired F (V × W) where
  pair := pair.compl₁₂ (.fst F V W) (.fst F V W) + pair.compl₁₂ (.snd F V W) (.snd F V W)
  isSymm := ⟨fun b x => congrArg₂ (· + ·) (pair_comm b.1 x.1) (pair_comm b.2 x.2)⟩
  separatingLeft b h := Prod.ext (eq_zero_of_pair _ fun x => by simpa using h (x, 0))
    (eq_zero_of_pair _ fun x => by simpa using h (0, x))

theorem pair_vector [Fintype ι] (b x : ι → F) : pair b x = b ⬝ᵥ x := rfl

theorem pair_prod (b x : V × W) : pair b x = pair b.1 x.1 + pair b.2 x.2 := rfl

section Matrices
variable {κ : Type} [Fintype ρ] [Fintype ι] [Fintype κ]

theorem pair_matrix (Ξ Y : Matrix ρ ι F) : pair Ξ Y = ∑ r, ∑ j, Ξ r j * Y r j := Fintype.sum_prod_type _

theorem pair_eq_trace (Ξ Y : Matrix ρ ι F) : pair Ξ Y = (Ξ * Yᵀ).trace := pair_matrix Ξ Y

theorem pair_mul_left (Ξ : Matrix ρ ι F) (D : Matrix ρ κ F) (B : Matrix κ ι F) : pair Ξ (D * B) = pair (Dᵀ * Ξ) B := by
  rw [pair_eq_trace, pair_eq_trace, transpose_mul, ← Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]

theorem pair_mul_right (Ξ : Matrix ρ ι F) (D : Matrix ρ κ F) (B : Matrix κ ι F) : pair Ξ (D * B) = pair (Ξ * Bᵀ) D := by
  rw [pair_eq_trace, pair_eq_trace, transpose_mul, Matrix.mul_assoc]

end Matrices

/-! ## Characters -/

variable [Finite F]

theorem exists_character : ∃ χ : AddChar F ℂ, χ 1 ≠ 1 := AddChar.exists_apply_ne_zero.2 one_ne_zero

/-- An additive character of the field with `χ 1 ≠ 1`. -/
@[irreducible] def χ : AddChar F ℂ := exists_character.choose

theorem χ_one_ne : χ (1 : F) ≠ 1 := by
  unfold χ
  exact exists_character.choose_spec

theorem χ_isPrimitive : (χ : AddChar F ℂ).IsPrimitive := .of_ne_one (AddChar.ne_one_iff.2 ⟨1, χ_one_ne⟩)

/-- The character with the frequency `b`. -/
def character (b : V) : AddChar V ℂ := χ.compAddMonoidHom (pair b).toAddMonoidHom

theorem character_injective : Function.Injective (character : V → AddChar V ℂ) := fun b b' same => by
  refine sub_eq_zero.1 (eq_zero_of_pair _ fun x => ?_)
  rw [LinearMap.map_sub₂, sub_eq_zero]
  refine AddChar.to_mulShift_inj_of_isPrimitive χ_isPrimitive (DFunLike.ext _ _ fun t => ?_)
  simpa [character, mul_comm] using DFunLike.congr_fun same (t • x)

theorem cex_χ_pair [Fintype V] (b : V) [Decidable (b = 0)] :
    ((unif V).cex fun x => χ (pair b x)) = if b = 0 then 1 else 0 := by
  classical
  have trivial : character (0 : V) = 1 := AddChar.eq_one_iff.2 fun x => by simp [character]
  refine (charFun_unif (character b)).trans (if_congr ?_ rfl rfl)
  rw [← trivial, character_injective.eq_iff]

theorem cex_χ_mul (c : F) [Decidable (c = 0)] : ((unif F).cex fun t => χ (t * c)) = if c = 0 then 1 else 0 := by
  classical
  have := Fintype.ofFinite F
  rw [cex_unif, AddChar.sum_mulShift c χ_isPrimitive]
  by_cases zero : c = 0 <;> simp [zero]

theorem cex_bijective {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] {e : Ω' → Ω} (he : e.Bijective)
    (f : Ω → ℂ) : ((unif Ω').cex fun x => f (e x)) = (unif Ω).cex f :=
  Complex.ext (mean_bijective he fun x => (f x).re) (mean_bijective he fun x => (f x).im)

/-! ## The transform -/

variable [Fintype V] [Fintype W] (f g : V → ℝ) (b : V)

/-- The Fourier coefficient of `f` at the frequency `b`. -/
def fourier : ℂ := (unif V).cex fun x => f x * conj (χ (pair b x))

/-- The Fourier weight of `f` at `b`: the squared modulus of the coefficient. -/
def fourierWeight : ℝ := ‖fourier f b‖ ^ 2

theorem fourierWeight_nonneg : 0 ≤ fourierWeight f b := sq_nonneg _

theorem fourier_eq_coeff : fourier f b = AddChar.coeff (fun x => (f x : ℂ)) (character b) :=
  (AddChar.coeff_eq_cex (fun x => (f x : ℂ)) (character b)).symm

theorem sum_character {M : Type} [AddCommMonoid M] (φ : AddChar V ℂ → M) : ∑ b : V, φ (character b) = ∑ ψ, φ ψ :=
  Function.Bijective.sum_comp ((Fintype.bijective_iff_injective_and_card _).2 ⟨character_injective, AddChar.card_eq.symm⟩) φ

theorem fourier_inversion (x : V) : ∑ b, fourier f b * χ (pair b x) = f x := by
  simp only [fourier_eq_coeff]
  exact (sum_character fun ψ => AddChar.coeff (fun x => (f x : ℂ)) ψ * ψ x).trans (AddChar.sum_coeff_mul _ x)

/-- Parseval's identity. -/
theorem sum_fourierWeight : ∑ b, fourierWeight f b = 𝔼 x, f x ^ 2 := by
  simp only [fourierWeight, fourier_eq_coeff]
  rw [sum_character fun ψ => ‖AddChar.coeff (fun x => (f x : ℂ)) ψ‖ ^ 2, AddChar.parseval]
  simp

theorem fourier_zero : fourier f 0 = (𝔼 x, f x : ℝ) := by simp [fourier, Law.cex_ofReal]

theorem fourierWeight_zero : fourierWeight f 0 = (𝔼 x, f x) ^ 2 := by simp [fourierWeight, fourier_zero]

theorem variance_eq_sum_fourierWeight [DecidableEq V] : Var f = ∑ b ∈ Finset.univ.erase 0, fourierWeight f b := by
  rw [Law.variance_eq, ← sum_fourierWeight, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0), fourierWeight_zero,
    add_sub_cancel_left]

theorem fourier_sub : fourier (fun x => f x - g x) b = fourier f b - fourier g b := by
  simp only [fourier, Complex.ofReal_sub, sub_mul, Law.cex_sub]

theorem fourier_const_mul (c : ℝ) : fourier (fun x => c * f x) b = c * fourier f b := by
  simp only [fourier, Complex.ofReal_mul, mul_assoc, Law.cex_const_mul]

theorem fourier_sum {κ : Type*} (S : Finset κ) (f : κ → V → ℝ) (b : V) :
    fourier (fun x => ∑ i ∈ S, f i x) b = ∑ i ∈ S, fourier (f i) b := by
  simp only [fourier, Complex.ofReal_sum, Finset.sum_mul, Law.cex_sum]

theorem fourier_ex {Ω : Type*} (μ : Law Ω) (f : Ω → V → ℝ) (b : V) :
    fourier (fun x => μ.ex fun ω => f ω x) b = μ.cex fun ω => fourier (f ω) b := by
  simp only [fourier, ← Law.cex_ofReal, ← Law.cex_mul_const]
  exact Law.cex_comm ..

theorem fourier_translate (a : V) : fourier (fun x => f (x + a)) b = χ (pair b a) * fourier f b := by
  rw [fourier_eq_coeff, fourier_eq_coeff]
  exact AddChar.coeff_comp_add (fun x => (f x : ℂ)) a (character b)

/-- A change of variable moves the frequency by the adjoint map. -/
theorem fourier_comp {e : W → V} (he : e.Bijective) {b' : W} (adjoint : ∀ x, pair b (e x) = pair b' x) :
    fourier (fun x => f (e x)) b' = fourier f b := by
  rw [fourier, fourier, ← cex_bijective he]
  simp only [adjoint]

/-! ## Autocorrelation -/

/-- The coefficients of the autocorrelation are the weights. -/
theorem fourier_autocorrelation : fourier (fun a => 𝔼 x, f x * f (x + a)) b = fourierWeight f b := by
  have conjugate : conj (fourier f b) = (unif V).cex fun x => f x * χ (pair b x) := by simp [fourier, Law.conj_cex]
  have term (x : V) : fourier (fun a => f x * f (x + a)) b = f x * χ (pair b x) * fourier f b := by
    simp only [add_comm x, fourier_const_mul, fourier_translate, mul_assoc]
  simp only [fourier_ex, term]
  rw [Law.cex_mul_const, ← conjugate, fourierWeight, Complex.conj_mul', Complex.ofReal_pow]

theorem autocorrelation_eq (a : V) : 𝔼 x, f x * f (x + a) = ∑ b, fourierWeight f b * (χ (pair b a)).re := by
  have expansion := congrArg Complex.re (fourier_inversion (fun a => 𝔼 x, f x * f (x + a)) a)
  simpa [fourier_autocorrelation] using expansion.symm

/-- A shift by a uniform element of the image of a linear map `L` keeps the frequencies in the kernel of its adjoint `L'`. -/
theorem mean_autocorrelation (L : W → V) (L' : V → W) [∀ b, Decidable (L' b = 0)]
    (adjoint : ∀ b w, pair b (L w) = pair (L' b) w) :
    𝔼 w, 𝔼 x, f x * f (x + L w) = ∑ b, if L' b = 0 then fourierWeight f b else 0 := by
  simp only [autocorrelation_eq, Law.ex_sum, Law.ex_const_mul, adjoint]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Law.re_cex, cex_χ_pair]
  split_ifs <;> simp

end SearchToDecision
