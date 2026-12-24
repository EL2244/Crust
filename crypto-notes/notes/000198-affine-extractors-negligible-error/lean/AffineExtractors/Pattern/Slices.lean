import AffineExtractors.Correlation
import AffineExtractors.Rank
import Shared.LinearAlgebra.RankNormalForm

/-!
# Imaginary slices of an affine subspace

A slice of a subspace `U` is an `𝕃`-subspace of `U ⊗ 𝕃`. It may contain no real point but 0, so it is described by what
becomes of the linear forms on it. A function of degree `D` has a leading form on the slice, which obeys the usual rules
for sums and products and does not depend on the offset of the affine subspace. By two of the three facts about `ρ`,
this form bounds the correlation of the function with everything of lower degree.
-/

noncomputable section

namespace AffineExtractors

open Finset Module MvPolynomial

variable {n D D' : ℕ} {U : Submodule 𝔽₂ (BitString n)} {𝕃 τ : Type} [Field 𝕃] [Algebra 𝔽₂ 𝕃]

variable (U 𝕃 τ) in
/-- A slice of `U` over `𝕃` with coordinates `τ`. Each linear form on `U` restricts to a linear form in them. -/
structure Slice where
  restrict : (U →ₗ[𝔽₂] 𝕃) →ₗ[𝕃] MvPolynomial τ 𝕃
  linear : ∀ p, (restrict p).IsHomogeneous 1

namespace Slice

/-- Independent linear forms can be prescribed at will. -/
theorem exists_of_independent {p : ℕ → U →ₗ[𝔽₂] 𝕃} {I : Finset ℕ} (independent : LinearIndepOn 𝕃 p I)
    (y : ℕ → MvPolynomial τ 𝕃) (linear : ∀ l, (y l).IsHomogeneous 1) :
    ∃ E : Slice U 𝕃 τ, ∀ l ∈ I, E.restrict (p l) = y l := by
  obtain ⟨f, hf⟩ := LinearIndependent.exists_linearMap_apply_eq independent
    fun l => (⟨y l, linear l⟩ : homogeneousSubmodule τ 𝕃 1)
  exact ⟨⟨Submodule.subtype _ ∘ₗ f, fun p => (f p).2⟩, fun l hl => congrArg Subtype.val (hf ⟨l, hl⟩)⟩

/-- The coordinates of `U` in some basis. -/
def coordinate (i : Fin (finrank 𝔽₂ U)) : U →ₗ[𝔽₂] 𝕃 := Algebra.linearMap 𝔽₂ 𝕃 ∘ₗ (finBasis 𝔽₂ U).coord i

theorem sum_coordinate (p : U →ₗ[𝔽₂] 𝕃) : ∑ i, p (finBasis 𝔽₂ U i) • coordinate i = p :=
  LinearMap.ext fun u => by
    conv_rhs => rw [← (finBasis 𝔽₂ U).sum_equivFun u, map_sum]
    rw [LinearMap.sum_apply]
    exact sum_congr rfl fun i _ => (mul_comm ..).trans ((map_smul p _ _).trans (Algebra.smul_def ..)).symm

/-- On every coset of `U` the function `f` is a polynomial of degree at most `D`, whose terms of degree `D` become `Ω`
on the slice `E`. -/
def Leads (E : Slice U 𝕃 τ) (D : ℕ) (f : BitString n → 𝕃) (Ω : MvPolynomial τ 𝕃) : Prop :=
  ∀ x₀, ∃ Q : MvPolynomial (Fin (finrank 𝔽₂ U)) 𝕃, Q.totalDegree ≤ D ∧
    (∀ u : U, f (x₀ + u.val) = eval (coordinate · u) Q) ∧
    bind₁ (fun i => E.restrict (coordinate i)) (homogeneousComponent D Q) = Ω

variable {E : Slice U 𝕃 τ} {f f' : BitString n → 𝕃} {Ω Ω' : MvPolynomial τ 𝕃}

namespace Leads

theorem congr (h : E.Leads D f Ω) (eq : ∀ x, f x = f' x) : E.Leads D f' Ω := _root_.funext eq ▸ h

theorem zero : E.Leads D 0 0 := fun _ => ⟨0, by simp⟩

theorem const (a : 𝕃) : E.Leads 0 (fun _ => a) (C a) := fun _ => ⟨C a, by simp [homogeneousComponent_zero]⟩

/-- The offset of the coset affects only the constant term of a linear function. -/
theorem linear (p : BitString n →ₗ[𝔽₂] 𝕃) : E.Leads 1 p (E.restrict (p ∘ₗ U.subtype)) := fun x₀ => by
  obtain ⟨c, hc⟩ : ∃ c : Fin (finrank 𝔽₂ U) → 𝕃, ∑ i, c i • coordinate i = p ∘ₗ U.subtype := ⟨_, sum_coordinate _⟩
  have form : (∑ i, C (c i) * X i).IsHomogeneous 1 := .sum _ _ _ fun i _ => (isHomogeneous_X 𝕃 i).C_mul _
  refine ⟨C (p x₀) + ∑ i, C (c i) * X i, (totalDegree_add _ _).trans (max_le (by simp) form.totalDegree_le),
    fun u => ?_, ?_⟩
  · simpa using (LinearMap.congr_fun hc u).symm
  · rw [map_add, homogeneousComponent_of_mem form, homogeneousComponent_eq_zero 1 (C _) (by simp), ← hc]
    simp [smul_eq_C_mul]

theorem add (h : E.Leads D f Ω) (h' : E.Leads D f' Ω') : E.Leads D (f + f') (Ω + Ω') := fun x₀ => by
  obtain ⟨Q, degree, value, rfl⟩ := h x₀
  obtain ⟨Q', degree', value', rfl⟩ := h' x₀
  exact ⟨Q + Q', (totalDegree_add _ _).trans (max_le degree degree'), by simp [value, value'], by simp⟩

theorem mul (h : E.Leads D f Ω) (h' : E.Leads D' f' Ω') : E.Leads (D + D') (f * f') (Ω * Ω') := fun x₀ => by
  obtain ⟨Q, degree, value, rfl⟩ := h x₀
  obtain ⟨Q', degree', value', rfl⟩ := h' x₀
  exact ⟨Q * Q', totalDegree_mul_le degree degree', by simp [value, value'],
    by rw [homogeneousComponent_mul_of_le degree degree', map_mul]⟩

theorem combination {f : ℕ → BitString n → 𝕃} {Ω : ℕ → MvPolynomial τ 𝕃} (h : ∀ j, E.Leads D (f j) (Ω j)) (c : ℕ → 𝕃) :
    ∀ k, E.Leads D (fun x => ∑ j ∈ range k, c j * f j x) (∑ j ∈ range k, C (c j) * Ω j)
  | 0 => zero
  | k + 1 => by
    simp only [sum_range_succ]
    exact (combination h c k).add (zero_add D ▸ (const (c k)).mul (h k))

/-- Terms of lower degree do not show in the leading form. -/
theorem lower (h : E.Leads D f Ω) : E.Leads (D + 1) f 0 := fun x₀ => (h x₀).imp fun Q ⟨degree, value, _⟩ =>
  ⟨degree.trans D.le_succ, value, by rw [homogeneousComponent_eq_zero _ Q (Nat.lt_succ_of_le degree), map_zero]⟩

theorem of_degree {h : BitString n → 𝔽₂} (low : HasDegreeLE h D) :
    E.Leads (D + 1) (fun x => algebraMap 𝔽₂ 𝕃 (h x)) 0 := fun x₀ => by
  obtain ⟨Q, degree, value⟩ := (low.map (algebraMap 𝔽₂ 𝕃)).comp_affine (w := fun (u : U) i => coordinate i u)
    (g := fun u => x₀ + u.val) fun i =>
      (linear (E := E) (Algebra.linearMap 𝔽₂ 𝕃 ∘ₗ LinearMap.proj i) x₀).imp fun _ h => ⟨h.1, h.2.1⟩
  exact ⟨Q, degree.trans D.le_succ, value,
    by rw [homogeneousComponent_eq_zero _ Q (Nat.lt_succ_of_le degree), map_zero]⟩

/-- **One slice is enough.** The rank of the leading form on any one slice bounds the bias on the whole affine subspace,
whatever is added in lower degree. -/
theorem uncorrelated [Fintype τ] [CharP 𝕃 2] {f : BitString n → 𝔽₂}
    (leads : E.Leads (D + 1) (fun x => algebraMap 𝔽₂ 𝕃 (f x)) Ω) (x₀ : BitString n) :
    Uncorrelated (affineSource x₀ U) D (1 - 2 * ρ Ω) f := fun h low => by
  obtain ⟨Q, degree, value, form⟩ := leads.add (of_degree low) x₀
  let point := (finBasis 𝔽₂ U).equivFun.symm
  calc bias (affineSource x₀ U) (fun x => f x + h x)
      = bias (unif _) fun v => f (x₀ + (point v).val) + h (x₀ + (point v).val) :=
        congrArg abs (ex_unif_equiv point.toEquiv _).symm
    _ ≤ 1 - 2 * ρ (homogeneousComponent (D + 1) Q) :=
        rank_bounds_bias 𝕃 _ _ _ Q D.succ_pos degree fun v => (map_add ..).trans <| (value (point v)).trans <| by
          simp only [coordinate, point, LinearMap.comp_apply, Basis.coord_equivFun_symm, Algebra.linearMap_apply]
    _ ≤ 1 - 2 * ρ Ω := by
        have := slicing_lowers_rank 𝕃 _ τ (homogeneousComponent (D + 1) Q) _ fun i => E.linear (coordinate i)
        rw [form, add_zero] at this
        linarith

end Leads

end Slice

end AffineExtractors
