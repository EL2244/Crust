import AffineExtractors.Correlation
import AffineExtractors.Pattern.Conjugates
import AffineExtractors.Pattern.Shape

/-!
# The degree of `P`

The conjugates are linear in the bits, and multiplication in the field is bilinear. So `P` has degree at most `2R + 3`
as a map on bits, although its degree as a polynomial in `x` is huge.
-/

namespace AffineExtractors.BinaryField

variable {n m T R : ℕ} (𝕃 : BinaryField n)

theorem degree_bitsP (pos : 0 < R) (π : BitString n →ₗ[𝔽₂] BitString m) :
    MapDegreeLE (fun x => π (𝕃.bitsP T R x)) (2 * R + 3) := by
  have graded : Graded fun D (f : BitString n → 𝕃) (_ : ℕ) => ∀ φ : 𝕃 →ₗ[𝔽₂] 𝔽₂, HasDegreeLE (fun x => φ (f x)) D := by
    refine ⟨fun _ φ => .const (φ 0), fun h h' φ => ((h φ).add (h' φ)).congr fun _ => (map_add ..).symm,
      fun {_ _ f _ _ _} h h' φ => ?_⟩
    let b := Module.finBasis 𝔽₂ 𝕃
    refine (HasDegreeLEIn.sum (I := .univ) fun i _ =>
      (h (b.coord i)).mul (h' (φ ∘ₗ LinearMap.mulLeft 𝔽₂ (b i)))).congr fun x => ?_
    conv_rhs => rw [Pi.mul_apply, ← b.sum_equivFun (f x), Finset.sum_mul, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_mul_assoc, map_smul φ]; rfl
  have pattern := graded.pattern (T := T) (g := n / (R + 12)) (y := fun j => 𝕃.conjugate j) (z := 0) pos
    fun j φ => (φ ∘ₗ 𝕃.conjugate j).hasDegreeLE
  exact fun i => pattern ((LinearMap.proj i : BitString m →ₗ[𝔽₂] 𝔽₂) ∘ₗ π ∘ₗ 𝕃.ofBits.symm.toLinearMap)

end AffineExtractors.BinaryField
