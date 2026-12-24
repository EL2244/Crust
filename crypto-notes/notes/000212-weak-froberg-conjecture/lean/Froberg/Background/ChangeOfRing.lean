import Froberg.Background.ModSquares
/-!
# Changing the ring

A cokernel does not grow when the field is extended. So lower bounds may be proved over an infinite field.
-/
noncomputable section
namespace Froberg
open Module Submodule Matrix

variable {F K R R' α β ι : Type*} [Field F] [Field K] [Algebra F K] [CommRing R] [Algebra F R] [CommRing R']
  [Algebra K R'] {forms : ℕ → Submodule F R} {forms' : ℕ → Submodule K R'} {φ : R →+* R'}

/-- The homomorphism `φ` preserves degrees, and its image spans R' over the field K, which contains F. -/
structure IsSpanningHom (forms : ℕ → Submodule F R) (forms' : ℕ → Submodule K R') (φ : R →+* R') : Prop where
  map_smul : ∀ (c : F) a, φ (c • a) = algebraMap F K c • φ a
  mem : ∀ {e a}, a ∈ forms e → φ a ∈ forms' e
  spans : ∀ e (E : Submodule K R'), (∀ a ∈ forms e, φ a ∈ E) → forms' e ≤ E

/-- Apply such a homomorphism to the entries of a tuple. -/
def CommutingTuple.map {d : α → ℕ} (A : CommutingTuple forms d) (hφ : IsSpanningHom forms forms' φ) :
    CommutingTuple forms' d where
  size := A.size
  size_pos := A.size_pos
  matrix i := (A.matrix i).map φ
  degree i a b := hφ.mem (A.degree i a b)
  commute i l := (A.commute i l).map φ.mapMatrix

namespace IsSpanningHom
variable [ConnectedGrading forms] (hφ : IsSpanningHom forms forms' φ)
include hφ

/-- The cokernel of a family that contains the nonzero images of the Aᵢ is no larger than that of the Aᵢ. -/
theorem normalizedSeries_le [Fintype ι] {A : α → Matrix ι ι R} {B : β → Matrix ι ι R'}
    (h : ∀ i, (A i).map φ = 0 ∨ ∃ l, (A i).map φ = B l) : normalizedSeries forms' B ≼ normalizedSeries forms A := by
  classical
  intro e
  let θ : (ι → R) →ₛₗ[algebraMap F K] ι → R' :=
    { toFun v := φ ∘ v
      map_add' _ _ := funext fun _ => map_add φ _ _
      map_smul' _ _ := funext fun _ => hφ.map_smul _ _ }
  simp only [normalizedSeries, PowerSeries.coeff_mk]
  gcongr
  refine dimModulo_le_of_map (V := free forms ι e) θ (fun _ _ hv => mem_comap.1 (span_le.2 ?_ hv))
    fun E _ hE => vectors_le fun k => hφ.spans e (E.comap (.single K (fun _ => R') k)) fun a ha => ?_
  · rintro _ ⟨i, v, rfl⟩
    have : θ (A i *ᵥ v) = (A i).map φ *ᵥ θ v := by ext; simp [θ, mulVec, dotProduct]
    rw [SetLike.mem_coe, mem_comap, this]
    obtain zero | ⟨l, hl⟩ := h i
    · rw [zero, zero_mulVec]; exact zero_mem _
    · exact subset_span ⟨l, θ v, by rw [hl]⟩
  · have : θ (Pi.single k a) = Pi.single k (φ a) := by ext l; by_cases h : l = k <;> simp [θ, h]
    exact mem_comap.2 (this ▸ hE _ (single_mem_vectors k ha) :)

theorem series_map_le {d : α → ℕ} (A : CommutingTuple forms d) : (A.map hφ).series ≼ A.series :=
  hφ.normalizedSeries_le fun i => .inr ⟨i, rfl⟩

theorem hilbertSeries_le [ConnectedGrading forms'] (f : α → R) :
    hilbertSeries forms' (fun i => φ (f i)) ≼ hilbertSeries forms f := by
  rw [← normalizedSeries_size_one, ← normalizedSeries_size_one]
  exact hφ.normalizedSeries_le fun i => .inr ⟨i, by ext a b; simp [Subsingleton.elim a b]⟩

end IsSpanningHom

variable (F K) (n : ℕ)
open MvPolynomial

/-- Extending the field of the polynomial ring. -/
theorem Poly.isSpanningHom_map :
    IsSpanningHom (Poly.forms F n) (Poly.forms K n) (MvPolynomial.map (algebraMap F K)) where
  map_smul c p := by rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C]
  mem h := IsHomogeneous.map h _
  spans e E h := Poly.forms_le fun μ hμ => by simpa [map_monomial] using h _ (isHomogeneous_monomial 1 hμ)

/-- Reducing modulo the squares of the variables. -/
theorem ModSquares.isSpanningHom_mk :
    IsSpanningHom (Poly.forms F n) (ModSquares.forms F n) (ModSquares.mk F n).toRingHom where
  map_smul c p := map_smul (ModSquares.mk F n) c p
  mem h := ⟨_, h, rfl⟩
  spans _ _ h := map_le_iff_le_comap.2 h

/-- Extending the field of Rₙ. -/
theorem ModSquares.exists_isSpanningHom : ∃ φ, IsSpanningHom (ModSquares.forms F n) (ModSquares.forms K n) φ := by
  have hψ := Poly.isSpanningHom_map F K n
  let ψ := (ModSquares.mk K n).toRingHom.comp (MvPolynomial.map (algebraMap F K))
  obtain ⟨φ, hφ⟩ : ∃ φ : ModSquares F n →+* ModSquares K n, ∀ p, φ (ModSquares.mk F n p) = ψ p :=
    ⟨Ideal.Quotient.lift _ ψ fun _ hp => Ideal.span_le (I := RingHom.ker ψ) |>.2
      (Set.range_subset_iff.2 fun j => by simpa [ψ, sq, var] using var_mul_self (F := K) j) hp, fun _ => rfl⟩
  refine ⟨φ, fun c a => ?_, ?_, fun e E h => map_le_iff_le_comap.2 (hψ.spans e _ fun p hp => ?_)⟩
  · obtain ⟨p, rfl⟩ := mk_surjective a
    rw [← map_smul, hφ, hφ]
    exact (congrArg (ModSquares.mk K n) (hψ.map_smul c p)).trans (map_smul _ _ _)
  · rintro e _ ⟨p, hp, rfl⟩
    exact ⟨_, hψ.mem hp, (hφ p).symm⟩
  · exact mem_comap.2 (hφ p ▸ h _ ⟨p, hp, rfl⟩ : ψ p ∈ E)

end Froberg
