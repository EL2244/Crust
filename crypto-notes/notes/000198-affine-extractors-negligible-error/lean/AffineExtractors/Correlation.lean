import AffineExtractors.Sources
import Shared.Algebra.MvPolynomial.Functions
import Shared.Probability.Fourier.Bias

/-!
# Functions that ignore everything of lower degree

The property `Uncorrelated` survives three operations: adding a function of lower degree, adding a function that is
frozen on the cosets of a subspace where the property holds, and reading the input through a linear map.
-/

noncomputable section

namespace AffineExtractors

open Finset Module

variable {n m l d d' : ℕ} {ε ε' : ℝ} {ι κ : Type*}

/-! ## The degree of a map -/

/-- Every coordinate of `F` has degree at most `d`. -/
def MapDegreeLE (F : BitString n → ι → 𝔽₂) (d : ℕ) : Prop := ∀ i, HasDegreeLE (fun x => F x i) d

namespace MapDegreeLE

variable {F : BitString n → ι → 𝔽₂}

theorem mono (h : MapDegreeLE F d) (le : d ≤ d') : MapDegreeLE F d' := fun i => (h i).mono le

theorem sum {s : Finset κ} {F : κ → BitString n → ι → 𝔽₂} (h : ∀ j ∈ s, MapDegreeLE (F j) d) :
    MapDegreeLE (fun x => ∑ j ∈ s, F j x) d :=
  fun i => (HasDegreeLEIn.sum fun j hj => h j hj i).congr fun _ => (Finset.sum_apply ..).symm

theorem dotProduct [Fintype ι] (h : MapDegreeLE F d) (c : ι → 𝔽₂) : HasDegreeLE (fun x => c ⬝ᵥ F x) d :=
  .sum fun i _ => (h i).const_mul (c i)

theorem comp_linear (h : MapDegreeLE F d) (A : BitString l →ₗ[𝔽₂] BitString n) : MapDegreeLE (fun x => F (A x)) d :=
  fun i => by simpa using (h i).comp_linear_add A 0

/-- Choosing a function of degree `d'` by some bits of degree `d` adds `d` to the degree for each bit. -/
theorem select [Fintype ι] (h : MapDegreeLE F d) {g : (ι → 𝔽₂) → BitString n → 𝔽₂} (hg : ∀ v, HasDegreeLE (g v) d') :
    HasDegreeLE (fun x => g (F x) x) (Fintype.card ι * d + d') := by
  classical
  have bit : ∀ a b : 𝔽₂, a + (b + 1) = if a = b then 1 else 0 := by decide
  have indicator (v : ι → 𝔽₂) : HasDegreeLE (fun x => if F x = v then 1 else 0) (Fintype.card ι * d) := by
    have := HasDegreeLEIn.prod (I := univ) fun i _ => (h i).add (.const (v i + 1))
    refine (this.mono (by simp)).congr fun x => ?_
    simp only [bit, prod_boole, mem_univ, forall_const, funext_iff]
  exact (HasDegreeLEIn.sum (I := univ) fun v _ => (indicator v).mul (hg v)).congr fun x => by simp

end MapDegreeLE

/-! ## Correlation with lower degree -/

theorem bias_le_one {α : Type*} (X : Law α) (f : α → 𝔽₂) : bias X f ≤ 1 :=
  X.abs_ex_le_const fun _ => (abs_bitSign _).le

/-- A function that is balanced on every coset of a subspace is balanced on their union. -/
theorem bias_le_of_cosets {U W : Submodule 𝔽₂ (BitString n)} {f : BitString n → 𝔽₂} (le : W ≤ U)
    (h : ∀ x, bias (affineSource x W) f ≤ ε) (x₀ : BitString n) : bias (affineSource x₀ U) f ≤ ε := by
  rw [← affineSource_bind le]
  exact Law.abs_ex_le_const (affineSource x₀ U) h

namespace Uncorrelated

variable {X : Law (BitString n)} {f g : BitString n → 𝔽₂} {U W : Submodule 𝔽₂ (BitString n)}

theorem mono (h : Uncorrelated X d ε f) (hd : d' ≤ d) (hε : ε ≤ ε') : Uncorrelated X d' ε' f :=
  fun g hg => (h g (hg.mono hd)).trans hε

theorem congr (h : Uncorrelated X d ε f) (eq : ∀ x, f x = g x) : Uncorrelated X d ε g := funext eq ▸ h

theorem bias_le (h : Uncorrelated X d ε f) : bias X f ≤ ε := by simpa using h _ (.const 0)

/-- Terms of lower degree are ignored. -/
theorem add_lower (h : Uncorrelated X d ε f) (hg : HasDegreeLE g d) : Uncorrelated X d ε fun x => f x + g x :=
  fun g' hg' => by simpa only [add_assoc] using h _ (hg.add hg')

/-- Terms of any degree are ignored if they are frozen, that is, constant on the cosets of a subspace `W`. -/
theorem add_frozen (h : ∀ x, Uncorrelated (affineSource x W) d ε f) (le : W ≤ U)
    (frozen : ∀ x, ∀ w ∈ W, g (x + w) = g x) (x₀ : BitString n) :
    Uncorrelated (affineSource x₀ U) d ε fun x => f x + g x := fun g' hg' =>
  bias_le_of_cosets le (fun x => by
    simpa only [bias, ex_affineSource, fun w : W => frozen x w w.2] using (h x).add_lower (.const (g x)) g' hg') x₀

/-- A function of a linear image `A x` ignores lower degree in all of `x`, and not only in `A x`. On the cosets of a
subspace that `A` maps bijectively onto the image, `x` is an affine function of `A x`. -/
theorem comp_linear {f : BitString m → 𝔽₂} (A : BitString n →ₗ[𝔽₂] BitString m)
    (h : ∀ y, Uncorrelated (affineSource y (U.map A)) d ε f) (x₀ : BitString n) :
    Uncorrelated (affineSource x₀ U) d ε fun x => f (A x) := fun g hg => by
  obtain ⟨back, hback⟩ : ∃ back : BitString m →ₗ[𝔽₂] BitString n, ∀ v ∈ U.map A, back v ∈ U ∧ A (back v) = v := by
    obtain ⟨s, hs⟩ := (A.submoduleMap U).exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.2 (A.submoduleMap_surjective U))
    obtain ⟨back, rfl⟩ := s.exists_extend
    exact ⟨U.subtype ∘ₗ back, fun v hv => ⟨(back v).2, congrArg Subtype.val (LinearMap.congr_fun hs ⟨v, hv⟩)⟩⟩
  refine bias_le_of_cosets (W := (U.map A).map back) (by rintro _ ⟨v, hv, rfl⟩; exact (hback v hv).1) (fun x => ?_) x₀
  have coset : affineSource x ((U.map A).map back) = ((affineSource 0 (U.map A)).map back).map (x + ·) := by
    rw [affineSource_map]
    exact Law.ext' fun φ => by simp [ex_affineSource]
  refine le_of_eq_of_le ?_ (h (A x) _ (hg.comp_linear_add back (x - back (A x))))
  simp only [coset, bias, Law.ex_map, ex_affineSource]
  refine congrArg _ (Law.ex_congr _ fun v => ?_)
  simp only [zero_add, map_add, (hback v v.2).2]
  congr 3
  abel

end Uncorrelated

/-- Every nonzero parity of the output of `F` is uncorrelated with degree `d`. -/
def Ignores (X : Law (BitString n)) (d : ℕ) (ε : ℝ) (F : BitString n → BitString m) : Prop :=
  ∀ c ≠ 0, Uncorrelated X d ε fun x => c ⬝ᵥ F x

namespace Ignores

variable {X : Law (BitString n)} {F : BitString n → BitString m}

theorem mono (h : Ignores X d ε F) (hd : d' ≤ d) (hε : ε ≤ ε') : Ignores X d' ε' F := fun c hc => (h c hc).mono hd hε

end Ignores

end AffineExtractors
