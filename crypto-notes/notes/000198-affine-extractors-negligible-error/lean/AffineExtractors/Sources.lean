import AffineExtractors.Definitions
import Shared.Complexity.Math.Counting
import Shared.LinearAlgebra.Subspaces
import Shared.Probability.Basic

/-!
# Affine sources

An affine source is a mixture of the cosets of any smaller subspace, and its image under a linear map is again an affine
source. An extractor may be given padded inputs, and its output may be cut short.
-/

noncomputable section

namespace AffineExtractors

open Module
open Complexity (orZero)

variable {n m l k k' : ℕ} {ε ε' : ℝ} {U W : Submodule 𝔽₂ (BitString n)}

/-! ## Padding and cutting strings -/

/-- The first `m` bits of a string, which is padded with zeros if it is shorter. -/
def resize (m : ℕ) : BitString n →ₗ[𝔽₂] BitString m where
  toFun x i := orZero x i
  map_add' x y := funext fun i => by by_cases h : i.val < n <;> simp [orZero, h]
  map_smul' c x := funext fun i => by by_cases h : i.val < n <;> simp [orZero, h]

theorem resize_of_le (h : m ≤ n) (x : BitString n) (i : Fin m) : resize m x i = x (i.castLE h) :=
  dite_eq_left (i.2.trans_le h)

theorem resize_self (x : BitString n) : resize n x = x := funext (resize_of_le le_rfl x)

theorem resize_resize (h : n ≤ m) (x : BitString n) : resize n (resize m x) = x :=
  funext fun i => (resize_of_le h _ i).trans (dite_eq_left i.2)

theorem resize_injective (h : n ≤ m) : Function.Injective (resize (n := n) m) :=
  Function.LeftInverse.injective (resize_resize h)

theorem resize_surjective (h : m ≤ n) : Function.Surjective (resize (n := n) m) := fun y => ⟨_, resize_resize h y⟩

theorem card_bitString (n : ℕ) : Fintype.card (BitString n) = 2 ^ n := by simp

/-! ## Cosets and images -/

theorem ex_affineSource (x₀ : BitString n) (φ : BitString n → ℝ) :
    (affineSource x₀ U).ex φ = (unif U).ex fun u => φ (x₀ + u.val) := rfl

/-- An affine source gives probability `2 ^ -dim U` to each point of `x₀ + U`, and none to any other. -/
theorem mass_affineSource (x₀ x : BitString n) [Decidable (x - x₀ ∈ U)] :
    (affineSource x₀ U).mass x = if x - x₀ ∈ U then 2⁻¹ ^ finrank 𝔽₂ U else 0 := by
  let _ := Fintype.ofFinite U
  split_ifs with h
  · have : ∀ u : U, x₀ + u.val = x ↔ u = ⟨x - x₀, h⟩ := fun u => by rw [Subtype.ext_iff, eq_sub_iff_add_eq']
    refine ((unif U).pr_congr this).trans ?_
    simp [pr_unif_eq, Module.card_eq_pow_finrank (K := 𝔽₂) (V := U)]
  · exact (unif U).pr_eq_zero fun u (e : x₀ + u.val = x) => h (by simp [← e])

/-- A source is a mixture of the cosets of any subspace of its direction space. -/
theorem affineSource_bind (h : W ≤ U) (x₀ : BitString n) :
    ((affineSource x₀ U).bind fun x => affineSource x W) = affineSource x₀ U := Law.ext' fun φ => by
  have shift (w : W) : ((unif U).ex fun u => φ (x₀ + u.val + w.val)) = (affineSource x₀ U).ex φ := by
    simp only [add_assoc]
    exact ex_unif_comp (law_add_right (⟨w, h w.2⟩ : U)) fun u => φ (x₀ + u.val)
  exact (Law.ex_comm (unif U) (unif W) _).trans ((Law.ex_congr _ shift).trans (Law.ex_const _ _))

theorem affineSource_map (A : BitString n →ₗ[𝔽₂] BitString m) (x₀ : BitString n) :
    (affineSource x₀ U).map A = affineSource (A x₀) (U.map A) := Law.ext' fun φ => by
  simp only [Law.ex_map, ex_affineSource, map_add]
  exact ex_unif_comp (law_of_surjective (A.submoduleMap U).toAddMonoidHom (A.submoduleMap_surjective U))
    fun v => φ (A x₀ + v.val)

/-- Fixing `m` linear bits costs at most `m` dimensions. -/
theorem finrank_le_finrank_inf_ker_add (A : BitString n →ₗ[𝔽₂] BitString m) (U : Submodule 𝔽₂ (BitString n)) :
    finrank 𝔽₂ U ≤ finrank 𝔽₂ (U ⊓ LinearMap.ker A : Submodule 𝔽₂ _) + m := by
  rw [← Submodule.finrank_map_add_finrank_inf_ker A U, add_comm]
  exact Nat.add_le_add_left ((U.map A).finrank_le_card.trans (Fintype.card_fin m).le) _

/-! ## Extractors -/

namespace IsAffineExtractor

variable {AExt : BitString n → BitString m}

theorem mono (h : IsAffineExtractor k ε AExt) (hk : k ≤ k') (hε : ε ≤ ε') : IsAffineExtractor k' ε' AExt :=
  fun x₀ U hU => (h x₀ U (hk.trans hU)).mono hε

/-- It is enough to consider sources of dimension exactly `k`. -/
theorem of_finrank_eq
    (h : ∀ x₀ (U : Submodule 𝔽₂ (BitString n)), finrank 𝔽₂ U = k → Close ε ((affineSource x₀ U).map AExt) (unif _)) :
    IsAffineExtractor k ε AExt := fun x₀ U hU => by
  obtain ⟨W, le, dim⟩ := U.exists_le_finrank_eq hU
  have := Close.bind (affineSource x₀ U) fun x => h x W dim
  rwa [← Law.bind_map, affineSource_bind le, Law.bind_const] at this

/-- An extractor works on every linear image of a source that keeps enough dimension. -/
theorem close_comp (h : IsAffineExtractor k ε AExt) (A : BitString l →ₗ[𝔽₂] BitString n) (x₀ : BitString l)
    {U : Submodule 𝔽₂ (BitString l)} (hU : k ≤ finrank 𝔽₂ (U.map A)) :
    Close ε ((affineSource x₀ U).map fun x => AExt (A x)) (unif _) := by
  rw [← Law.map_map _ A, affineSource_map]
  exact h _ _ hU

theorem pad_input (h : IsAffineExtractor k ε AExt) (le : l ≤ n) :
    IsAffineExtractor k ε fun x : BitString l => AExt (resize n x) := fun x₀ U hU =>
  h.close_comp _ x₀ (by rwa [Submodule.finrank_map_of_injective (resize_injective le)])

theorem cut_output (h : IsAffineExtractor k ε AExt) (le : l ≤ m) : IsAffineExtractor k ε fun x => resize l (AExt x) :=
  fun x₀ U hU => by
    have uniform : (unif (BitString m)).map (resize l) = unif _ :=
      law_of_surjective (resize l).toAddMonoidHom (resize_surjective le)
    simpa only [Law.map_map, uniform] using (h x₀ U hU).map (resize l)

end IsAffineExtractor

end AffineExtractors
