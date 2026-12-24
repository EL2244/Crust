import Shared.LinearAlgebra.Subspaces
import TestableCodes.Construction.Rate
import TestableCodes.Construction.Torus
import TestableCodes.Definitions

/-!
# The label code (Section 4.2)

The torus preserves `ℬ` and splits it into at most `q³` eigenspaces. The label code `Z` is a large one. So it still has
constant rate, and each symmetry leaves all labels unchanged, up to a common scalar.
-/

noncomputable section

namespace TestableCodes
open Finset

variable {F : Type} [Field F] [Fintype F] [Alphabet F] {r ν n : ℕ} {δ : ℝ}

/-! ## The characters of the torus -/

/-- The character with the exponents `a`. -/
def character (a : ZMod 3 → Fin (Fintype.card F - 1)) : Torus F →* F where
  toFun τ := ∏ i, (τ i : F) ^ (a i : ℕ)
  map_one' := by simp
  map_mul' τ τ' := by simp [mul_pow, prod_mul_distrib]

/-- The characters are orthogonal. Their number `(q - 1)³` is odd, and so it counts as `1`. -/
theorem sum_character [DecidableEq F] (τ : Torus F) : ∑ a, character a τ = if τ = 1 then 1 else 0 := by
  have geometric (c : Fˣ) : ∑ j : Fin (Fintype.card F - 1), (c : F) ^ (j : ℕ) = if c = 1 then 1 else 0 := by
    split_ifs with h
    · simp [h, Nat.cast_sub Fintype.card_pos, FiniteField.cast_card_eq_zero, CharTwo.neg_eq]
    · rw [Fin.sum_univ_eq_sum_range ((c : F) ^ ·), geom_sum_eq (by simpa using h),
        FiniteField.pow_card_sub_one_eq_one _ c.ne_zero, sub_self, zero_div]
  refine (Fintype.prod_sum fun i (j : Fin (Fintype.card F - 1)) => (τ i : F) ^ (j : ℕ)).symm.trans ?_
  simp [geometric, prod_boole, funext_iff]

/-! ## A large eigenspace -/

namespace LocalCodes
variable (Λ : LocalCodes F r δ) {f : G F ν → F} {k : ZMod 3} {χ : Torus F →* F}

theorem conjugate_mem_left (hf : f ∈ Λ.left ν k) (τ : Torus F) : (fun g => f (τ • g)) ∈ Λ.left ν k := fun g => by
  obtain ⟨c, hc⟩ := smul_heis (ν := ν) τ k
  simp only [smul_mul', hc]
  exact Λ.comp_mem (hf (τ • g)) fun i => (hasDegreeLE_apply i).const_mul (c i)

theorem conjugate_mem_twoSided (hf : f ∈ Λ.twoSided ν) (τ : Torus F) : (fun g => f (τ • g)) ∈ Λ.twoSided ν :=
  Λ.mem_twoSided.2 fun k => (Λ.mem_twoSided.1 hf k).imp (Λ.conjugate_mem_left · τ) fun right => by
    simpa only [mem_right, smul_inv'] using Λ.conjugate_mem_left (Λ.mem_right.1 right) τ

variable (ν) in
/-- The words of `ℬ` that satisfy equation (4.2) for the character `χ`. -/
def eigenspace (χ : Torus F →* F) : LinearCode F (G F ν) :=
  Λ.twoSided ν ⊓ ⨅ τ : Torus F, Module.End.eigenspace (LinearMap.funLeft F F fun g : G F ν => τ • g) (χ τ)

theorem mem_eigenspace : f ∈ Λ.eigenspace ν χ ↔ f ∈ Λ.twoSided ν ∧ ∀ (τ : Torus F) g, f (τ • g) = χ τ * f g := by
  simp [eigenspace, funext_iff]

/-- Every word of `ℬ` is the sum of its projections to the eigenspaces. -/
theorem twoSided_le_iSup : Λ.twoSided ν ≤ ⨆ a, Λ.eigenspace ν (character a) := fun f hf => by
  classical
  have component (χ : Torus F →* F) : (∑ τ : Torus F, χ τ • fun g => f (τ⁻¹ • g)) ∈ Λ.eigenspace ν χ := by
    refine Λ.mem_eigenspace.2
      ⟨Submodule.sum_mem _ fun τ _ => Submodule.smul_mem _ _ (Λ.conjugate_mem_twoSided hf τ⁻¹), fun σ g => ?_⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
    exact (Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun τ => by simp [mul_smul, mul_assoc]).symm
  have sum : (∑ a, ∑ τ : Torus F, character a τ • fun g => f (τ⁻¹ • g)) = f := by
    rw [sum_comm]
    simp [← sum_smul, sum_character]
  exact sum ▸ Submodule.sum_mem _ fun a _ => Submodule.mem_iSup_of_mem a (component _)

/-- Some eigenspace has dimension at least `|G| / q ^ 27`. -/
theorem exists_large_eigenspace (ν : ℕ) : ∃ χ, Fintype.card (G F ν) ≤ Fintype.card F ^ 27 * (Λ.eigenspace ν χ).dim := by
  have : NeZero (Fintype.card F - 1) := ⟨Nat.sub_ne_zero_of_lt Fintype.one_lt_card⟩
  obtain ⟨a, largest⟩ := Finite.exists_max fun a => (Λ.eigenspace ν (character a)).dim
  refine ⟨character a, ?_⟩
  calc Fintype.card (G F ν) ≤ Fintype.card F ^ 24 * (Λ.twoSided ν).dim := Λ.card_le_dim_twoSided ν
    _ ≤ Fintype.card F ^ 24 * ∑ b, (Λ.eigenspace ν (character b)).dim :=
      Nat.mul_le_mul_left _ ((Submodule.finrank_mono Λ.twoSided_le_iSup).trans (Submodule.finrank_iSup_le _))
    _ ≤ Fintype.card F ^ 24 * (Fintype.card F ^ 3 * (Λ.eigenspace ν (character a)).dim) := by
      refine Nat.mul_le_mul_left _ ((sum_le_card_nsmul _ _ _ fun b _ => largest b).trans (Nat.mul_le_mul_right _ ?_))
      simpa using Nat.pow_le_pow_left (Nat.sub_le (Fintype.card F) 1) 3
    _ = _ := by ring

end LocalCodes

/-! ## Labels -/

/-- **The labels.** The positions of the testable code are identified, as a vector space over `F₂`, with a large
eigenspace `Z` of `ℬ`. -/
structure Labels (Λ : LocalCodes F r δ) (ν n : ℕ) where
  χ : Torus F →* F
  label : Position n →ₗ[F₂] G F ν → F
  injective : Function.Injective label
  range_eq : Set.range label = Λ.eigenspace ν χ
  /-- The label code has constant rate (equation 4.3). -/
  rate : Fintype.card (G F ν) ≤ Fintype.card F ^ 27 * n

theorem LocalCodes.exists_labels (Λ : LocalCodes F r δ) (ν : ℕ) : ∃ n, Nonempty (Labels Λ ν n) := by
  obtain ⟨χ, large⟩ := Λ.exists_large_eigenspace ν
  let coordinates := (Module.finBasis F₂ (Λ.eigenspace ν χ)).equivFun.symm
  refine ⟨_, ⟨χ, (Λ.eigenspace ν χ).subtype.restrictScalars F₂ ∘ₗ coordinates.toLinearMap,
    Subtype.val_injective.comp coordinates.injective, (coordinates.surjective.range_comp _).trans Subtype.range_coe,
    large.trans (Nat.mul_le_mul_left _ ?_)⟩⟩
  rw [← Module.finrank_mul_finrank F₂ F, Alphabet.finrank_eq]
  exact Nat.le_mul_of_pos_left _ (NeZero.pos _)

namespace Labels
variable {Λ : LocalCodes F r δ} (Z : Labels Λ ν n)

theorem label_mem (z : Position n) : Z.label z ∈ Λ.twoSided ν := (Λ.mem_eigenspace.1 (Z.range_eq.le ⟨z, rfl⟩)).1

theorem label_smul (z : Position n) (τ : Torus F) (g : G F ν) : Z.label z (τ • g) = Z.χ τ * Z.label z g :=
  (Λ.mem_eigenspace.1 (Z.range_eq.le ⟨z, rfl⟩)).2 τ g

include Z

theorem pos : 0 < n := Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le Z.rate)

/-- A position has no more bits than its label (equation 4.3). -/
theorem le_length : n ≤ bits F * Fintype.card (G F ν) := by
  simpa [Module.finrank_pi_fintype, Alphabet.finrank_eq, mul_comm] using
    LinearMap.finrank_le_finrank_of_injective Z.injective

end Labels

end TestableCodes
