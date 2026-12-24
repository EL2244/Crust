import DeterminantPCP.Curve.Points

/-!
# The code

A word of the code lists the values of a form of weight 2 at the points over `t = 0`. A nonzero form gives a nonzero word,
because it has few zeros. The code is stable under raising every symbol to the power `q`, and so its systematic
generator matrix has entries in the field with `q` elements.
-/

noncomputable section

namespace DeterminantPCP.Curve

open PowerSeries Finset

variable (k : Type) [Field k] (ℓ n : ℕ)

/-- The values of a form at the points. -/
def word : ((torsion k ℓ n → k⟦X⟧) → k⟦X⟧) →ₗ[k] Point k ℓ n → k where
  toFun f σ := constantCoeff (f (reciprocal k ℓ n ∘ σ.val))
  map_add' _ _ := funext fun _ => by simp
  map_smul' _ _ := funext fun _ => by simp

/-- The words of the forms of weight at most 2. -/
def code : Submodule k (Point k ℓ n → k) := .map (word k ℓ n)
  { carrier := {f | IsForm (ℓ - 1) 2 f}
    zero_mem' := IsForm.const .zero
    add_mem' := IsForm.add
    smul_mem' a _ h := IsForm.smul h a }

variable {k ℓ n} {f : (torsion k ℓ n → k⟦X⟧) → k⟦X⟧}

theorem word_apply (σ : Point k ℓ n) : word k ℓ n f σ = constantCoeff (f (reciprocal k ℓ n ∘ σ.val)) := rfl

variable [CharP k 2] [Admissible ℓ]

/-- Raising the value of `1 / v` to the power `q` gives the value of `1 / (v + φ v)`, at all points at once. -/
theorem exists_word_eq_pow {m : ℕ} (hf : IsForm (ℓ - 1) m f) :
    ∃ g, IsForm (ℓ - 1) m g ∧ ∀ σ, word k ℓ n g σ = word k ℓ n f σ ^ ℓ ^ 2 := by
  have value {v : k⟦X⟧} (hv : v ∈ torsion k ℓ n) : constantCoeff (Ring.inverse v) = (constantCoeff v)⁻¹ := by
    obtain rfl | ne := eq_or_ne v 0
    · simp
    · exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, Ring.inverse_mul_cancel _ (isUnit_of_mem_torsion hv ne), map_one])
  simp only [word_apply]
  induction hf with
  | @const _ c _ => exact ⟨_, .const (.const (constantCoeff c ^ ℓ ^ 2)), fun _ => constantCoeff_C _⟩
  | add _ _ h h' =>
    obtain ⟨⟨g, hg, eq⟩, g', hg', eq'⟩ := h, h'
    exact ⟨_, hg.add hg', fun σ => by simp only [map_add, eq, eq', add_pow_q]⟩
  | var_mul v _ h =>
    have next := φ_mem_torsion v.2
    obtain ⟨⟨g, hg, eq⟩, g', hg', eq'⟩ := h, exists_form_inverse (add_mem_fiber v.2 next)
    refine ⟨_, hg.mul hg', fun σ => ?_⟩
    rw [map_mul, eq, eq', value (Point.smul_mem σ (add_mem_fiber v.2 next)), Point.map_add σ v.2 next, Point.map_φ σ v.2,
      constantCoeff_add_φ, ← inv_pow, ← value (Point.smul_mem σ v.2), Point.smul_eq σ v.2, map_mul, mul_pow, mul_comm]
    rfl

variable [IsAlgClosed k]

theorem eq_zero_of_word_eq_zero (hf : IsForm (ℓ - 1) 2 f) (zero : word k ℓ n f = 0) : f (reciprocal k ℓ n) = 0 := by
  have := ell_bounds ℓ
  by_contra nonzero
  have few := (areBranches k ℓ n).zeros_le hf nonzero (fun _ => 1) fun σ => by
    rw [pow_one]; exact X_dvd_iff.2 (congrFun zero σ)
  rw [← Fintype.card_eq_sum_ones] at few
  have := Nat.le_of_mul_le_mul_right few Fintype.card_pos
  omega

/-- Independent functions of weight at most 2 give independent words. -/
theorem card_le_finrank_code {ι : Type} [Fintype ι] {b : ι → k⟦X⟧} (independent : LinearIndependent k b)
    (weight : ∀ i, ∃ f, IsForm (ℓ - 1) 2 f ∧ f (reciprocal k ℓ n) = b i) :
    Fintype.card ι ≤ Module.finrank k (code k ℓ n) := by
  choose f hf value using weight
  refine LinearIndependent.fintype_card_le_finrank (b := fun i => (⟨word k ℓ n (f i), f i, hf i, rfl⟩ : code k ℓ n))
    (Fintype.linearIndependent_iff.2 fun c relation => Fintype.linearIndependent_iff.1 independent c ?_)
  simpa only [value] using eq_zero_of_word_eq_zero (IsForm.sum univ fun i => (hf i).smul (c i))
    (funext fun σ => by simpa [word_apply, Finset.sum_apply] using congrFun (congrArg Subtype.val relation) σ)

theorem finrank_code_le : Module.finrank k (code k ℓ n) ≤ Fintype.card (Point k ℓ n) := by
  simpa using (code k ℓ n).finrank_le

end DeterminantPCP.Curve
