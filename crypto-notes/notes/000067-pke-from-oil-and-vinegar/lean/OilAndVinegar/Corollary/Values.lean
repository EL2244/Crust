import OilAndVinegar.Corollary.Subspaces

/-!
# Outside the oil space, the values of the forms are uniform

The forms are uniform subject to vanishing on `O`. Both halves of Section 8 rest on this one fact about them.
-/

noncomputable section
namespace OilAndVinegar.Corollary
open Matrix

variable {F : Type} [Field F] {n K a b : ℕ} {type : FormType} {O W : Submodule F (Fin n → F)}

/-- The values of the `K` forms on the pairs `(x, y j)`. -/
def values (M : Fin K → Matrix (Fin n) (Fin n) F) (x : Fin n → F) (y : Fin b → Fin n → F) : Matrix (Fin K) (Fin b) F :=
  of fun u j => x ⬝ᵥ M u *ᵥ y j

variable {x : Fin a → Fin n → F} {y : Fin b → Fin n → F}

/-- A form that vanishes on `W` can take any values on the pairs `(x i, y j)`, if the `x i` are independent modulo `W`
and the `y j` are independent in `W`. -/
theorem exists_form_with_values (outside : IndependentModulo W x) (independent : LinearIndependent F y)
    (inside : ∀ j, y j ∈ W) (c : Fin a → Fin b → F) :
    ∃ M, IsForm type M ∧ VanishesOn M W ∧ ∀ i j, x i ⬝ᵥ M *ᵥ y j = c i j := by
  choose α α_on_W α_on_x using outside.exists_dual
  choose β _ β_on_y using (independentModulo_bot independent).exists_dual
  obtain ⟨L, value⟩ : ∃ L : Matrix (Fin n) (Fin n) F, ∀ v w, v ⬝ᵥ L *ᵥ w = ∑ i, v ⬝ᵥ α i * ∑ j, c i j * w ⬝ᵥ β j := by
    refine ⟨(of α)ᵀ * of c * of β, fun v w => ?_⟩
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← vecMul_transpose (of β)]
    rfl
  refine ⟨bar type.sign L, isForm_bar type L, fun v hv w hw => ?_, fun i j => ?_⟩
  · simp [dotProduct_bar_mulVec, value, α_on_W _ v hv, α_on_W _ w hw]
  · simp [dotProduct_bar_mulVec, value, α_on_W _ _ (inside j), α_on_x, β_on_y]

/-- So the values of random forms on these pairs are independent and uniform. -/
theorem map_values [Fintype F] (le : O ≤ W) (outside : IndependentModulo W x) (independent : LinearIndependent F y)
    (inside : ∀ j, y j ∈ W) :
    ((unifIn (vanishingForms type K O)).map fun M i => values M (x i) y) = unif (Fin a → Matrix (Fin K) (Fin b) F) := by
  refine map_unifIn_eq_unif (fun M M' => ?_) fun c => ?_
  · ext i u j
    simp [values, add_mulVec]
  · choose M form vanishes value using fun u =>
      exists_form_with_values (type := type) outside independent inside fun i j => c i u j
    refine ⟨M, fun u => ⟨form u, fun v hv w hw => vanishes u v (le hv) w (le hw)⟩, ?_⟩
    ext i u j
    exact value u i j

end OilAndVinegar.Corollary
