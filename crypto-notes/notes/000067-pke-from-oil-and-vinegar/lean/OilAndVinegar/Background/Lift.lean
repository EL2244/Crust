import OilAndVinegar.Background.Uniform

/-! # Lifting: drawing a uniform preimage under an additive map -/

noncomputable section
namespace OilAndVinegar

variable {A B : Type} [AddCommGroup A] [AddCommGroup B] {φ : A → B} {back : B → A}

/-- The lift of `y` over `φ`, where `back` finds some preimage. For uniform coins `r` it is a uniform preimage of
`y`. -/
def lift (φ : A → B) (back : B → A) (y : B) (r : A) : A := r + back (y - φ r)

theorem apply_lift (add : ∀ x x', φ (x + x') = φ x + φ x') {y : B} {r : A} (preimage : φ (back (y - φ r)) = y - φ r) :
    φ (lift φ back y r) = y := by
  rw [lift, add, preimage, add_sub_cancel]

/-- The lift of a uniform point is uniform. -/
theorem ex_lift [Finite A] [Finite B] (ψ : A → ℝ) :
    ((unif B).ex fun y => (unif A).ex fun r => ψ (lift φ back y r)) = (unif A).ex ψ := calc
  _ = (unif A).ex fun r => (unif B).ex fun y => ψ (r + back y) := by
    rw [Law.ex_comm]
    refine Law.ex_congr _ fun r => ?_
    simpa only [lift, sub_eq_add_neg] using ex_unif_add (-φ r) fun y => ψ (r + back y)
  _ = _ := by
    rw [Law.ex_comm]
    simp only [ex_unif_add, Law.ex_const]

end OilAndVinegar
