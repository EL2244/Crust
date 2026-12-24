import Toolkit.Background.Probability.Expectation
/-! The one-time pad, which most of the reductions rest on, in the form of rules for expectations. -/
namespace Toolkit
open Law
variable {G H K : Type} [Finite G] [Finite H]

section
variable [AddGroup G] [AddGroup H]

theorem ex_unif_add_left (a : G) (f : G → ℝ) : ((unif G).ex fun x => f (a + x)) = (unif G).ex f :=
  ex_unif_comp (law_add_left a) f

theorem ex_unif_add_right (a : G) (f : G → ℝ) : ((unif G).ex fun x => f (x + a)) = (unif G).ex f :=
  ex_unif_comp (law_add_right a) f

/-- A uniform right side is a right side with uniform noise. -/
theorem ex_unif_noise (σ : Law K) (M : K → G) (F : G → ℝ) :
    (σ.ex fun s => (unif G).ex fun e => F (M s + e)) = (unif G).ex F := by
  simp only [ex_unif_add_left, ex_const]

/-- An additive map onto a finite group keeps the uniform distribution. -/
theorem ex_unif_onto (π : G → H) (hadd : ∀ x y, π (x + y) = π x + π y) (hs : Function.Surjective π) (F : H → ℝ) :
    ((unif G).ex fun x => F (π x)) = (unif H).ex F :=
  ex_unif_comp (law_of_surjective (.mk' π hadd) hs) F

end

/-- Uniform lifting along an additive map `π` with any section `r`: if `y` and `x` are uniform then
`r (y - π x) + x` is uniform (and its image is `y`). -/
theorem ex_unif_lift [AddCommGroup G] [AddCommGroup H] (π : G → H) (r : H → G) (F : G → ℝ) :
    ((unif H).ex fun y => (unif G).ex fun x => F (r (y - π x) + x)) = (unif G).ex F := by
  rw [ex_comm]
  have shift (x) : ((unif H).ex fun y => F (r (y - π x) + x)) = (unif H).ex fun y => F (r y + x) := by
    rw [← ex_unif_add_right (π x) fun y => F (r (y - π x) + x)]; simp only [add_sub_cancel_right]
  simp only [shift]
  rw [ex_comm]
  exact ex_unif_noise _ r F

end Toolkit
