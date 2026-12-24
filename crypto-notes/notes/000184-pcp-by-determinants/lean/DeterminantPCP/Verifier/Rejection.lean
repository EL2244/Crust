import DeterminantPCP.Definitions
import Shared.Probability.Basic
import Shared.Probability.RandomLinear

/-!
# Testing the degree of a function through its encoding

The verifier tests the degree of the proof `f`, while the analysis needs that of the functions `A` and `G` that `f` roughly
encodes. The three lemmas here carry the probability of rejection across.
-/

noncomputable section

namespace DeterminantPCP

variable {F X X' Y : Type} [Field F] [Fintype F] [AddCommGroup X] [Module F X] [Finite X]
  [AddCommGroup X'] [Module F X'] [Finite X'] [AddCommGroup Y] [Module F Y] (H : Law X) (d : ℕ)

theorem rejection_eq (f : X → Y) :
    rejection F H d f = (H.prod (offsets F d)).ex fun π => (unif X).pr fun x => f x ≠ predict π.1 π.2 f x :=
  Law.pr_prod _ _ _

/-- The test makes `d + 2` uniform queries, so it can hardly tell close functions apart. -/
theorem rejection_le_of_close (f g : X → Y) :
    rejection F H d g ≤ rejection F H d f + (d + 2) * (unif X).pr fun x => f x ≠ g x := by
  rw [rejection_eq, rejection_eq, ← (H.prod (offsets F d)).ex_const (_ * _), ← Law.ex_add]
  refine Law.ex_mono _ fun (h, t) => ?_
  have neighbors := (unif X).pr_exists_le_card_mul_const fun i =>
    (pr_unif_comp (law_add_right (t i • h)) fun x => f x ≠ g x).le
  have queries := (unif X).pr_or_le (fun x => f x ≠ g x) fun x => ∃ i, f (x + t i • h) ≠ g (x + t i • h)
  have cases := (unif X).pr_le_add (E := fun x => g x ≠ predict h t g x) (F := fun x => f x ≠ predict h t f x)
    (G := fun x => f x ≠ g x ∨ ∃ i, f (x + t i • h) ≠ g (x + t i • h)) fun x rejected => by
      by_contra! same
      exact rejected (by simpa only [predict, same.2.1, same.2.2] using same.1)
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at neighbors
  linarith

/-- Testing a function of some of the coordinates is testing it on those coordinates. -/
theorem rejection_comp (L : X →ₗ[F] X') (onto : law L = unif X') (f : X' → Y) :
    rejection F H d (fun x => f (L x)) = rejection F (H.map L) d f := by
  simp only [rejection_eq, Law.ex_prod, Law.ex_map, ← pr_unif_comp onto, predict, map_add, map_smul]

/-- A wrong prediction for a vector is still wrong after the inner product with all but a fraction `1 / q` of the vectors.
So the degree of `G` can be tested on its Hadamard encoding. -/
theorem rejection_dotProduct {ρ : Type} [Fintype ρ] (G : X → ρ → F) :
    rejection F (H.map fun h => (h, (0 : ρ → F))) d (fun x => x.2 ⬝ᵥ G x.1) =
      (1 - 1 / Fintype.card F) * rejection F H d G := by
  classical
  have differ (u w : ρ → F) :
      (unif (ρ → F)).pr (fun v => v ⬝ᵥ u ≠ v ⬝ᵥ w) = (1 - 1 / Fintype.card F) * if u ≠ w then 1 else 0 := by
    by_cases same : u = w
    · simp [same]
    · have := pr_eq_of_unif (law_dotProduct_left (sub_ne_zero.2 same)) 0
      simp only [dotProduct_sub, sub_eq_zero] at this
      rw [ite_eq_left same, mul_one, Law.pr_not, this]
  simp only [rejection_eq, Law.ex_prod, Law.ex_map, ← Law.ex_const_mul]
  refine Law.ex_congr _ fun h => Law.ex_congr _ fun t => ?_
  rw [pr_unif_prod, Law.pr_eq, ← Law.ex_const_mul]
  refine Law.ex_congr _ fun x => ?_
  rw [← differ]
  simp [predict, dotProduct_sum]

end DeterminantPCP
