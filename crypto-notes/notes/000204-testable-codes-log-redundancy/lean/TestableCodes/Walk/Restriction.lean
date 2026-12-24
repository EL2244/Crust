import Shared.Probability.Fourier.Noise
import TestableCodes.Walk.Influences

/-!
# Restricting a function to a cube (Theorem 8.1, Steps 2 and 3, for one hash)

The unions of the buckets of a hash `φ` form a cube inside `V`, with one coordinate for each bucket. We restrict a
function `B` on `V` to a random translate of this cube. A character of `V` restricts to the character of its set of odd
buckets, with a random sign. So the mean, the noise stability and the influences of the restriction can be read off the
Fourier weights of `B`.
-/

noncomputable section

namespace TestableCodes.Walk
open Finset Module

variable {ι Y : Type} [Fintype ι] [Fintype Y] [DecidableEq Y] {V : LinearCode F₂ ι} {d : ℕ} {φ : ι → Y}

/-- The set `φ⁎ w` of the odd buckets of a syndrome. -/
def oddSet (φ : ι → Y) (w : Dual F₂ V) : Finset Y := Cube.ones (push φ (errors w))

/-- The Fourier weight that the hash hides, on the nonzero syndromes that have no odd bucket. -/
def hiddenWeight (φ : ι → Y) (B : V → ℝ) : ℝ := fourierWeight B fun w => w ≠ 0 ∧ oddSet φ w = ∅

variable (hφ : ∀ x : Y → F₂, (fun z => x (φ z)) ∈ V) (B : V → ℝ)

/-- The **restriction** `h (x) = B (f + x ∘ φ)` of `B` to the cube through `f`. -/
def restrict (f : V) (x : Y → F₂) : ℝ := B (f + ⟨_, hφ x⟩)

/-- A random point of a random cube is a uniform point of `V`. -/
theorem ex_ex_restrict : ((unif V).ex fun f => (unif (Y → F₂)).ex (restrict hφ B f)) = (unif V).ex B := by
  have shift (x : Y → F₂) : ((unif V).ex fun f => restrict hφ B f x) = (unif V).ex B :=
    ex_unif_comp (law_add_right _) B
  exact (Law.ex_comm _ _ _).trans (by simp only [shift, Law.ex_const])

theorem restrict_character (w : Dual F₂ V) (f : V) (x : Y → F₂) :
    bitSign (w (f + ⟨_, hφ x⟩)) = bitSign (w f) * Cube.chi (oddSet φ w) x := by
  rw [map_add, bitSign_add, oddSet, ← Cube.bitSign_dotProduct, dotProduct_comm, dotProduct_push,
    ← dotProduct_errors w ⟨_, hφ x⟩]

/-- The coefficient `ĥ (S)` collects the terms of `B` whose set of odd buckets is `S`. -/
theorem coeff_restrict (f : V) (S : Finset Y) : Cube.coeff (restrict hφ B f) S = part B (oddSet φ · = S) f := by
  have series : restrict hφ B f = fun x => ∑ w, coeff B w * bitSign (w f) * Cube.chi (oddSet φ w) x :=
    funext fun x => by simp only [mul_assoc, ← restrict_character hφ, sum_coeff_mul, restrict]
  simp [series, Cube.coeff_sum, Cube.coeff_const_mul, Cube.coeff_chi, part_eq, sum_filter]

/-! ## Step 2: the noise stability and the mean -/

/-- **The noise stability** of the restriction, on average. -/
theorem ex_stability_restrict (ρ : ℝ) :
    ((unif V).ex fun f => ∑ S : Finset Y, ρ ^ #S * Cube.coeff (restrict hφ B f) S ^ 2) =
      ∑ w, coeff B w ^ 2 * ρ ^ #(oddSet φ w) := by
  simp only [coeff_restrict, Law.ex_sum, Law.ex_const_mul, ex_part_sq, fourierWeight_eq, sum_filter, mul_sum]
  rw [sum_comm]
  simp [mul_comm]

/-- **The mean** of the restriction varies only through the syndromes that have no odd bucket. -/
theorem ex_mean_restrict :
    ((unif V).ex fun f => ((unif (Y → F₂)).ex (restrict hφ B f) - (unif V).ex B) ^ 2) = hiddenWeight φ B := by
  classical
  have zero : (0 : Dual F₂ V) ∈ ({w | oddSet φ w = ∅} : Finset _) :=
    mem_filter.2 ⟨mem_univ _, Cube.ones_eq_empty.2 (funext fun y => by simp [push_apply])⟩
  have deviation (f : V) :
      (unif (Y → F₂)).ex (restrict hφ B f) - (unif V).ex B = part B (fun w => w ≠ 0 ∧ oddSet φ w = ∅) f := by
    rw [← Cube.coeff_empty, coeff_restrict, part_eq, part_eq, ← sum_erase_add _ _ zero]
    simp only [coeff_zero, LinearMap.zero_apply, bitSign_zero, mul_one, add_sub_cancel_right]
    exact sum_congr (by ext w; simp) fun _ _ => rfl
  simp only [deviation, ex_part_sq, hiddenWeight]

/-! ## Step 3: the influences -/

/-- The influence of the bucket `y` comes from `B_y`, the sum of the terms for which that bucket is odd. -/
theorem influence_restrict (f : V) (y : Y) : Cube.influence (restrict hφ B f) y =
    (unif (Y → F₂)).ex fun x => restrict hφ (part B (y ∈ oddSet φ ·)) f x ^ 2 := by
  refine Law.ex_congr _ fun x => congrArg (· ^ 2) ?_
  -- Flipping that bucket negates these terms and keeps the others.
  rw [restrict, restrict, restrict, part_eq, ← sum_coeff_mul B, ← sum_coeff_mul B, ← sum_sub_distrib, sum_div,
    sum_filter]
  refine sum_congr rfl fun w _ => ?_
  rw [restrict_character hφ, restrict_character hφ, Cube.chi_flipAt]
  split_ifs <;> ring

/-- **The influences** on the restriction of `B^{≤d}` are bounded by hypercontractivity. -/
theorem ex_influence_restrict_sq_le (distance : (4 * d : ℕ) < V.dual.minDist) (y : Y) :
    ((unif V).ex fun f => Cube.influence (restrict hφ (lowPart d B) f) y ^ 2) ≤
      9 ^ d * influence (oddSet φ) d B y ^ 2 :=
  let B_y := part B fun w => degree w ≤ d ∧ y ∈ oddSet φ w
  calc _ = (unif V).ex fun f => ((unif (Y → F₂)).ex fun x => restrict hφ B_y f x ^ 2) ^ 2 := by
        simp only [influence_restrict, lowPart, part_part, B_y]
    _ ≤ (unif V).ex fun f => (unif (Y → F₂)).ex fun x => restrict hφ B_y f x ^ 4 :=
      Law.ex_mono _ fun f => (Law.ex_sq_le _ _).trans_eq (Law.ex_congr _ fun x => by ring)
    _ = (unif V).ex fun f => B_y f ^ 4 := ex_ex_restrict hφ fun f => B_y f ^ 4
    _ ≤ 9 ^ d * influence (oddSet φ) d B y ^ 2 := bonami distance B fun _ => And.left

/-- The restrictions of `B` and of `B^{≤d}` are as close on average as the functions themselves. -/
theorem ex_restrict_sub_sq :
    ((unif V).ex fun f => (unif (Y → F₂)).ex fun x => (restrict hφ B f x - restrict hφ (lowPart d B) f x) ^ 2) =
      highWeight d B :=
  (ex_ex_restrict hφ fun f => (B f - lowPart d B f) ^ 2).trans <| by
    simp only [lowPart, sub_part, ex_part_sq, not_le, highWeight]

end TestableCodes.Walk
