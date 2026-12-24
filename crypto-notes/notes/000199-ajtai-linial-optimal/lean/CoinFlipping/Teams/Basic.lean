import CoinFlipping.Fibers
import Shared.Probability.Fourier.Noise

/-!
# The spectral sample, and predictable maps
-/

noncomputable section

namespace CoinFlipping

open Finset

variable {n : ℕ}

/-- The spectral sample of a Boolean function: the set `S` has probability `f̂(S)²`. -/
def spectralSample (f : (Fin n → Bool) → Bool) : Law (Finset (Fin n)) :=
  Law.ofMass (fun S => Cube.coeff (fun x => bitSign (f x)) S ^ 2) (fun _ => sq_nonneg _) (by
    rw [Cube.parseval]; simp [sq, bitSign_mul_self])

theorem ex_spectralSample (f : (Fin n → Bool) → Bool) (φ : Finset (Fin n) → ℝ) :
    (spectralSample f).ex φ = ∑ S, Cube.coeff (fun x => bitSign (f x)) S ^ 2 * φ S := rfl

/-- On the cube, the influence of a player is the probability that flipping its bit changes the value. -/
theorem influence_singleton {ι V : Type} [Finite ι] [DecidableEq ι] (f : (ι → Bool) → V) (i : ι) :
    influence (unif _) f {i} = (unif (ι → Bool)).pr fun x => f (Cube.flipAt i x) ≠ f x := by
  refine Law.pr_congr _ fun x => ⟨?_, fun h => ⟨_, mem_fiber_singleton.2 ⟨_, rfl⟩, h⟩⟩
  rintro ⟨y, hy, h⟩
  obtain ⟨a, rfl⟩ := mem_fiber_singleton.1 hy
  obtain rfl | rfl : a = x i ∨ a = !x i := by cases a <;> cases x i <;> simp
  · simp at h
  · exact h

/-- A player belongs to the spectral sample with probability equal to its influence. -/
theorem pr_mem_spectralSample (f : (Fin n → Bool) → Bool) (i : Fin n) :
    (spectralSample f).pr (i ∈ ·) = influence (unif _) f {i} := by
  rw [influence_singleton, ← Cube.influence_bitSign, Cube.influence_eq_sum, Law.pr_eq_sum]
  simp only [spectralSample, Law.mass_ofMass]

/-- The expected size of the spectral sample is the total influence. -/
theorem ex_card_spectralSample (f : (Fin n → Bool) → Bool) :
    ((spectralSample f).ex fun S => S.card) = totalInfluence (unif _) f := by
  simpa [pr_mem_spectralSample, totalInfluence] using (spectralSample f).ex_card_filter univ fun i S => i ∈ S

/-- **Definition 8.2.** A map on sets of players is predictable if whether `i ∈ C S` depends only on the elements of
`S` before `i`. We call `C S` the list, and the elements of `S \ C S` the surprises. -/
def Predictable (C : Finset (Fin n) → Finset (Fin n)) : Prop :=
  ∀ i S T, (∀ j < i, (j ∈ S ↔ j ∈ T)) → (i ∈ C S ↔ i ∈ C T)

end CoinFlipping
