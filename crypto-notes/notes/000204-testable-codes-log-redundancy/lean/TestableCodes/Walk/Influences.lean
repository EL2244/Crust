import TestableCodes.Walk.Degree

/-!
# Influences of low degree

Attach a set `S w` of points to each syndrome. The influence of a point is the Fourier weight of the syndromes of low
degree whose set contains it. With the sets of errors, these are the influences of the positions in Theorem 8.1. Its
proof compares them with the influences of the buckets, for which the sets are those of the odd buckets.
-/

noncomputable section

namespace TestableCodes.Walk
open Finset Module

variable {ι Y : Type} [Fintype ι] {V : LinearCode F₂ ι} {d : ℕ}

/-- The **influence** of `y` on `A`, through the syndromes `w` of degree at most `d` with `y ∈ S w`. -/
def influence (S : Dual F₂ V → Finset Y) (d : ℕ) (A : V → ℝ) (y : Y) : ℝ :=
  fourierWeight A fun w => degree w ≤ d ∧ y ∈ S w

section
variable [Fintype Y] [DecidableEq Y] (S : Dual F₂ V → Finset Y) (A : V → ℝ)

theorem influence_eq (y : Y) : influence S d A y = ∑ w with degree w ≤ d, if y ∈ S w then coeff A w ^ 2 else 0 := by
  rw [influence, fourierWeight_eq, ← filter_filter, sum_filter]

theorem sum_influence : ∑ y, influence S d A y = ∑ w with degree w ≤ d, coeff A w ^ 2 * #(S w) := by
  simp only [influence_eq]
  refine sum_comm.trans (sum_congr rfl fun w _ => ?_)
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_comm]

/-- The sum of the squares of the influences measures how much the sets of two syndromes overlap. -/
theorem sum_influence_sq : ∑ y, influence S d A y ^ 2 =
    ∑ w with degree w ≤ d, ∑ w' with degree w' ≤ d, coeff A w ^ 2 * coeff A w' ^ 2 * #(S w ∩ S w') := by
  have square (y : Y) : influence S d A y ^ 2 = ∑ w with degree w ≤ d, ∑ w' with degree w' ≤ d,
      if y ∈ S w ∩ S w' then coeff A w ^ 2 * coeff A w' ^ 2 else 0 := by
    rw [sq, influence_eq, sum_mul_sum]
    simp only [ite_zero_mul_ite_zero, mem_inter]
  simp only [square]
  refine sum_comm.trans (sum_congr rfl fun w _ => sum_comm.trans (sum_congr rfl fun w' _ => ?_))
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_comm]

end

variable [DecidableEq ι] (distance : (2 * d : ℕ) < V.dual.minDist)
include distance

/-- The degree-`d` influence of `Definitions.lean`, a sum over sets of positions, equals the paper's, a sum over
syndromes. Each small set is the set of errors of exactly one syndrome. -/
theorem lowInfluence_eq (A : V → ℝ) (z : ι) : lowInfluence d A z = influence errorSet d A z := by
  rw [influence, fourierWeight_eq, lowInfluence, eq_comm]
  refine sum_bij (fun w _ => errorSet w) (fun w hw => ?_) (fun _ _ _ _ same => errorSet_injective same)
    (fun S hS => ?_) fun w _ => by simp only [chi_errorSet, coeff]
  · simpa [card_errorSet, and_comm] using hw
  · obtain ⟨mem, few⟩ := (mem_filter.1 hS).2
    obtain ⟨x, rfl⟩ := Cube.ones_bijective.2 S
    have same : errorSet (syndrome V x) = Cube.ones x :=
      congrArg _ (errors_syndrome distance (Cube.card_ones x ▸ few))
    exact ⟨syndrome V x, mem_filter.2 ⟨mem_univ _, by rwa [← card_errorSet, same], by rwa [same]⟩, same⟩

/-- The degree-`d` influences of a bounded function add up to at most `d`. -/
theorem sum_lowInfluence_le {A : V → ℝ} (bounded : ∀ f, A f ∈ Set.Icc 0 1) : ∑ z, lowInfluence d A z ≤ d :=
  calc ∑ z, lowInfluence d A z
    _ = ∑ w with degree w ≤ d, coeff A w ^ 2 * degree w := by
      simp only [lowInfluence_eq distance, sum_influence, card_errorSet]
    _ ≤ lowWeight d A * d := by
      rw [lowWeight, fourierWeight_eq, sum_mul]
      gcongr with w hw
      exact (mem_filter.1 hw).2
    _ ≤ d := mul_le_of_le_one_left d.cast_nonneg (lowWeight_le_one bounded)

end TestableCodes.Walk
