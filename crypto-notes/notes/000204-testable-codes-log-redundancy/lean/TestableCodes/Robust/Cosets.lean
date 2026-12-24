import Shared.Probability.Basic

/-!
# Densities, one coset at a time

Appendix A cuts `G` into left cosets, right cosets and double cosets. This file has what the three partitions share: a
density in the whole set is the average of the densities in the parts.
-/

noncomputable section

namespace TestableCodes.Robust
open Function

variable {H Ω A : Type} [Finite Ω] [Nonempty Ω] {S X X' Y : Set Ω} {g : Ω}

/-! ## Density -/

/-- The **density** `μ (X)` of a set. -/
def density (X : Set Ω) : ℝ := (unif Ω).pr (· ∈ X)

theorem density_nonneg (X : Set Ω) : 0 ≤ density X := Law.pr_nonneg _ _

theorem density_le_add (cover : Y ⊆ X ∪ X') : density Y ≤ density X + density X' := Law.pr_le_add _ cover

theorem density_le_add_three {X'' : Set Ω} (cover : Y ⊆ X ∪ X' ∪ X'') :
    density Y ≤ density X + density X' + density X'' :=
  (density_le_add cover).trans (add_le_add (density_le_add subset_rfl) le_rfl)

theorem notMem_of_density_nonpos (null : density X ≤ 0) (g : Ω) : g ∉ X := fun hg => null.not_gt (pr_unif_pos ⟨g, hg⟩)

/-! ## Partitions into cosets -/

/-- A partition of `Ω` into **cosets**, each of which is listed evenly by `H`. -/
structure Cosets (H Ω : Type) [Zero H] where
  /-- As `x` runs through `H`, `point g x` runs through the coset of `g`. -/
  point : Ω → H → Ω
  point_zero : ∀ g, point g 0 = g
  /-- Starting from another point of the coset lists it in another order. -/
  reorder : ∀ x, ∃ π : H → H, Bijective π ∧ ∀ g y, point (point g x) y = point g (π y)
  /-- For a fixed `x` and a uniform `g`, the point is uniform. -/
  bijective : ∀ x, Bijective (point · x)

namespace Cosets
variable [Zero H] [Finite H] [Zero A] (P : Cosets H Ω)

/-- `S` is a union of cosets. -/
def IsUnion (S : Set Ω) : Prop := ∀ g x, P.point g x ∈ S ↔ g ∈ S

/-- The union of the cosets on which `f` is not identically zero. -/
protected def support (f : Ω → A) : Set Ω := {g | ∃ x, f (P.point g x) ≠ 0}

/-- The density of `X` in the coset of `g`. -/
def densityAt (X : Set Ω) (g : Ω) : ℝ := (unif H).pr fun x => P.point g x ∈ X

theorem isUnion_support (f : Ω → A) : P.IsUnion (P.support f) := fun g x => by
  obtain ⟨π, bijective, reorder⟩ := P.reorder x
  simp only [Cosets.support, Set.mem_ofPred_eq, reorder]
  exact (bijective.surjective.exists (p := fun x => f (P.point g x) ≠ 0)).symm

theorem eq_zero_of_notMem_support {f : Ω → A} (outside : g ∉ P.support f) : f g = 0 :=
  not_not.1 fun ne => outside ⟨0, by rwa [P.point_zero]⟩

theorem densityAt_nonneg (X : Set Ω) (g : Ω) : 0 ≤ P.densityAt X g := Law.pr_nonneg _ _

theorem densityAt_le_one (X : Set Ω) (g : Ω) : P.densityAt X g ≤ 1 := Law.pr_le_one _ _

@[simp] theorem densityAt_point (x : H) : P.densityAt X (P.point g x) = P.densityAt X g := by
  obtain ⟨π, bijective, reorder⟩ := P.reorder x
  simp only [densityAt, reorder]
  exact pr_unif_comp (law_bijective bijective) fun y => P.point g y ∈ X

/-- The density of a set is the average of its densities in the cosets. -/
theorem ex_densityAt (X : Set Ω) : (unif Ω).ex (P.densityAt X) = density X := by
  have uniform (x : H) : ((unif Ω).pr fun g => P.point g x ∈ X) = density X :=
    pr_unif_comp (law_bijective (P.bijective x)) (· ∈ X)
  exact (Law.ex_comm ..).trans ((Law.ex_congr _ uniform).trans (Law.ex_const ..))

variable {P} in
/-- A set that has density at least `c` in every coset of `S` has density at least `c` in `S`. -/
theorem IsUnion.mul_density_le (hS : P.IsUnion S) {c : ℝ} (dense : ∀ g ∈ S, c ≤ P.densityAt X g) :
    c * density S ≤ density (S ∩ X) := by
  classical
  rw [← P.ex_densityAt (S ∩ X), density, Law.pr_eq, ← Law.ex_const_mul]
  refine Law.ex_mono _ fun g => ?_
  split_ifs with hg
  · exact (mul_one c).trans_le ((dense g hg).trans (Law.pr_mono _ fun x hx => ⟨(hS g x).2 hg, hx⟩))
  · exact (mul_zero c).trans_le (P.densityAt_nonneg _ g)

end Cosets

/-! ## Mixing -/

/-- The error in Corollary 3.5 (b), for the smallest alphabet. -/
scoped notation "σ" => (1 / 2 ^ 21 : ℝ)

variable [Zero H] {P P' : Cosets H Ω} {m : ℝ}

/-- Two partitions **mix** if unions of their cosets are nearly independent, as in Corollary 3.5 (b). -/
def Mix (P P' : Cosets H Ω) : Prop := ∀ X X', P.IsUnion X → P'.IsUnion X' →
  density (X ∩ X') ≤ density X * density X' + σ * √(density X * density X')

theorem Mix.overlap_le (mix : Mix P P') (hX : P.IsUnion X) (hX' : P'.IsUnion X') (le : density X' ≤ m) :
    density (X ∩ X') ≤ density X * density X' + σ * √(density X * m) := by
  have := density_nonneg X
  exact (mix X X' hX hX').trans (by gcongr)

/-- Two small unions hardly overlap. -/
theorem Mix.small_overlap (mix : Mix P P') (hX : P.IsUnion X) (hX' : P'.IsUnion X') (le : density X ≤ m)
    (le' : density X' ≤ m) : density (X ∩ X') ≤ (m + σ) * m := by
  have nonneg := (density_nonneg X).trans le
  have := density_nonneg X'
  calc density (X ∩ X') ≤ density X * density X' + σ * √(density X * density X') := mix X X' hX hX'
    _ ≤ m * m + σ * √(m * m) := by gcongr
    _ = (m + σ) * m := by rw [Real.sqrt_mul_self nonneg, add_mul]

end TestableCodes.Robust
