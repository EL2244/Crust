import OrDegree.Definitions
import Shared.Probability.Basic
import Shared.Algebra.MvPolynomial.Cube

/-! # Everyday rules for cylinders, the uniform measure and random subsets -/

noncomputable section

namespace OrDegree

open Finset

variable {ι : Type} {B B' : Set (ι → Bool)} {R R' : Finset ι}

/-- The all-zero input. -/
def origin : ι → Bool := fun _ => false

@[simp] theorem cubePoint_origin {F : Type*} [CommRing F] : (cubePoint origin : ι → F) = 0 := rfl

theorem eq_origin_iff {x : ι → Bool} : x = origin ↔ ∀ i, x i = false := funext_iff

/-- The point `x` with the coordinates in `S` flipped. -/
def flipOn [DecidableEq ι] (x : ι → Bool) (S : Finset ι) : ι → Bool := fun i => xor (x i) (i ∈ S)

@[simp] theorem flipOn_empty [DecidableEq ι] (x : ι → Bool) : flipOn x ∅ = x := by
  ext
  simp [flipOn]

/-- A point that agrees with `x` outside `R` is reached by flipping some of `R`. -/
theorem exists_flipOn_eq [DecidableEq ι] {x y : ι → Bool} (agree : ∀ i ∉ R, y i = x i) : ∃ S ⊆ R, flipOn x S = y := by
  refine ⟨{i ∈ R | y i ≠ x i}, filter_subset _ _, funext fun i => ?_⟩
  by_cases hi : i ∈ R
  · cases hx : x i <;> simp [flipOn, hi, hx]
  · simp [flipOn, hi, agree i hi]

theorem subset_cylinder (B : Set (ι → Bool)) (R : Finset ι) : B ⊆ cylinder B R :=
  fun x hx => ⟨x, hx, fun _ _ => rfl⟩

theorem cylinder_mono (hB : B ⊆ B') (hR : R ⊆ R') : cylinder B R ⊆ cylinder B' R' :=
  fun _ ⟨y, hy, agree⟩ => ⟨y, hB hy, fun i hi => agree i fun h => hi (hR h)⟩

@[simp] theorem cylinder_empty (B : Set (ι → Bool)) : cylinder B ∅ = B := by
  refine Set.Subset.antisymm (fun x ⟨y, hy, agree⟩ => ?_) (subset_cylinder B ∅)
  rwa [← funext fun i => agree i (notMem_empty i)]

variable [Fintype ι]

@[simp] theorem OR_eq_true {x : ι → Bool} : OR ι x = true ↔ ∃ i, x i = true := by simp [OR]

theorem OR_eq_false {x : ι → Bool} : OR ι x = false ↔ x = origin := by simp [OR, eq_origin_iff]

@[simp] theorem OR_origin : OR ι origin = false := OR_eq_false.2 rfl

theorem μ_nonneg (B : Set (ι → Bool)) : 0 ≤ μ B := Law.pr_nonneg _ _

theorem μ_le_one (B : Set (ι → Bool)) : μ B ≤ 1 := Law.pr_le_one _ _

theorem μ_pos (h : B.Nonempty) : 0 < μ B := pr_unif_pos h

theorem μ_mono (h : B ⊆ B') : μ B ≤ μ B' := Law.pr_mono _ h

theorem μ_diff (h : B ⊆ B') : μ (B' \ B) = μ B' - μ B := by
  have split := (unif (ι → Bool)).pr_and_add_pr_and_not (· ∈ B') (· ∈ B)
  rw [Law.pr_congr _ fun x => and_iff_right_of_imp (@h x)] at split
  exact eq_sub_of_add_eq' split

variable [DecidableEq ι]

/-- A sparse random set meets a fixed set in few elements. -/
theorem ex_pow_card_inter_le {p : ι → ℝ} {η c : ℝ} (hη : η ≤ 1) (hp : ∀ i, p i ∈ Set.Icc 0 η) (hc : 1 ≤ c)
    (S : Finset ι) : ((independentSubset p).ex fun R => c ^ #(S ∩ R)) ≤ (1 + η * (c - 1)) ^ #S := by
  simp only [← prod_const, ← prod_ite_mem, independentSubset, Law.ex_map, mem_filter, mem_univ, true_and]
  rw [Law.ex_pi_prod_finset _ S fun _ b => if b = true then c else 1]
  refine prod_le_prod₀ (fun i _ => Law.ex_nonneg _ _ fun b => by split_ifs <;> linarith) fun i _ => ?_
  simp only [ex_coin (hp i).1 ((hp i).2.trans hη), ite_true, Bool.false_eq_true, ite_false]
  linarith [mul_le_mul_of_nonneg_right (hp i).2 (sub_nonneg.2 hc)]

end OrDegree
