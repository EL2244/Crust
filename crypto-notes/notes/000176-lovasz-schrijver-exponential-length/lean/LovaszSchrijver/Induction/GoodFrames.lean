import LovaszSchrijver.Induction.TestFunctions
import LovaszSchrijver.Induction.Squares
import LovaszSchrijver.Induction.LocallyTrue
import LovaszSchrijver.Safe.FakeAverage

/-!
# A good frame and a generic selector give good columns (Sections 6.2 and 6.3)

The fake average of a function of the column is taken in two steps. We average it over the decoys in each cell, under the
weight `π`, and then apply the fake average on the cube of cells.

It is enough that almost all column cells are good, and then the test functions are so few that the dimension count can
cover all of them.
-/

noncomputable section

namespace LSLowerBound
open Finset

variable {V X Y ι : Type} [Fintype X] {violates : V → X → Y → Prop} {Γ : Sequence violates} {D k : ℕ} {N δ : ℝ}

/-- The paper's `⟨f⟩`: the mean of `f π` on each cell. -/
def cellAverage (cell : (ι → Bool) → Law Y) (π f : Y → ℝ) : (ι → Bool) → ℝ := fun σ => (cell σ).ex fun y => f y * π y

/-- The map from `f` to `⟨g f⟩`. -/
def cellAverageOn (cell : (ι → Bool) → Law Y) (π g : Y → ℝ) : (Y → ℝ) →ₗ[ℝ] (ι → Bool) → ℝ where
  toFun f := cellAverage cell π (g * f)
  map_add' f f' := funext fun σ => (Law.ex_congr _ fun y => by simp only [Pi.mul_apply, Pi.add_apply]; ring).trans
    (Law.ex_add ..)
  map_smul' c f := funext fun σ => (Law.ex_congr _ fun y => by simp; ring).trans (Law.ex_const_mul ..)

/-- The cells `σ` in `good` are almost all the cells, and they treat the prepared functions as expected. -/
structure GoodFrame [Fintype ι] (R : Preparation Γ) (π : Y → ℝ) (k : ℕ) (N δ : ℝ) (cell : (ι → Bool) → Law Y)
    (good : Set (ι → Bool)) : Prop where
  rare : (unif (ι → Bool)).pr (· ∉ good) ≤ 1 / N ^ 4 / 2
  /-- Some column survives all the nodes. -/
  start : ∀ σ ∈ good, ∃ y ∈ (cell σ).support, y ∈ R.S Γ.length
  /-- Below each surviving column there is a region that has positive weight in its cell. -/
  thresholds : ∀ σ ∈ good, ∀ i < Γ.length, ∀ y ∈ (cell σ).support, y ∈ R.S (i + 1) →
    ∃ t ∈ R.Θ, t ≤ (Γ.node i).b y ∧ 0 < cellAverage cell π (R.region i t 0) σ
  /-- A slice between consecutive quantiles has a small share of each basic function. -/
  slices : ∀ σ ∈ good, ∀ φ ∈ R.basic, ∀ ψ ∈ Γ.data, ∀ lo hi, (∀ q ∈ R.Q, q ≤ lo ∨ hi ≤ q) →
    ((cell σ).ex fun y => if lo < ψ y ∧ ψ y < hi then φ y * π y else 0) ≤ δ ^ 2 / 16 * cellAverage cell π φ σ
  /-- The test functions average to conical juntas, up to a relative error. -/
  juntas : ∀ f ∈ R.tests, NearJunta k (1 / N ^ 4) good (cellAverage cell π f)

variable {E K : Type} [Fintype E] [DecidableEq E] [Fintype K] {P : PseudoDensity E D N} {κ : E → K}
variable {R : Preparation Γ} {π : Y → ℝ} {cell : (E × K → Bool) → Law Y} {good : Set (E × K → Bool)}
variable {H : Finset ((E × K → Bool) → ℝ)} {Λ : (E → Bool) → ((E × K → Bool) → ℝ) →ₗ[ℝ] ℝ}
variable (frame : GoodFrame R π k N δ cell good) (π0 : ∀ y, 0 ≤ π y) (fake : IsFakeAverage P κ k δ good H Λ)
  (covered : ∀ f ∈ R.functions, cellAverage cell π f ∈ H)
include frame π0 fake covered

open scoped Classical

/-- A basic function times a square has a nonnegative fake average, wherever the center of the square lies. -/
theorem GoodFrame.square_nonneg (s : E → Bool) {φ ψ : Y → ℝ} {ξ : ℝ} (hφ : φ ∈ R.basic) (hψ : ψ ∈ Γ.data)
    (hξ : ξ ∈ Γ.centers) : 0 ≤ Λ s (cellAverageOn cell π φ fun y => (ψ y - ξ) ^ 2) := by
  obtain ⟨lo, hlo, hi, hhi, lt, gap, α, α0, α1, rfl⟩ := exists_consecutive (R.surrounds ξ hξ).1 (R.surrounds ξ hξ).2
  let part (c q q' : ℝ) : Y → ℝ := fun y => max (c * ((ψ y - q) * (ψ y - q'))) 0
  have test (c) {q q'} (hc : c = 1 ∨ c = -1) (hq : q ∈ R.Q) (hq' : q' ∈ R.Q) : φ * part c q q' ∈ R.tests :=
    mem_union_right _ (mul_mem_mul hφ (mem_image₂.2 ⟨(c, ψ), by simp [hc, hψ], (q, q'), by simp [hq, hq'], rfl⟩))
  have mem {f} (hf : f ∈ R.tests) := covered f (mem_union_left _ hf)
  have square (q y) : part 1 q q y = (ψ y - q) ^ 2 := by simp [part, ← sq, sq_nonneg]
  have expand : (fun y => (ψ y - (α * lo + (1 - α) * hi)) ^ 2) = α ^ 2 • part 1 lo lo + (1 - α) ^ 2 • part 1 hi hi +
      (2 * α * (1 - α)) • (part 1 lo hi - part (-1) lo hi) := funext fun y => by
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, square]
    simp only [part, one_mul, neg_one_mul, max_zero_sub_max_neg_zero_eq_self]
    ring
  have positive : 0 ≤ Λ s (cellAverageOn cell π φ (part 1 lo hi)) :=
    fake.nonneg s _ (mem (test 1 (.inl rfl) hlo hhi)) (frame.juntas _ (test 1 (.inl rfl) hlo hhi))
  have negative : 2 * α * (1 - α) * Λ s (cellAverageOn cell π φ (part (-1) lo hi)) ≤
      α ^ 2 * Λ s (cellAverageOn cell π φ (part 1 lo lo)) + (1 - α) ^ 2 * Λ s (cellAverageOn cell π φ (part 1 hi hi)) := by
    refine fake.cauchy s _ (mem (test (-1) (.inr rfl) hlo hhi)) _ (mem (test 1 (.inl rfl) hlo hlo)) _
      (mem (test 1 (.inl rfl) hhi hhi)) (frame.juntas _ (test 1 (.inl rfl) hlo hlo))
      (frame.juntas _ (test 1 (.inl rfl) hhi hhi)) (fun σ hσ => ?_) α (1 - α) α0 (sub_nonneg.2 α1)
    have := negative_part_sq_le (cell σ) (fun y => mul_nonneg (Preparation.basic_nonneg φ hφ y) (π0 y)) (by positivity) lt
      (frame.slices σ hσ φ hφ ψ hψ lo hi gap)
    simp only [cellAverage, Pi.mul_apply, square, mul_right_comm (φ _) _ (π _)]
    simp only [part, neg_one_mul]
    linarith
  simp only [expand, map_add, map_sub, map_smul, smul_eq_mul]
  linarith [mul_nonneg (mul_nonneg α0 (sub_nonneg.2 α1)) positive]

/-- **The columns of the submatrix** are the surviving columns of the good cells. -/
theorem GoodFrame.goodColumns (large : 1 ≤ N) :
    Nonempty (GoodColumns Γ P k fun τ => {y | ∃ σ, (fun e => σ (e, κ e)) = τ ∧ y ∈ (cell σ).support}) := by
  have mem {f} (hf : f ∈ R.tests) := covered f (mem_union_left _ hf)
  refine ⟨{
    cols := fun i τ => {y | y ∈ R.S i ∧ ∃ σ ∈ good, (fun e => σ (e, κ e)) = τ ∧ y ∈ (cell σ).support}
    Θ := R.Θ
    average := fun s i t => Λ s ∘ₗ cellAverageOn cell π (R.region i t 0)
    subset := fun i τ y ⟨_, σ, _, h⟩ => ⟨σ, h⟩
    antitone := fun τ i j le y => And.imp_left (R.antitone le ·)
    zero_mem := R.zero_mem
    start := ?start, congr := ?congr, below := ?below, witness := ?witness, level := ?level, nonneg := ?nonneg }⟩
  case start =>
    obtain ⟨σ, -, hσ⟩ := Law.exists_not_of_pr_lt_one _ (frame.rare.trans_lt (by
      linarith [div_le_one_of_le₀ (one_le_pow₀ large (n := 4)) (by positivity)]))
    obtain ⟨y, hy, survives⟩ := frame.start σ (not_not.1 hσ)
    exact ⟨_, y, survives, σ, not_not.1 hσ, rfl, hy⟩
  case congr =>
    refine fun s i t f g same => congrArg (fun f => Λ s (cellAverage cell π f)) (funext fun y => ?_)
    by_cases h : (Γ.node i).b y ≤ t <;> simp [Preparation.region, h, same y]
  case below =>
    intro s i hi t ht
    have test := Preparation.region_mem_tests hi ht one_lt_two
    rw [← sub_nonneg, ← smul_eq_mul, ← map_smul, ← map_sub]
    refine (fake.nonneg s _ (mem test) (frame.juntas _ test)).trans_eq
      (congrArg (fun f => Λ s (cellAverage cell π f)) (funext fun y => ?_))
    simp [Preparation.region]
  case witness =>
    rintro i hi _ y ⟨survives, σ, hσ, rfl, hy⟩
    obtain ⟨t, ht, below, pos⟩ := frame.thresholds σ hσ i hi y hy survives
    have test := Preparation.region_mem_tests hi ht zero_lt_two
    rw [← mul_one (R.region i t 0)] at test pos
    exact ⟨t, ht, below, fake.pos _ (mem test) (frame.juntas _ test) σ hσ pos⟩
  case level =>
    refine fun s i hi t ht f hf U hU zero => fake.level s _ ?_ U hU fun σ hσ safe => ?_
    · rw [Submodule.span_pow, ← coe_pow] at hf
      exact (Submodule.span_le (p := (Submodule.span ℝ (H : Set _)).comap (cellAverageOn cell π (R.region i t 0)))).2
        (fun g hg => Submodule.subset_span (covered _ (mem_union_right _
          (mul_mem_mul (Preparation.region_mem_regions hi ht zero_lt_two) hg)))) hf
    · refine (Law.ex_congr_support _ fun y hy => ?_).trans (Law.ex_const _ 0)
      by_cases h : y ∈ R.S i ∧ (Γ.node i).b y ≤ t
      · simp [zero _ safe y ⟨h.1, σ, hσ, rfl, hy⟩ h.2]
      · simp only [Pi.mul_apply, Preparation.region, ite_eq_right h, zero_mul]
  case nonneg =>
    intro s i hi t ht φ hφ ψ hψ ξ hξ
    exact (frame.square_nonneg π0 fake covered s (mul_mem_mul (Preparation.region_mem_regions hi ht zero_lt_two) hφ)
      hψ hξ).trans_eq (congrArg (fun f => Λ s (cellAverage cell π f)) (mul_assoc ..))

end LSLowerBound
