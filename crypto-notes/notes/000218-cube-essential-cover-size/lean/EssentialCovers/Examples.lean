import EssentialCovers.Freezing
import EssentialCovers.WhyTwo.Terms

/-!
# The examples of the paper

They also test the definitions. An equation is written `⟨![a₀, a₁, …], b⟩`, for `a₀ * y 0 + a₁ * y 1 + ⋯ = b`.
-/

noncomputable section

open Finset

namespace EssentialCovers

variable {n : ℕ}

/-! ## Section 1: both conditions are needed -/

/-- The first bit is `0`, or the first bit is `1`. -/
def firstBit (n : ℕ) : Finset (Equation ℝ (n + 1)) := {⟨Pi.single 0 1, 0⟩, ⟨Pi.single 0 1, 1⟩}

theorem isCover_firstBit : IsCover (firstBit n) := fun y vertex => by
  simpa [firstBit, Equation.Holds, Pi.single_apply] using vertex 0

/-- Two hyperplanes cover any cube with no redundancy, but they involve only one variable. -/
theorem two_hyperplanes : IsCover (firstBit n) ∧ (∀ D ⊂ firstBit n, ¬ IsCover D) ∧ involved (firstBit n) = {0} := by
  refine ⟨isCover_firstBit, irredundant_of_own_vertices ?_, ?_⟩
  · simp only [firstBit, forall_mem_insert, mem_singleton, forall_eq]
    exact ⟨⟨0, by simp [cube, Equation.Holds]⟩, ⟨1, by simp [cube, Equation.Holds]⟩⟩
  · ext i
    simp [firstBit, Pi.single_apply]

/-- A third, redundant hyperplane brings in all the variables. -/
theorem three_hyperplanes :
    IsCover (insert (sumEquation 0) (firstBit n)) ∧ involved (insert (sumEquation 0) (firstBit n)) = univ :=
  ⟨fun y vertex => (isCover_firstBit y vertex).imp fun _ => And.imp_left mem_insert_of_mem,
    eq_univ_of_forall fun _ => mem_involved.2 ⟨_, mem_insert_self _ _, one_ne_zero⟩⟩

/-- With at least two variables, neither cover is essential. -/
theorem not_essential : ¬ IsEssentialCover (firstBit (n + 1)) ∧ ¬ IsEssentialCover (insert (sumEquation 0) (firstBit (n + 1))) := by
  have unused : ∀ e ∈ firstBit (n + 1), e.coeff 1 = 0 := by simp [firstBit]
  refine ⟨fun h => ?_, fun h => h.irredundant _ (ssubset_insert fun same => one_ne_zero (unused _ same)) isCover_firstBit⟩
  obtain ⟨e, he, nonzero⟩ := h.every_variable 1
  exact nonzero (unused e he)

/-- **Figure 1.** The construction for three bits. -/
theorem pairing_three : pairing ℝ 3 = {⟨![1, 1, 1], 2⟩, ⟨![1, -1, 0], 0⟩, ⟨![0, 0, 1], 0⟩} := by
  have sum : sumEquation (2 : ℝ) = ⟨![1, 1, 1], 2⟩ := by simp [sumEquation, funext_iff, Fin.forall_fin_succ]
  have pair : (pairEquation 0 : Equation ℝ 3) = ⟨![1, -1, 0], 0⟩ := by simp [pairEquation, funext_iff, Fin.forall_fin_succ]
  have leftover : (pairEquation 1 : Equation ℝ 3) = ⟨![0, 0, 1], 0⟩ := by simp [pairEquation, funext_iff, Fin.forall_fin_succ]
  simp [pairing, show range 2 = {0, 1} by decide, sum, pair, leftover]

/-! ## Section 2: a staircase with two steps -/

/-- `y 0 + y 1 = 0` and `y 0 + y 1 = 1`. -/
def firstStep : Finset (Equation ℝ 4) := {⟨![1, 1, 0, 0], 0⟩, ⟨![1, 1, 0, 0], 1⟩}

/-- `y 0 + y 2 + y 3 = 2` and `y 1 + y 2 - y 3 = 1`. -/
def secondStep : Finset (Equation ℝ 4) := {⟨![1, 0, 1, 1], 2⟩, ⟨![0, 1, 1, -1], 1⟩}

theorem holds_four {a b c d r : ℝ} {y : Fin 4 → ℝ} :
    Equation.Holds ⟨![a, b, c, d], r⟩ y ↔ a * y 0 + b * y 1 + c * y 2 + d * y 3 = r := by
  simp [Equation.Holds, Fin.sum_univ_four]

/-- We try all sixteen vertices. -/
theorem isCover_two_steps : IsCover (firstStep ∪ secondStep) := fun y vertex => by
  suffices (y 0 + y 1 = 0 ∨ y 0 + y 1 = 1) ∨ y 0 + y 2 + y 3 = 2 ∨ y 1 + y 2 + -y 3 = 1 by
    simpa only [firstStep, secondStep, mem_union, mem_insert, mem_singleton, or_and_right, exists_or, exists_eq_left, holds_four,
      neg_mul, one_mul, zero_mul, add_zero, zero_add]
  obtain h₀ | h₀ := vertex 0 <;> obtain h₁ | h₁ := vertex 1 <;> obtain h₂ | h₂ := vertex 2 <;> obtain h₃ | h₃ := vertex 3 <;>
    norm_num [h₀, h₁, h₂, h₃]

/-- Each equation has a vertex to itself. -/
theorem irredundant_two_steps : ∀ D ⊂ firstStep ∪ secondStep, ¬ IsCover D := by
  refine irredundant_of_own_vertices ?_
  simp only [firstStep, secondStep, forall_mem_union, forall_mem_insert, mem_singleton, forall_eq, holds_four]
  refine ⟨⟨⟨![0, 0, 0, 0], ?_⟩, ⟨![1, 0, 0, 0], ?_⟩⟩, ⟨![1, 1, 0, 1], ?_⟩, ⟨![1, 1, 0, 0], ?_⟩⟩ <;>
    simp [cube, Fin.forall_fin_succ]

/-- The four equations are an essential cover. -/
theorem two_steps_essential : IsEssentialCover (firstStep ∪ secondStep) where
  hyperplanes := by simp [firstStep, secondStep, Fin.exists_fin_succ]
  isCover := isCover_two_steps
  irredundant := irredundant_two_steps
  every_variable := by simp [firstStep, secondStep, Fin.forall_fin_succ]

/-- The first two equations are crowded, and the last two are not. -/
theorem two_steps_crowded : Crowded firstStep ∧ ¬ Crowded secondStep := by
  have first : involved firstStep = {0, 1} := by simp [Finset.ext_iff, firstStep, Fin.forall_fin_succ]
  have second : involved secondStep = univ := by simp [Finset.ext_iff, secondStep, Fin.forall_fin_succ]
  rw [Crowded, Crowded, first, second]
  simp [firstStep, secondStep]

/-- With the first two variables frozen at `1`, the last two equations read `y 2 + y 3 = 1` and `y 2 - y 3 = 0`. -/
theorem two_steps_frozen : secondStep.image (freeze {0, 1} 1) = {⟨![0, 0, 1, 1], 1⟩, ⟨![0, 0, 1, -1], 0⟩} := by
  rw [secondStep, image_insert, image_singleton]
  congr 2 <;> simp [freeze, funext_iff, Fin.forall_fin_succ, ← one_add_one_eq_two]

/-- The first two equations miss the face where these variables are `1`. The frozen equations cover it, and they are crowded. -/
theorem two_steps_face : (∀ y : Fin 4 → ℝ, y 0 = 1 → y 1 = 1 → ∀ e ∈ firstStep, ¬ e.Holds y) ∧
    IsCover (secondStep.image (freeze {0, 1} 1)) ∧ Crowded (secondStep.image (freeze {0, 1} 1)) := by
  rw [two_steps_frozen]
  refine ⟨fun y h₀ h₁ => ?_, fun y vertex => ?_, ?_⟩
  · simp [firstStep, holds_four, h₀, h₁]
  · obtain h₂ | h₂ := vertex 2 <;> obtain h₃ | h₃ := vertex 3 <;> simp [holds_four, h₂, h₃]
  · have free : involved ({⟨![0, 0, 1, 1], 1⟩, ⟨![0, 0, 1, -1], 0⟩} : Finset (Equation ℝ 4)) = {2, 3} := by
      simp [Finset.ext_iff, Fin.forall_fin_succ]
    rw [Crowded, free]
    simp

/-! ## Section 3.1: the diagonals of the square -/

/-- `y 0 = y 1` and `y 0 + y 1 = 1`. -/
def diagonals : Finset (Equation ℝ 2) := {⟨![1, -1], 0⟩, ⟨![1, 1], 1⟩}

open MvPolynomial in
theorem product_diagonals : product diagonals = (X 0 ^ 2 - X 0) - (X 1 ^ 2 - X 1) := by
  rw [EssentialCovers.product, diagonals, prod_pair (by simp)]
  simp [Equation.polynomial, Fin.sum_univ_two]
  ring

/-- The diagonals can be matched with a variable each, but they cover the square, and the term `y 0 * y 1` cancels. -/
theorem diagonals_cancel : IsCover diagonals ∧ ∃ v, IsMatching diagonals v ∧ ¬ Survives diagonals v := by
  have cover : IsCover diagonals := fun y vertex => by
    obtain h₀ | h₀ := vertex 0 <;> obtain h₁ | h₁ := vertex 1 <;> simp [diagonals, Equation.Holds, Fin.sum_univ_two, h₀, h₁]
  have size : Fintype.card diagonals = 2 := (Fintype.card_coe _).trans (card_pair (by simp))
  have full : ∀ e ∈ diagonals, ∀ i, i ∈ e.vars := by simp [diagonals, Fin.forall_fin_succ]
  exact ⟨cover, (Fintype.equivFinOfCardEq size).toEmbedding, fun e => full e e.2 _, fun survives => survives.not_isCover cover⟩

end EssentialCovers
