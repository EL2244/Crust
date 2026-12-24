import SearchToDecision.Short.Hybrid
import SearchToDecision.Circuits.Threshold
import SearchToDecision.Solvers.Finds

/-!
# Testing a pair of columns (Section 2.1, and Step 3 in Section 5)

To ask whether the secret sends column `i` to column `j`, delete column `i` from the first code and column `j` from the
second. If the columns match, what remains is equivalent. If not, each code has one column that is unrelated to the other
code, and a sensitive test notices this, on average over the code.
-/

noncomputable section
namespace SearchToDecision
open Complexity Matrix
open Fintype (card)

namespace Short
open MonomialMap
variable {F ρ α : Type} [Field F] {n : ℕ}

/-- `Y` without the column `i`. -/
def delete (i : Fin (n + 1)) (Y : Matrix ρ (Fin (n + 1)) F) : Matrix ρ (Fin n) F := Y.submatrix id i.succAbove

/-- Equivalent codes remain equivalent when matching columns are deleted. -/
theorem exists_delete_mul (g : MonomialMap F (Fin (n + 1))) (j : Fin (n + 1)) (Y : Matrix ρ (Fin (n + 1)) F) :
    ∃ h : MonomialMap F (Fin n), delete j (Y * g.matrix) = delete (g.perm j) Y * h.matrix := by
  choose π moved using fun l => Fin.exists_succAbove_eq (g.perm.injective.ne (j.succAbove_ne l))
  have injective : π.Injective := fun l l' same => by simpa [moved] using congrArg (g.perm j).succAbove same
  exact ⟨⟨.ofBijective π injective.bijective_of_finite, g.scalar ∘ j.succAbove⟩, by ext; simp [delete, moved]⟩

/-- The test `δ`, applied after deleting the column `i` of `Y` and the column `j` of `Y'`. -/
def columnTest (δ : Matrix ρ (Fin n) F → Matrix ρ (Fin n) F → ℝ) (i j : Fin (n + 1)) (Y Y' : Matrix ρ (Fin (n + 1)) F) : ℝ :=
  δ (delete i Y) (delete j Y')

variable [Fintype ρ] [DecidableEq ρ] {δ : Matrix ρ (Fin n) F → Matrix ρ (Fin n) F → ℝ}

namespace IsPairTest
variable (hδ : IsPairTest δ) (i j : Fin (n + 1))
include hδ

theorem columnTest_monomial {S S' : Matrix ρ ρ F} (hS : IsUnit S) (hS' : IsUnit S') (g g' : MonomialMap F (Fin (n + 1)))
    (Y : Matrix ρ (Fin (n + 1)) F) :
    columnTest δ i j (S * Y * g.matrix) (S' * Y * g'.matrix) = columnTest δ (g.perm i) (g'.perm j) Y Y := by
  obtain ⟨h, first⟩ := exists_delete_mul g i (S * Y)
  obtain ⟨h', second⟩ := exists_delete_mul g' j (S' * Y)
  rw [columnTest, first, second]
  exact (hδ.left hS h (delete (g.perm i) Y) _).trans (hδ.right hS' h' _ (delete (g'.perm j) Y))

/-- On an instance, the test `(i, j)` depends only on the code and on the true partner `π j` of `j`. -/
theorem columnTest_instance {S S' : Matrix ρ ρ F} (hS : IsUnit S) (hS' : IsUnit S') (g : MonomialMap F (Fin (n + 1)))
    (Y : Matrix ρ (Fin (n + 1)) F) : columnTest δ i j (S * Y) (S' * Y * g.matrix) = columnTest δ i (g.perm j) Y Y := by
  simpa using hδ.columnTest_monomial i j hS hS' 1 g Y

theorem rowInvariant : RowInvariant fun Y => columnTest δ i j Y Y := fun S Y hS => by
  simpa using hδ.columnTest_instance i j hS hS 1 Y

theorem marked : Marked (fun Y => columnTest δ i j Y Y) {i, j} := fun g fixes Y => by
  simpa [(fixes i (by simp)).1, (fixes j (by simp)).1] using hδ.columnTest_monomial i j isUnit_one isUnit_one g g Y

/-- On average over the code, a mismatch lowers the value of the test by its sensitivity. -/
theorem mean_columnTest [Fintype F] [Nonempty (Fin n)] :
    𝔼 Y, columnTest δ i j Y Y = hybrid δ ∅ - if j = i then 0 else sensitivity δ := by
  split
  · next same =>
    rw [same, sub_zero, hybrid_empty]
    exact mean_surjective (delete i) (fun _ _ => rfl)
      (fun Z => ⟨of fun r => i.insertNth 0 (Z r), by ext; simp [delete]⟩) fun Z => δ Z Z
  · next different =>
    obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm different)
    have anyColumn (c' : Fin n) : hybrid δ {c'} = hybrid δ {c} := by simpa using hδ.hybrid_image {c} (.swap c c')
    simp only [sensitivity, anyColumn, Law.ex_const, sub_sub_cancel]
    -- Up to order, the first matrix is the second with column `j` in the place of column `i`.
    let parts (Y : Matrix ρ (Fin (n + 1)) F) : Matrix ρ (Fin n) F × (ρ → F) := (delete j Y, fun r => Y r j)
    let value (x : Matrix ρ (Fin n) F × (ρ → F)) : ℝ := δ (splice {c} (of fun r _ => x.2 r) x.1) x.1
    have swapped (Y : Matrix ρ (Fin (n + 1)) F) : columnTest δ (j.succAbove c) j Y Y = value (parts Y) := by
      have moved := hδ.columnTest_monomial j j isUnit_one isUnit_one ⟨.swap j (j.succAbove c), fun _ => 1⟩ 1 Y
      simp only [Matrix.one_mul, matrix_one, Matrix.mul_one, Equiv.swap_apply_left] at moved
      refine moved.symm.trans (congrArg (δ · (delete j Y)) (Matrix.ext fun r l => ?_))
      by_cases same : l = c
      · simp [delete, parts, same]
      · simp [delete, parts, same, Equiv.swap_apply_of_ne_of_ne (j.succAbove_ne l) (Fin.succAbove_right_injective.ne same)]
    have onto : parts.Surjective := fun x =>
      ⟨of fun r => j.insertNth (x.2 r) (x.1 r), Prod.ext (by ext; simp [parts, delete]) (by ext; simp [parts])⟩
    rw [Law.ex_congr _ swapped, mean_surjective parts (fun _ _ => rfl) onto, ex_unif_pair]
    refine Law.ex_congr _ fun Z => ?_
    rw [← mean_surjective (fun (R : Matrix ρ (Fin n) F) r => R r c) (fun _ _ => rfl) fun v => ⟨of fun r _ => v r, rfl⟩]
    exact Law.ex_congr _ fun R => congrArg (δ · Z) (Matrix.ext fun r l => by by_cases same : l = c <;> simp [same])

end IsPairTest

variable [Fintype F] [Bits F] [Bits α] {M : Machine F} {s β : ℝ}

omit [Field F] [DecidableEq ρ] in
theorem estimates_columnTest (hδ : M.Estimates (fun x : Matrix ρ (Fin n) F × Matrix ρ (Fin n) F => δ x.1 x.2) s)
    (i j : Fin (n + 1)) :
    M.Estimates (fun x : Matrix ρ (Fin (n + 1)) F × Matrix ρ (Fin (n + 1)) F => columnTest δ i j x.1 x.2) s :=
  have input : M.Computes (fun x : Matrix ρ (Fin (n + 1)) F × Matrix ρ (Fin (n + 1)) F => x) 0 := .id
  (hδ.comp ((input.fst.submatrix id i.succAbove).pair (input.snd.submatrix id j.succAbove))).mono (by linarith)

/-- **Reading off the permutation.** Suppose that a circuit can estimate, for each pair of columns, a number that is close to the
average value of their test. Comparing these numbers with a threshold gives the permutation. -/
theorem IsPairTest.exists_decoder [Nonempty (Fin n)] (hδ : IsPairTest δ) (pos : 0 < β) (small : β ≤ 1)
    (sensitive : β ≤ sensitivity δ) {y : Fin (n + 1) → Fin (n + 1) → α → ℝ} (hy : ∀ i j, M.Estimates (y i j) s) (hs : 1 ≤ s) :
    ∃ κ : α → Law (Fin (n + 1) → Fin (n + 1) → Bool), M.Samples κ (4800 * (n + 1) ^ 4 / β ^ 2 * s) ∧
      ∀ x (π : Equiv.Perm (Fin (n + 1))), (∀ i j, |y i j x - 𝔼 Y, columnTest δ i (π j) Y Y| < β / 4) →
        1 / 2 ≤ (κ x).pr (· = table π) := by
  obtain ⟨κ, hκ, compares⟩ := Machine.Estimates.compare_all (δ := β / 4) (fun p : Fin (n + 1) × Fin (n + 1) => hy p.1 p.2) hs
    (fun _ => hybrid δ ∅ - β / 2) (by linarith) (by linarith)
  refine ⟨_, (hκ.map (fun _ b i j => b (i, j))
    (.wiring (.pi fun i => .pi fun j => (IsProj.apply (i, j)).comp IsProj.id.snd))).mono (le_of_eq ?_), fun x π close => ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  rw [Law.pr_map]
  refine (compares x).trans (Law.pr_mono _ fun b right => funext fun i => funext fun j => ?_)
  obtain ⟨above, below⟩ := abs_lt.1 (close i j)
  rw [hδ.mean_columnTest] at above below
  by_cases partners : π j = i
  · rw [ite_eq_left partners] at above
    exact ((right (i, j)).2 (by linarith)).trans (decide_eq_true partners).symm
  · rw [ite_eq_right partners] at below
    exact ((right (i, j)).1 (by linarith)).trans (decide_eq_false partners).symm

end Short

end SearchToDecision
