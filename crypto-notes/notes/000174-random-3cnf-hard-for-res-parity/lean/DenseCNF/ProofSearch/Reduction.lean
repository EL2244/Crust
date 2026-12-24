import DenseCNF.ProofSearch.Formula
import DenseCNF.ProofSearch.Renaming
import Shared.Complexity.PolyTime.Calculus.Matrix
/-!
# The reduction, and its running time

We list the clauses of a 3-CNF in a table with about `n³` entries, build the formula, and number its variables. The
spare entries hold the clause `x₀ ∨ ¬x₀`, where the paper repeats a clause.
-/
noncomputable section
namespace DenseCNF.Search
open ProofSystems Complexity

section Numbering
open Classical
variable {α : Type} [Coded α] [Finite α]

/-- The position of an element in the list of all elements of its type. -/
def number (a : α) : ℕ := (allOf α).idxOf a

theorem number_injective : Function.Injective (number (α := α)) := fun a _ => (List.idxOf_inj (mem_allOf a)).1

theorem exists_number_eq {j : ℕ} (hj : j < Nat.card α) : ∃ a : α, number a = j :=
  ⟨_, List.get_idxOf nodup_allOf ⟨j, by rwa [length_allOf]⟩⟩

end Numbering

/-- The paper's `C₁, …, C_s`. -/
def table (n ℓ : ℕ) [NeZero n] (F : CNF ℕ) (q : Address ℓ) : Clause (Fin n) :=
  (rename (Fin.ofNat n) F).getD (number q) [(0, true), (0, false)]

variable {n ℓ : ℕ} [NeZero n] {F : CNF ℕ}

theorem length_table_le (width : F.WidthAtMost 3) (q : Address ℓ) : (table n ℓ F q).length ≤ 3 := by
  unfold table rename CNF.WidthAtMost at *
  grind

theorem holds_table (fits : F.length ≤ 2 ^ ℓ) {a : Fin n → Bool} :
    (∀ q, (table n ℓ F q).Holds a) ↔ (rename (Fin.ofNat n) F).Holds a := by
  refine ⟨fun h C hC => ?_, fun h q => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hC
    obtain ⟨q, rfl⟩ := exists_number_eq (α := Address ℓ) (hj.trans_le (by simpa [rename] using fits))
    simpa [table, hj] using h q
  · by_cases hq : number q < (rename (Fin.ofNat n) F).length
    · simpa [table, hq] using h _ (List.getElem_mem hq)
    · simp [table, hq]

theorem satisfiable_iff_table (fits : F.length ≤ 2 ^ ℓ) (vars : ∀ C ∈ F, ∀ l ∈ C, l.1 < n) :
    F.Satisfiable ↔ ∃ a, ∀ q, (table n ℓ F q).Holds a := by
  simp only [holds_table fits]
  refine ⟨fun h => satisfiable_of_rename Fin.val ?_, satisfiable_of_rename _⟩
  rwa [rename_rename _ fun C hC l hl => Nat.mod_eq_of_lt (vars C hC l hl)]

/-- The paper's `n`. It exceeds a constant `n₀`, the length of `F`, its number of clauses and each of its variables. -/
abbrev depth (n₀ : ℕ) (F : CNF ℕ) : ℕ := n₀ + F.size + F.length + (F.flatten.map Prod.fst).sum + 1

theorem lt_depth (n₀ : ℕ) (F : CNF ℕ) : ∀ C ∈ F, ∀ l ∈ C, l.1 < depth n₀ F := fun C hC l hl => by
  have : l.1 ≤ (F.flatten.map Prod.fst).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem (List.mem_flatten_of_mem hC hl))
  unfold depth; omega

/-- The paper's `log s`. Here `s` is a power of two between `4 n³` and `8 n³`, where the paper has `8 n³` and `16 n³`. -/
def addressLength (n : ℕ) : ℕ := Nat.log 2 (4 * n ^ 3) + 1

theorem le_two_pow_addressLength (n : ℕ) : 4 * n ^ 3 ≤ 2 ^ addressLength n :=
  (Nat.lt_pow_succ_log_self one_lt_two _).le

theorem two_pow_addressLength_le (n : ℕ) [NeZero n] : 2 ^ addressLength n ≤ 8 * n ^ 3 := by
  have := Nat.pow_log_le_self 2 (x := 4 * n ^ 3) (by simp [NeZero.ne n])
  rw [addressLength, Nat.pow_succ]; omega

def reduce (n₀ : ℕ) (F : CNF ℕ) : CNF ℕ :=
  rename number (formula (table (depth n₀ F) (addressLength (depth n₀ F)) F))

theorem polyTime_reduce (n₀ : ℕ) : PolyTime (reduce n₀) := by
  have few : PBound enc fun F : CNF ℕ => 2 ^ addressLength (depth n₀ F) :=
    PBound.of_le (PTime.pbound (n := fun F => 8 * depth n₀ F ^ 3) (by polytime)) fun _ => two_pow_addressLength_le _
  have addresses : Listed enc fun F : CNF ℕ => Address (addressLength (depth n₀ F)) := .words (by polytime) few
  polytime

end DenseCNF.Search
