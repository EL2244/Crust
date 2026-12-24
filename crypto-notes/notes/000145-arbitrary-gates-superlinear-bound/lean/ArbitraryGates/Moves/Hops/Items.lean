import ArbitraryGates.Moves.SendReceive

/-! # Places that may be empty

On their way through the expander, words sit in lists of places, and a flag says whether a place holds an *item*. We
never say at which place an item is. We only count the items that have a given property. -/

noncomputable section
namespace ArbitraryGates.Hops
open Complexity Finset Function Superlinear
set_option synthInstance.maxSize 4096
variable {α β Γ Λ I J K : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype Γ] {P Q : α → Prop}

/-- The places `I`, of which the flagged ones hold an item. -/
abbrev Items (I α : Type) : Type := I → Bool × α

/-- The number of items with the property `P`. -/
def count (x : Items I α) (P : α → Prop) : ℝ := ∑ i, 𝟙[(x i).1 ∧ P (x i).2]

section
variable {x : Items I α}

theorem count_eq_card [DecidablePred P] : count x P = (univ.filter fun i => (x i).1 ∧ P (x i).2).card := by
  simp [count, ind_eq_ite]

theorem count_true : count x (fun _ => True) = flagged x := by simp [count_eq_card, flagged]

theorem count_nonneg (x : Items I α) (P : α → Prop) : 0 ≤ count x P := sum_nonneg fun _ _ => ind_nonneg _

theorem count_le_card : count x P ≤ Fintype.card I := (sum_le_sum fun _ _ => ind_le_one _).trans (by simp)

theorem count_pos : 0 < count x P ↔ ∃ i, (x i).1 ∧ P (x i).2 := by
  classical simp [count_eq_card, card_pos, Finset.Nonempty]

theorem count_mono (h : ∀ i, (x i).1 → P (x i).2 → Q (x i).2) : count x P ≤ count x Q := by
  classical
  rw [count_eq_card, count_eq_card, Nat.cast_le]
  exact card_le_card fun i => by simp +contextual [h]

theorem count_prod (x : Items (Γ × I) α) (P : α → Prop) : count x P = ∑ v, count (fun i => x (v, i)) P :=
  Fintype.sum_prod_type _

theorem count_eq_sum [Fintype Λ] (g : α → Λ) : count x P = ∑ k, count x fun a => g a = k ∧ P a := by
  simp only [count, and_left_comm (b := g _ = _), ind_and (g _ = _)]
  rw [sum_comm]
  simp only [sum_ind_eq']

end

/-- Each item of `x` goes either to `y` or to `z`. -/
def Splits (x : Items I α) (y : Items J α) (z : Items K α) : Prop := ∀ P, count x P = count y P + count z P

section
variable {x : Items I α} {y : Items J α} {z : Items K α}

theorem Splits.left_le (h : Splits x y z) : count y P ≤ count x P := by linarith [h P, count_nonneg z P]

theorem Splits.right_le (h : Splits x y z) : count z P ≤ count x P := by linarith [h P, count_nonneg y P]

theorem Splits.holds_iff (h : Splits x y z) (a : α) :
    (∃ i, x i = (true, a)) ↔ (∃ j, y j = (true, a)) ∨ ∃ k, z k = (true, a) := by
  simp only [Prod.ext_iff, ← count_pos (P := (· = a)), h _]
  have := count_nonneg y (· = a)
  have := count_nonneg z (· = a)
  exact ⟨fun _ => by by_contra! none; linarith, by rintro (_ | _) <;> linarith⟩

end

/-- The places are divided into the cells `Γ`, and each item `a` is in `cell a`. -/
def Located (cell : α → Γ) (x : Items (Γ × I) α) : Prop := ∀ p, (x p).1 → cell (x p).2 = p.1

theorem Located.count_cell {cell : α → Γ} {x : Items (Γ × I) α} (h : Located cell x) (v : Γ) (P : α → Prop) :
    count (fun i => x (v, i)) P = count x fun a => cell a = v ∧ P a := by
  rw [count_prod x, ← sum_ind_eq v fun v => count (fun i => x (v, i)) P]
  simp only [count, mul_sum, ← ind_and]
  exact sum_congr rfl fun v' _ => sum_congr rfl fun i _ => ind_congr (by have := h (v', i); grind)

/-! ## Adding empty places -/

variable [Strings α] {place : I ↪ J} {x : Items I α}

/-- The item `i` is put at `place i`, and the other places stay empty. -/
def padded (place : I ↪ J) (x : Items I α) : Items J α := extend place x fun _ => (false, blank α)

@[gate_rule] theorem hasCirc_padded [Bits β] {f : β → Items I α} {s : ℕ} (h : HasCirc f s) :
    HasCirc (fun x => padded place (f x)) s := ((hasCirc_extend place _).comp h).mono (by omega)

omit [Fintype I] [Fintype J] in
theorem padded_apply (i : I) : padded place x (place i) = x i := place.injective.extend_apply _ _ i

omit [Fintype I] [Fintype J] in
theorem exists_of_padded {j : J} (flag : (padded place x j).1) : ∃ i, place i = j :=
  by_contra fun empty => by simp [padded, extend_apply' _ _ _ empty] at flag

theorem count_padded : count (padded place x) P = count x P :=
  (Fintype.sum_of_injective place place.injective _ _ (fun _ empty => ind_neg fun h => empty (exists_of_padded h.1))
    fun i => by rw [padded_apply]).symm

end ArbitraryGates.Hops
