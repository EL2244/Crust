import Mathlib

/-! Sums over lists (concatenated lists, filtered lists, double sums, sums with a single term), the blocks of a
concatenation, and sections. -/

noncomputable section

namespace Complexity

variable {α β M : Type*} [AddCommMonoid M]

theorem sum_map_flatMap (l : List α) (g : α → List β) (f : β → M) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l <;> simp [*]

theorem sum_map_filter (l : List α) (p : α → Prop) [DecidablePred p] (f : α → M) :
    ((l.filter fun a => decide (p a)).map f).sum = (l.map fun a => if p a then f a else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [*]

theorem sum_map_comm (l : List α) (l' : List β) (f : α → β → M) :
    (l.map fun a => (l'.map (f a)).sum).sum = (l'.map fun b => (l.map fun a => f a b).sum).sum := by
  induction l <;> simp [*, List.sum_map_add]

theorem sum_map_congr {l : List α} {f g : α → M} (h : ∀ a ∈ l, f a = g a) : (l.map f).sum = (l.map g).sum :=
  congrArg List.sum (List.map_congr_left h)

/-- Over a duplicate-free list containing `a`, the sum reduces to the term at `a`. -/
theorem sum_map_ite_eq [DecidableEq α] {l : List α} (nodup : l.Nodup) {a : α} (mem : a ∈ l) (f : α → M) :
    (l.map fun b => if b = a then f b else 0).sum = f a := by
  rw [List.sum_map_eq_nsmul_single a _ fun b hb _ => by simp [hb], List.count_eq_one_of_mem nodup mem, ite_eq_left rfl,
    one_nsmul]

theorem sum_map_le_length_mul {l : List α} {f : α → ℕ} {n : ℕ} (h : ∀ a ∈ l, f a ≤ n) :
    (l.map f).sum ≤ l.length * n := by
  simpa using List.sum_le_length_nsmul (l.map f) n (by simpa using h)

theorem length_flatMap_le {l : List α} {g : α → List β} {n : ℕ} (h : ∀ a ∈ l, (g a).length ≤ n) :
    (l.flatMap g).length ≤ l.length * n :=
  List.length_flatMap.trans_le (sum_map_le_length_mul h)

/-- Extracting one block from a concatenation of lists that all have the same length. -/
theorem take_drop_flatten_ofFn {β : Type} {m L : ℕ} {f : Fin m → List β} (h : ∀ j, (f j).length = L) (j : Fin m) :
    ((List.ofFn f).flatten.drop (j * L)).take L = f j := by
  induction m with
  | zero => exact j.elim0
  | succ m ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    induction j using Fin.cases with
    | zero => simp [h]
    | succ j =>
      rw [Fin.val_succ, Nat.succ_mul, Nat.add_comm, ← h 0, List.drop_length_add_append, h 0]
      exact ih (fun _ => h _) j

theorem length_sections (L : List (List α)) : L.sections.length = (L.map List.length).prod := by
  induction L with
  | nil => rfl
  | cons l L ih => simp [List.length_flatMap, ih, Nat.mul_comm]

end Complexity
