import Mathlib
/-! # Boxes of challenges, counted -/
namespace VrfRefine.Rotatable.Play
open Finset
/-- Box t gives each group an interval of blocks: all in 24 to 31, all in 32 to 39, or one group in a block apart from the others. -/
def box (t i : ℕ) : ℕ × ℕ :=
  if t = 154 then (24, 32) else if t = 155 then (32, 40) else
  if i = t / 14 then if t % 14 < 2 then (22 + t % 14, 23 + t % 14) else (30 + t % 14, 31 + t % 14)
  else (24, if t % 14 < 2 then 30 else 29)
/-- The first leaf of group i in block b or later. -/
def start (b i : ℕ) : ℕ := (1024 * b - 22528 + 10 - i) / 11
def choices (t : ℕ) (i : Fin 11) : Finset ℕ := Ico (start (box t i).1 i) (start (box t i).2 i)
/-- The nodes at or above the blocks of box t. -/
def above (t : ℕ) : List ℕ := ((List.range 11).flatMap fun i =>
  (List.range' (box t i).1 ((box t i).2 - (box t i).1)).flatMap fun b => (List.range 6).map (b / 2 ^ ·)).eraseDups
theorem count : 2 ^ 121 * 267 / 2 ^ 23 + 1 ≤
    ((List.range 156).map fun t => ((List.range 11).map fun i => start (box t i).2 i - start (box t i).1 i).prod).sum := by decide +kernel
theorem boxes_apart : ∀ t < 156, ∀ u < t, ∃ i < 11, (box t i).2 ≤ (box u i).1 ∨ (box u i).2 ≤ (box t i).1 := fun t a u b => by
  refine ⟨if t = 155 then (u / 14 + 1) % 11 else if t = 154 then u / 14 else t / 14, by split_ifs <;> omega, ?_⟩
  unfold box; split_ifs <;> dsimp only <;> omega
set_option maxHeartbeats 800000 in
theorem small : ∀ t < 156, (∀ i < 11, 22 ≤ (box t i).1 ∧ (box t i).2 ≤ 44) ∧ (∃ i < 11, 24 ≤ (box t i).1) ∧
    ((above t).filter (· ≠ 0)).length ≤ 17 := fun t h => by interval_cases t <;> decide +kernel
theorem block {t i j} (ht : t < 156) (h : j ∈ choices t i) :
    (box t i).1 ≤ (22528 + 11 * j + i) / 1024 ∧ (22528 + 11 * j + i) / 1024 < (box t i).2 ∧ j < 2048 := by
  have := (small t ht).1 i i.2; have := i.2
  simp only [choices, start, mem_Ico] at *; omega
theorem boxes_upto (n : ℕ) (hn : n ≤ 156) : ∃ S : Finset (Fin 11 → ℕ), (∀ j ∈ S, ∃ t < n, ∀ i, j i ∈ choices t i) ∧
    ((List.range n).map fun t => ((List.range 11).map fun i => start (box t i).2 i - start (box t i).1 i).prod).sum = #S := by
  refine ⟨(range n).biUnion fun t => Fintype.piFinset (choices t),
    fun j m => by simpa only [mem_biUnion, mem_range, Fintype.mem_piFinset] using m, ?_⟩
  rw [card_biUnion]
  · rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    refine sum_congr rfl fun t _ => ?_
    rw [← List.prod_toFinset _ List.nodup_range, List.toFinset_range, ← Fin.prod_univ_eq_prod_range, Fintype.card_piFinset]
    simp only [choices, Nat.card_Ico]
  have d t u (ht : t < 156) (n : u < t) : Disjoint (Fintype.piFinset (choices t)) (Fintype.piFinset (choices u)) :=
    disjoint_left.2 fun j a b => by
      obtain ⟨i, hi, c⟩ := boxes_apart t ht u n
      have := block ht (Fintype.mem_piFinset.1 a ⟨i, hi⟩); have := block (n.trans ht) (Fintype.mem_piFinset.1 b ⟨i, hi⟩)
      dsimp only at *; omega
  exact fun t a u b n => (lt_or_gt_of_ne n).elim (fun l => (d u t ((mem_range.1 b).trans_le hn) l).symm) (d t u ((mem_range.1 a).trans_le hn))
theorem boxes : ∃ S : Finset (Fin 11 → ℕ), 2 ^ 121 * 267 / 2 ^ 23 + 1 ≤ #S ∧ ∀ j ∈ S, ∃ t < 156, ∀ i, j i ∈ choices t i :=
  let ⟨S, a, b⟩ := boxes_upto 156 le_rfl; ⟨S, count.trans_eq b, a⟩
end VrfRefine.Rotatable.Play
