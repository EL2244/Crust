import SmallMemory.Parties.Efficiency
import Shared.LinearAlgebra.Growth

/-!
# Depth-first order

The parties go through the leaves from left to right. After each leaf they process the vertices whose last leaf it is, from the
bottom up. A level then needs only four slots, or `n` at the top, however high the trees are.
-/

noncomputable section
namespace SmallMemory
open Complexity Shared Finset

namespace Parties
variable {n h : ℕ}

/-- The leaves are numbered from 1, and each is given `2 h + 2` jobs, one for each task of each level. The last leaf of the vertex
`(t, v)` has the number `(v + 1) 4 ^ t`. -/
def depthFirstTask (h p : ℕ) : Option Task :=
  if 0 < p / (2 * h + 2) ∧ 4 ^ (p % (2 * h + 2) / 2) ∣ p / (2 * h + 2) then some (.ofPhase (p % (2 * h + 2))) else none

@[reducible] def depthFirstTimetable (n h : ℕ) : Timetable where
  length := (2 * h + 2) * (n * 4 ^ h + 1)
  task := depthFirstTask h
  level p := p % (2 * h + 2) / 2
  vertex p := p / (2 * h + 2) / 4 ^ (p % (2 * h + 2) / 2) - 1
  aliceSpeaks p := depthFirstTask h p = some .ready
  lastSlot := n + 3

theorem lastLeaf_le_iff {t v : ℕ} (le : t ≤ h) : (v + 1) * 4 ^ t ≤ n * 4 ^ h ↔ v < width n h t := by
  rw [show n * 4 ^ h = width n h t * 4 ^ t by rw [width, mul_assoc, ← pow_add, Nat.sub_add_cancel le]]
  exact Nat.mul_le_mul_right_iff (by positivity)

theorem depthFirstTask_eq (κ : Task) {t : ℕ} (le : t ≤ h) (v : ℕ) :
    depthFirstTask h ((2 * h + 2) * ((v + 1) * 4 ^ t) + κ.phase t) = some κ := by
  simp [depthFirstTask, block_div (κ.phase_lt le), Nat.mod_eq_of_lt (κ.phase_lt le)]

@[reducible] def depthFirst (n h : ℕ) : Order n h where
  toTimetable := depthFirstTimetable n h
  time κ t v := (2 * h + 2) * ((v + 1) * 4 ^ t) + κ.phase t
  time_lt {κ _ _} hv := block_lt (j := 0) (Nat.lt_succ_of_le ((lastLeaf_le_iff hv.1).2 hv.2)) (κ.phase_lt hv.1)
  at_time {κ _ _} hv := by simp [depthFirstTask_eq κ hv.1, block_div (κ.phase_lt hv.1), Nat.mod_eq_of_lt (κ.phase_lt hv.1)]
  eq_time {p κ} lt does := by
    simp only [depthFirstTask, Option.ite_none_right_eq_some, Option.some.injEq] at does
    obtain ⟨⟨pos, _ | v, leaf⟩, rfl⟩ := does
    · omega
    have le : p % (2 * h + 2) / 2 ≤ h := by have := Nat.mod_lt p (show 0 < 2 * h + 2 by omega); omega
    rw [mul_comm (4 ^ _)] at leaf
    exact ⟨_, v, ⟨le, (lastLeaf_le_iff le).1 (leaf ▸ Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul lt))⟩,
      by rw [Task.phase_ofPhase, ← leaf, Nat.div_add_mod]⟩
  ready_first _ := Nat.lt_succ_self _
  child_first {t v} _ _ := by
    refine Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ ?_) (by simp only [Task.phase]; omega)
    rw [pow_succ', ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  reuse {t u v} hv (far : u + (n + 3) < v) := by
    have below : t < h := hv.1.lt_of_ne (by rintro rfl; have := width_top (n := n) ▸ hv.2; omega)
    refine ⟨below, block_lt ?_ (Task.phase_lt _ below)⟩
    rw [pow_succ', ← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  bob_speaks hv := by simp [depthFirstTask_eq _ hv.1]
  alice_speaks hv := by simp [depthFirstTask_eq _ hv.1]
  alice_last := by simp [depthFirstTask, Task.ofPhase]

theorem depthFirstTimetable_isEasy {h : ℕ → ℕ} (hh : PolyTime h) : Timetable.IsEasy fun n => depthFirstTimetable n (h n) := by
  have phase {α : Type} {e : α → Tree} {n p : α → ℕ} (hn : PTime e n) (hp : BTime e p) :
      PTime e fun a => p a % (2 * h (n a) + 2) := .modBinary hp (by polytime) fun _ => Nat.succ_pos _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> dsimp only <;> polytime

/-- Each stretch in which Alice speaks accounts for two changes of the speaker. -/
theorem changes_le_two_mul (f : ℕ → Bool) (T : ℕ) : changes f T ≤ 2 * Nat.count (f ·) (T + 1) := by
  suffices changes f T + (if f T then 1 else 0) ≤ 2 * Nat.count (f ·) (T + 1) by omega
  induction T <;> grind

/-- There are at most twice as many vertices as leaves. -/
theorem sum_width_le : ∑ t ∈ range (h + 1), width n h t ≤ 2 * (n * 4 ^ h) := by
  induction h with
  | zero => simp; omega
  | succ h ih =>
    simp only [width] at ih
    simp only [sum_range_succ' _ (h + 1), width, Nat.add_sub_add_right, Nat.sub_zero, pow_succ, ← mul_assoc n]
    omega

/-- Alice speaks once for each vertex, and once for the root. -/
theorem changes_depthFirst : changes (depthFirst n h).aliceSpeaks (depthFirst n h).length ≤ 2 * (2 * (n * 4 ^ h) + 1) := by
  let O := depthFirst n h
  refine (changes_le_two_mul _ _).trans (Nat.mul_le_mul_left 2 ?_)
  rw [Nat.count_eq_card_filter_range]
  calc _ ≤ #(insert O.length ((range (h + 1)).biUnion fun t => (range (width n h t)).image (O.time .ready t))) := by
        refine card_le_card fun p hp => ?_
        obtain ⟨inside, speaks⟩ := mem_filter.1 hp
        refine mem_insert.2 ((Nat.le_of_lt_succ (mem_range.1 inside)).eq_or_lt.imp_right fun lt => ?_)
        obtain ⟨t, v, hv, rfl⟩ := O.eq_time lt (of_decide_eq_true speaks)
        exact mem_biUnion.2 ⟨t, mem_range.2 (Nat.lt_succ_of_le hv.1), mem_image_of_mem _ (mem_range.2 hv.2)⟩
    _ ≤ ∑ t ∈ range (h + 1), width n h t + 1 := (card_insert_le _ _).trans <| Nat.succ_le_succ <|
        card_biUnion_le.trans (sum_le_sum fun t _ => card_image_le.trans (card_range _).le)
    _ ≤ _ := Nat.succ_le_succ sum_width_le

end Parties

open Parties in
theorem depthFirstOrder : DepthFirstOrder := fun h hh => by
  obtain ⟨P, k, efficient, small, costs⟩ := exists_protocol hh (fun n => depthFirst n (h n)) (depthFirstTimetable_isEasy hh)
  have height := Cryptography.polyBounded_of_pbound hh.ptime.pbound
  obtain ⟨c, poly⟩ : PolyBounded fun n => 2 * ((2 * h n + 2) * (n + 1) + 1) * k n := by fun_prop
  refine ⟨P, c + 4, efficient, fun n => ?_⟩
  obtain ⟨carriesOut, steps, messages⟩ := costs n
  refine ⟨carriesOut, ?_, by have := changes_depthFirst (n := n) (h := h n); rw [add_mul]; omega⟩
  have one : 1 ≤ 4 ^ h n := Nat.one_le_pow _ _ (by norm_num)
  have larger : n ^ c + c ≤ n ^ (c + 4) + (c + 4) := by
    rcases n.eq_zero_or_pos with rfl | pos
    · cases c <;> simp
    · have := Nat.pow_le_pow_right pos (Nat.le_add_right c 4); omega
  calc (P n).steps ≤ 2 ^ (n + 1) * ((2 * h n + 2) * (n * 4 ^ h n + 1) + 1) * k n := steps
    _ ≤ 2 ^ (n + 1) * ((2 * h n + 2) * (n * 4 ^ h n + 4 ^ h n) + 4 ^ h n) * k n := by gcongr
    _ = 4 ^ h n * 2 ^ n * (2 * ((2 * h n + 2) * (n + 1) + 1) * k n) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ ((poly n).trans larger)

end SmallMemory
