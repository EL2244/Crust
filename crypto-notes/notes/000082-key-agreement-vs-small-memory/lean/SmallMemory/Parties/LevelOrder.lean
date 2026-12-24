import SmallMemory.Parties.Efficiency
import Shared.LinearAlgebra.Growth

/-!
# Level order

Alice sends all the offsets of a level in one message, and receives all its tables in Bob's answer. Every vertex has a slot of its
own.
-/

noncomputable section
namespace SmallMemory
open Complexity Shared

namespace Parties
variable {n h : ℕ}

/-- Each task of each level is given `V + 1` jobs, of which it uses one for each vertex. Alice says nothing when she chooses her
rows at the leaves, so Bob has the first word. -/
@[reducible] def levelTimetable (n h : ℕ) : Timetable where
  length := (n * 4 ^ h + 1) * (2 * h + 2)
  task p := if p % (n * 4 ^ h + 1) < width n h (p / (n * 4 ^ h + 1) / 2) then some (.ofPhase (p / (n * 4 ^ h + 1))) else none
  level p := p / (n * 4 ^ h + 1) / 2
  vertex p := p % (n * 4 ^ h + 1)
  aliceSpeaks p := p / (n * 4 ^ h + 1) ≠ 0 ∧ p / (n * 4 ^ h + 1) % 2 = 0
  lastSlot := n * 4 ^ h

theorem IsVertex.lt {t v : ℕ} (hv : IsVertex n h t v) : v < n * 4 ^ h + 1 := Nat.lt_succ_of_lt (hv.2.trans_le (width_le t))

@[reducible] def byLevels (n h : ℕ) : Order n h where
  toTimetable := levelTimetable n h
  time κ t v := (n * 4 ^ h + 1) * κ.phase t + v
  time_lt {κ _ _} hv := block_lt (j := 0) (κ.phase_lt hv.1) hv.lt
  at_time hv := by simp [block_div hv.lt, Nat.mod_eq_of_lt hv.lt, hv.2]
  eq_time {p κ} lt does := by
    obtain ⟨inside, rfl⟩ : _ ∧ Task.ofPhase _ = κ := by simpa only [Option.ite_none_right_eq_some, Option.some.injEq] using does
    exact ⟨_, _, ⟨by have := Nat.div_lt_of_lt_mul lt; omega, inside⟩, by rw [Task.phase_ofPhase, Nat.div_add_mod]⟩
  ready_first hv := block_lt (Nat.lt_succ_self _) hv.lt
  child_first hv _ := block_lt (by simp only [Task.phase]; omega) hv.lt
  reuse hv far := absurd hv.lt (by dsimp only at far; omega)
  bob_speaks hv := by simp [block_div hv.lt, Task.phase]
  alice_speaks hv := by simp [block_div hv.lt, Task.phase]
  alice_last := by simp

theorem levelTimetable_isEasy {h : ℕ → ℕ} (hh : PolyTime h) (low : PolyBounded fun n => 4 ^ h n) :
    Timetable.IsEasy fun n => levelTimetable n (h n) := by
  have leaves : PolyTime fun n => n * 4 ^ h n :=
    (PTime.self.mulNat (.powNat (.const 4) hh.ptime (Cryptography.pbound_of_polyBounded low))).polyTime
  have capped (n h t : ℕ) : width n h t = n * 4 ^ (h - min t h) := by rw [width]; congr 2; omega
  refine ⟨?_, fun _ _ _ hn => leaves.call hn, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp only [capped] <;> polytime

theorem changes_byLevels : changes (byLevels n h).aliceSpeaks (byLevels n h).length ≤ 2 * h + 1 := by
  let speaker (y : ℕ) : Bool := y ≠ 0 ∧ y % 2 = 0
  have (T : ℕ) : changes speaker (T + 1) ≤ T := (Nat.count_succ' _ T).trans_le (Nat.count_le _)
  refine (changes_div speaker _ _).trans_le ?_
  rw [Nat.mul_div_cancel_left _ (Nat.succ_pos _)]
  exact this _

end Parties

open Parties in
theorem levelOrder : LevelOrder := fun h hh low => by
  obtain ⟨P, k, efficient, small, costs⟩ := exists_protocol hh (fun n => byLevels n (h n)) (levelTimetable_isEasy hh low)
  have height := Cryptography.polyBounded_of_pbound hh.ptime.pbound
  obtain ⟨c, poly⟩ : PolyBounded fun n => 2 * ((n * 4 ^ h n + 1) * (2 * h n + 2) + 1) * k n := by fun_prop
  refine ⟨P, c, efficient, fun n => ?_⟩
  obtain ⟨carriesOut, steps, messages⟩ := costs n
  exact ⟨carriesOut, steps.trans (le_of_eq_of_le (by dsimp only; ring) (Nat.mul_le_mul_left _ (poly n))),
    by have := changes_byLevels (n := n) (h := h n); omega⟩

end SmallMemory
