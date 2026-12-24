import RamLinearTime.Grandjean.OnAdditionRAM.GuessAndCheck
import RamLinearTime.Grandjean.OnAdditionRAM.LocalChecks
import RamLinearTime.Grandjean.OnAdditionRAM.Words

/-!
# A nondeterministic word RAM on an addition RAM (Lemma 8.2)

A word RAM has more cells than an addition RAM, and more instructions.

* The cells are dealt with by guessing the values that are loaded, and checking them in sorted order. What remains is a witness of
  `O(n)` small numbers and `O(n)` checks of constant time (`Audit`, `LocalChecks`).
* The instructions are replaced with tables, which are guessed and checked as well (`Tables`, `Digits`, `Words`).

So the addition RAM has only to guess `O(n)` cells and go once through a loop of checks (`Blocks`, `Terms`, `GuessAndCheck`).
-/

namespace RamLinearTime

namespace OnAdditionRAM

/-- The first `k n` entries of the table of the witness. -/
def witness (k : ℕ) (x : Input) (guess : ℕ → ℕ) : List ℕ := (List.range (k * x.length)).map (tables guess .witness)

variable {L : Language} (checks : LocalChecks L) {K : ℕ}

/-- Once its tables are correct, the addition RAM can make the checks of the word RAM. -/
theorem LocalChecks.known (large : checks.K < K) :
    Known fun a : Tabulated K => checks.check a.x.entries (witness checks.K a.x a.guess) a.index := by
  have length_le (a : Tabulated K) : a.x.length ≤ a.size := Nat.le_mul_of_pos_left _ (by omega)
  have length : (words K).Num fun a => a.x.length := Additive.length.wide length_le
  have input : (words K).List fun a => (List.range a.x.length).map (a.x.entries.getD · 0) :=
    list_of_small .length (fun a => ⟨Nat.two_pos.trans_le a.x.two_le, length_le a⟩)
      (fun a _ _ => (entry_le ..).trans (length_le a)) fun small lt => small.input lt
  have table : (words K).List fun a => (List.range a.size).map (tables a.guess .witness) :=
    list_of_small (.times K .length) (fun a => ⟨Nat.zero_lt_of_lt a.index_lt, le_rfl⟩) (fun a => a.correct.witness)
      fun small _ => small.table _
  refine known_of_test (checks.quick (input.congr fun a => List.ext_getElem (by simp) (by simp +contextual))
    ((table.take (.mul ((words K).const checks.K) length)).congr fun a => ?_) (Additive.index.wide fun a => a.index_lt.le))
  rw [witness, ← List.map_take, List.take_range, min_eq_left (Nat.mul_le_mul_right _ large.le)]

include checks in
theorem LocalChecks.additive : Nonempty (AdditiveChecks L) := by
  obtain ⟨K, long, large⟩ : ∃ K, 2 ^ 16 ≤ K ∧ checks.K < K := ⟨checks.K + 2 ^ 16, by omega⟩
  obtain ⟨e, same⟩ := checks.known large
  -- The machine checks the laws of the tables, and the term `e`, which is the check of the word RAM if the tables are correct.
  obtain ⟨term, iff⟩ := (checked_laws K).and (q := fun S => e.eval S = 0) ⟨e, fun _ => .rfl⟩
  refine ⟨⟨term, K, 22 * K, by omega, fun x mem => ?_, fun x guess pass => ?_⟩⟩
  on_goal 1 => simp only [iff]
  on_goal 2 => simp only [iff] at pass
  all_goals
    have pos : 0 < x.length := Nat.two_pos.trans_le x.two_le
    have size : 2 ^ 16 ≤ K * x.length := long.trans (Nat.le_mul_of_pos_right _ pos)
    have shorter : checks.K * x.length ≤ K * x.length := Nat.mul_le_mul_right _ large.le
  · obtain ⟨y, ⟨length, entries⟩, pass⟩ := checks.complete x mem
    obtain ⟨T, small, finite, holds, laws⟩ := exists_tables size (y := fun j => min (y.getD j 0) (K * x.length)) fun _ => min_le_right ..
    obtain ⟨guess, rfl, small, finite⟩ := exists_guess small finite
    obtain rfl : witness checks.K x guess = y := List.ext_getElem (by simp [witness, length]) fun j _ lt => by
      have := (entries _ (List.getElem_mem lt)).le.trans (Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt large))
      simpa [witness, holds j (by omega), lt]
    rw [Nat.mul_assoc]
    exact ⟨guess, fun j => (small j).trans (by omega), fun j le => finite j (by omega),
      fun i lt => ⟨laws i lt, (same ⟨⟨x, guess, i⟩, Tables.correct_of_laws (Nat.zero_lt_of_lt lt) laws, lt⟩).2 (pass i)⟩⟩
  · have correct : (tables guess).Correct (K * x.length) := Tables.correct_of_laws (by omega) fun i lt => (pass i lt).1
    exact checks.sound x (witness checks.K x guess) fun i lt =>
      (same ⟨⟨x, guess, i⟩, correct, lt.trans_le shorter⟩).1 (pass i (lt.trans_le shorter)).2

theorem nonempty_additiveChecks (mem : L ∈ NTIME fun n => n) : Nonempty (AdditiveChecks L) :=
  (nonempty_localChecks mem).elim (·.additive)

end OnAdditionRAM

/-- **Lemma 8.2.** -/
theorem NTIME_subset_NLIN : (NTIME fun n => n) ⊆ NLIN := fun _ mem =>
  (OnAdditionRAM.nonempty_additiveChecks mem).elim (·.mem_NLIN)

end RamLinearTime
