import QuantumIdealCipher.Convert.Progress

/-! # Building the strong closure

Complete the chains into the log, and copy the log to a table. Then run the stages backwards. This time every entry is
found in that table, so the log is erased and no word is drawn or given back. -/

noncomputable section
namespace QuantumIdealCipher.Convert
open Program Closure Function Database
variable {net : Network} {s : ℕ} {V : Type} [AddCommGroup V] [Module F2 V] {F : Oracle net.roundShape V}
  {K : Submodule F2 V} {A : Database net V} {m : Memory net s V} {log : Fin (s + s) → Option (Cycle F)}

/-- Writes the cycles of the strong closure in the log. -/
def explore : Routine net s Unit := each (List.finRange (s + s)) stage

/-- Fills the full table with the strong closure. -/
def close : Routine net s Unit := explore ;; fullTable.store (slotsOf (known (s + s))) ;; explore.inv

/-- While the full table is empty, the old database and the log account for all the words in the registers. -/
theorem Progress.accounts {n : ℕ} (p : Progress A m.ciphers.cell n log) (h : Fits F K A s) (has : m.Has A)
    (empty : m.full.Holds ∅) : Accounts (A.add (A.rounds ∪ roundsOf (contents log)) ∅) F K
      (contents (rounds m.rounds.cell log)) (m.logged log).state.2 := by
  have current := h.admissible_stage p.sound
  refine ⟨current, (has.contents_rounds log).ge, h.le.trans le_add_space, ?_⟩
  rintro (k | k | k | k | ⟨k, c⟩)
  · exact Table.word_mem has.real (fun _ he => he.elim) k
  · exact Table.word_mem has.rounds (fun w hw => current.rounds_in w (.inl hw)) k
  · exact Table.word_mem has.ciphers (fun e he => current.ciphers_in e (.inl he)) k
  · exact Table.word_mem empty (fun _ he => he.elim) k
  show (log k).elim 0 (·.coordsIn .univ) c ∈ _
  rcases logged : log k with _ | Z
  · exact zero_mem _
  have inside := Cycle.in_of_rounds fun i => current.rounds_in _ (.inr ⟨Z, ⟨k, logged⟩, i, rfl⟩)
  cases c <;> simp only [Option.elim, Trace.coordsIn, Set.mem_univ, ite_true]
  · exact inside.mask
  · exact inside.x _

variable (K A m) in
/-- Stage `j` leads from one log to the next, both when the full table is still empty and when it already holds the
strong closure. -/
def StageRuns (j : Fin (s + s)) (log log' : Fin (s + s) → Option (Cycle F)) : Prop :=
  ∀ full : Table net.roundShape s V, full.Holds ∅ ∨ full.Holds (strong F A) →
    (stage j).Runs .absent K () (Memory.logged { m with full } log).state (Memory.logged { m with full } log').state

theorem Progress.step {j : Fin (s + s)} (p : Progress A m.ciphers.cell j log) (h : Fits F K A s) (has : m.Has A) :
    ∃ log', Progress A m.ciphers.cell (j + 1) log' ∧ StageRuns K A m j log log' := by
  rcases (Nat.lt_or_ge j s).elim (p.early h has) (p.late h has) with ⟨nothing, progress⟩ | ⟨Z, seed, chooses⟩
  · exact ⟨log, progress, fun _ _ => stage_runs_none p.empty nothing⟩
  refine ⟨_, chooses.progress, fun full holds => stage_runs_some p.empty chooses.choice ?_⟩
  have sound : contents (rounds m.rounds.cell log) ⊆ F.entries :=
    (has.contents_rounds log).le.trans (h.admissible_stage p.sound).rounds_mem
  rcases holds with empty | closure
  · refine logCycle_runs p.empty chooses.origin_eq (Set.union_subset sound ?_) (.inr ⟨_, ?_, chooses.starts⟩)
    · exact (Table.contents_cell empty).le.trans (Set.empty_subset _)
    · exact Progress.accounts (m := { m with full }) p h ⟨has.real, has.rounds, has.ciphers⟩ empty
  · refine logCycle_runs p.empty chooses.origin_eq (Set.union_subset sound ?_) (.inl ?_)
    · exact (Table.contents_cell closure).le.trans h.growsTo.mem
    · rw [Table.contents_cell closure]
      exact chooses.complete

theorem exists_logs (h : Fits F K A s) (has : m.Has A) {n : ℕ} (le : n ≤ s + s) :
    ∃ logs : ℕ → Fin (s + s) → Option (Cycle F), logs 0 = (fun _ => none) ∧ Progress A m.ciphers.cell n (logs n) ∧
      ∀ j : Fin (s + s), j < n → StageRuns K A m j (logs j) (logs (j + 1)) := by
  induction n with
  | zero => exact ⟨fun _ _ => none, rfl, .start, by simp⟩
  | succ n ih =>
    obtain ⟨logs, start, progress, runs⟩ := ih (by omega)
    obtain ⟨log, progress, last⟩ := progress.step (j := ⟨n, le⟩) h has
    refine ⟨update logs (n + 1) log, by simpa using start, by simpa using progress, fun j lt => ?_⟩
    rw [update_of_ne lt.ne]
    rcases (Nat.le_of_lt_succ lt).eq_or_lt with same | earlier
    · obtain rfl : j = ⟨n, le⟩ := Fin.ext same
      rwa [update_self]
    · rw [update_of_ne (by omega)]
      exact runs j earlier

/-- The three steps, for fixed contents of the other tables. -/
theorem close_takes_of_has (h : Fits F K A s) (has : m.Has A) : (close : Routine net s Unit).Takes .absent K ()
    (fullTable.Holding (m.logged (F := F) fun _ => none).state ∅)
    (fullTable.Holding (m.logged (F := F) fun _ => none).state (strong F A)) := by
  obtain ⟨logs, start, progress, runs⟩ := exists_logs h has le_rfl
  have explores {X} (hX : ∀ T : Table net.roundShape s V, T.Holds X → T.Holds ∅ ∨ T.Holds (strong F A)) :
      (explore : Routine net s Unit).Takes .absent K () (fullTable.Holding (m.logged (logs 0)).state X)
        (fullTable.Holding (m.logged (logs (s + s))).state X) := by
    refine Takes.forAll fun full holds => ?_
    simp only [Memory.put_full]
    exact (Runs.upTo (fun n => (Memory.logged { m with full } (logs n)).state)
      fun j => runs j j.2 full (hX full holds)).takes
  have slots (full) : (slotsOf (known (s + s))).entry (Memory.logged { m with full } (logs (s + s))).state =
      rounds m.rounds.cell (logs (s + s)) := by
    rw [entry_slotsOf, values_known _ progress.empty fun _ _ => ⟨rfl, rfl⟩]
  have entries : (slotsOf (known (s + s))).entries (m.logged (logs (s + s))).state = strong F A := by
    rw [← progress.result h (Table.contents_cell has.ciphers), ← has.contents_rounds, ← slots m.full]
    rfl
  rw [← start]
  refine (explores fun _ => .inl).seq (Takes.seq ?_ (explores fun _ => .inr).inv)
  rw [← entries]
  refine TableAt.store_takes (fun full => ?_) ?_
  · rw [Memory.put_full]
    exact (slots full).trans (slots m.full).symm
  · rw [entries, ← h.growsTo.finite.cast_ncard_eq]
    exact_mod_cast h.few_rounds

/-- **The full table receives the strong closure**, in every order. -/
theorem close_takes (h : Fits F K A s) : (close : Routine net s Unit).Takes .absent K ()
    (Stores ∅ A.rounds A.ciphers ∅) (Stores ∅ A.rounds A.ciphers (strong F A)) := by
  have stores (X state) :
      (∃ m : Memory net s V, m.Has A ∧ fullTable.Holding (m.logged (F := F) fun _ => none).state X state) ↔
        Stores ∅ A.rounds A.ciphers X state := by
    constructor
    · rintro ⟨m, has, full, holds, rfl⟩
      exact ⟨_, _, _, _, has.real, has.rounds, has.ciphers, holds, Memory.put_full _ full⟩
    · rintro ⟨real, rounds, ciphers, full, hReal, hRounds, hCiphers, holds, rfl⟩
      refine ⟨{ real, rounds, ciphers, full }, ⟨hReal, hRounds, hCiphers⟩, full, holds, ?_⟩
      rw [Memory.put_full]
      rfl
  exact (Takes.forAll fun _ has => close_takes_of_has h has).congr (stores _) (stores _)

end QuantumIdealCipher.Convert
