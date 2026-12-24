import TractableCSP.Definitions

/-!
# Deleting until nothing changes

Every round but the last deletes something, so the process stops. If the test is monotone, then something survives exactly
when there is a nonempty set all of whose members pass the test against that set.
-/

namespace TractableCSP
open Function
variable {α : Type} {test : Set α → α → Prop} {start : Set α}

theorem iterate_prune_subset (n : ℕ) : (prune test)^[n] start ⊆ start :=
  iterate_le_id_of_le_id (f := prune test) (fun _ => Set.sep_subset _ _) n start

variable [Finite α]

/-- **The process stops,** after no more rounds than there are things to delete. -/
theorem deletion_stops {n : ℕ} (enough : start.ncard ≤ n) :
    prune test ((prune test)^[n] start) = (prune test)^[n] start := by
  have smaller {Z : Set α} (deletes : prune test Z ≠ Z) : (prune test Z).ncard < Z.ncard :=
    Set.ncard_lt_ncard (ssubset_of_subset_of_ne (fun _ mem => mem.1) deletes)
  induction n generalizing start with
  | zero => by_contra deletes; have := smaller (Z := start) deletes; omega
  | succ n ih =>
    by_cases stopped : prune test start = start
    · rw [iterate_fixed stopped, stopped]
    · exact ih (by have := smaller stopped; omega)

theorem somethingSurvives_iff_iterate {n : ℕ} (enough : start.ncard ≤ n) :
    SomethingSurvives start test ↔ ((prune test)^[n] start).Nonempty := by
  refine ⟨fun ⟨m, stopped, nonempty⟩ => ?_, fun nonempty => ⟨n, deletion_stops enough, nonempty⟩⟩
  rw [← iterate_fixed stopped n, ← iterate_add_apply, add_comm, iterate_add_apply] at nonempty
  exact nonempty.mono (iterate_prune_subset m)

theorem somethingSurvives_iff (monotone : ∀ {Z Z' z}, Z ⊆ Z' → test Z z → test Z' z) :
    SomethingSurvives start test ↔ ∃ Z ⊆ start, Z.Nonempty ∧ ∀ z ∈ Z, test Z z := by
  refine ⟨fun ⟨n, stopped, nonempty⟩ => ⟨_, iterate_prune_subset n, nonempty, fun z mem => (stopped.ge mem).2⟩, ?_⟩
  intro ⟨Z, sub, nonempty, passes⟩
  refine (somethingSurvives_iff_iterate le_rfl).2 (nonempty.mono ?_)
  induction start.ncard with
  | zero => exact sub
  | succ n ih => rw [iterate_succ_apply']; exact fun z mem => ⟨ih mem, monotone ih (passes z mem)⟩

end TractableCSP
