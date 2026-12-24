import QuantumIdealCipher.Simulator.Search
import QuantumIdealCipher.Chains.Extensions

/-! # The order in which chains are completed

Given some entries, the search picks one cycle after another until every cycle with a window is in the log. The order
depends on the slots in which the entries are given, but the set of entries at the end does not: it is the generated
set. This file describes the log as a function of the given entries, and `ExploreRuns` shows that the program writes
it. -/

noncomputable section
namespace QuantumIdealCipher.Closure
open Complexity
variable {net : Network} {s : ℕ} {V ι : Type} [AddCommGroup V] [Module F2 V] {F : Oracle net.roundShape V}

variable (given : ι → Option (net.Round V)) (log : Fin s → Option (Cycle F))

/-- The given entries, and those of the cycles in the log. -/
def rounds : ι ⊕ Fin s × Fin net.r → Option (net.Round V) := Sum.elim given fun k => (log k.1).map (·.round k.2)

/-- The cipher entries of their outer pairs. -/
def ciphers (π : (ι ⊕ Fin s × Fin net.r) × (ι ⊕ Fin s × Fin net.r)) : Option (net.Cipher V) :=
  (outerPoint (rounds given log π.1) (rounds given log π.2)).map F.cipher.entryAt

theorem contents_rounds : contents (rounds given log) = contents given ∪ roundsOf (contents log) := by
  ext w
  simp only [contents, rounds, roundsOf, Sum.exists, Sum.elim_inl, Sum.elim_inr, Prod.exists,
    Option.map_eq_some_iff, Set.mem_union, Set.mem_ofPred_eq]
  exact or_congr_right ⟨fun ⟨j, i, Z, hZ, h⟩ => ⟨Z, ⟨j, hZ⟩, i, h⟩, fun ⟨Z, ⟨j, hZ⟩, i, h⟩ => ⟨j, i, Z, hZ, h⟩⟩

theorem ciphers_mem (π) (e : net.Cipher V) (h : ciphers given log π = some e) : e ∈ F.cipher.entries := by
  obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.1 h
  exact F.cipher.entryAt_mem z

variable {given} in
theorem rounds_mem (sound : contents given ⊆ F.entries) (i) (w : net.Round V) (h : rounds given log i = some w) :
    w ∈ F.entries := by
  obtain h | ⟨Z, -, j, rfl⟩ := (contents_rounds given log).subset ⟨i, h⟩
  exacts [sound h, Z.round_mem j]

variable {given log} in
/-- These cipher entries answer queries at points that the round entries determine. -/
theorem asked_ciphers (sound : contents given ⊆ F.entries) :
    Asked F (spanOf (contents (rounds given log))) (contents (ciphers given log)) := by
  rintro e ⟨π, h⟩
  obtain ⟨z, point, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨w, first, rest⟩ := Option.bind_eq_some_iff.1 point
  obtain ⟨w', second, -⟩ := Option.bind_eq_some_iff.1 rest
  rw [first, second] at point
  refine ⟨F.cipher.entryAt_mem z, z.back, ?_⟩
  rw [F.cipher.entryAt_matches z]
  have known {i w} (h : rounds given log i = some w) : w.In (spanOf (contents (rounds given log))) := in_spanOf ⟨i, h⟩
  exact outerPoint_in (rounds_mem log sound _ _ first) (rounds_mem log sound _ _ second) (known first) (known second)
    point

variable [Fintype ι] [DecidableEq ι] [Coded ι]

/-- The cycle through the window that the search returns. -/
def next : Option (Cycle F) :=
  (Search.result Sum.inr (rounds given log) (ciphers given log)).map fun g =>
    (Cycle.exists_agreeAt F (g.1.trace (rounds given log) (ciphers given log)) g.1.1.isLt.le).choose

variable (F s) in
/-- The log after `n` stages. -/
def after : ℕ → Fin s → Option (Cycle F)
  | 0 => fun _ => none
  | n + 1 => fun j => if j.val = n then next given (after n) else after n j

variable {given log}

/-! ## One stage -/

theorem next_of_some (sound : contents given ⊆ F.entries) {guess key}
    (h : Search.result Sum.inr (rounds given log) (ciphers given log) = some (guess, key)) :
    ∃ Z : Cycle F, next given log = some Z ∧ Z ∉ contents log ∧
      Search.Found Z (contents (rounds given log))
        (guess.trace (rounds given log) (ciphers given log)) guess.1 key := by
  obtain ⟨Z, found, new⟩ := Search.of_result_some (rounds_mem log sound) (ciphers_mem given log) h
  refine ⟨Z, ?_, fun ⟨j, hj⟩ => new ⟨j, fun i => by simp [rounds, hj]⟩, found⟩
  rw [next, h]
  have chosen := (Cycle.exists_agreeAt F (guess.trace (rounds given log) (ciphers given log)) guess.1.2.le).choose_spec
  exact congrArg some (Cycle.eq_of_agreeAt guess.1.2.le (chosen.trans found.vertex.symm))

variable (given log) in
/-- Every cycle with a window is in the log. -/
def Finished : Prop := ∀ Z : Cycle F, Z.HasWindow (contents (rounds given log)) → Z ∈ contents log

/-- Either a new cycle with a window is found, or there is none. -/
theorem next_cases (sound : contents given ⊆ F.entries) :
    (∃ Z, next given log = some Z ∧ Z.HasWindow (contents (rounds given log)) ∧ Z ∉ contents log) ∨
      next given log = none ∧ Finished given log := by
  cases result : Search.result Sum.inr (rounds given log) (ciphers given log) with
  | some guess =>
    obtain ⟨Z, chosen, new, found⟩ := next_of_some sound result
    exact .inl ⟨Z, chosen, ⟨_, found.window⟩, new⟩
  | none =>
    refine .inr ⟨by rw [next, result, Option.map_none], fun Z ⟨start, window⟩ => ?_⟩
    -- Two consecutive entries of the window determine the cycle.
    obtain ⟨j, logged⟩ := Search.of_result_none (fun _ => rfl) result window
    obtain ⟨i, i', consecutive, hi, hi'⟩ := net.exists_pair_inWindow start
    obtain ⟨Y, (hj : log j = some Y), first⟩ := Option.map_eq_some_iff.1 (logged i hi)
    have second : Y.round i' = Z.round i' := by simpa [rounds, hj] using logged i' hi'
    exact ⟨j, Cycle.eq_of_rounds (.inl consecutive) first second ▸ hj⟩

/-! ## All the stages -/

theorem after_eq_none {n : ℕ} {j : Fin s} (h : n ≤ j) : after s F given n j = none := by
  induction n with
  | zero => rfl
  | succ n ih => exact (ite_eq_right (by omega)).trans (ih (by omega))

theorem after_succ (j : Fin s) :
    after s F given (j + 1) = Function.update (after s F given j) j (next given (after s F given j)) := by
  funext j'
  simp only [after, Function.update_apply, Fin.ext_iff]

omit [Fintype ι] [DecidableEq ι] [Coded ι] in
theorem contents_rounds_subset (h : contents log ⊆ cycles F (generated F (contents given))) :
    contents (rounds given log) ⊆ generated F (contents given) :=
  contents_rounds given log ▸ Set.union_subset subset_generated (roundsOf_subset.2 h)

/-- Only cycles of the generated set are logged. -/
theorem after_subset (sound : contents given ⊆ F.entries) (n : ℕ) :
    contents (after s F given n) ⊆ cycles F (generated F (contents given)) := by
  induction n with
  | zero => exact fun _ ⟨_, h⟩ => nomatch h
  | succ n ih =>
    rintro Z ⟨j, logged⟩
    by_cases newest : j.val = n
    · have chosen : next given (after s F given n) = some Z := (ite_eq_left newest).symm.trans logged
      obtain ⟨Y, found, window, -⟩ | ⟨found, -⟩ := next_cases (log := after s F given n) sound <;>
        cases chosen.symm.trans found
      exact saturated_generated Z (window.mono (contents_rounds_subset ih))
    · exact ih ⟨j, (ite_eq_right newest).symm.trans logged⟩

/-- Each stage logs a new cycle, until there is none. -/
theorem after_progress (sound : contents given ⊆ F.entries) {n : ℕ} (hn : n ≤ s) :
    n ≤ (contents (after s F given n)).ncard ∨ Finished given (after s F given n) := by
  have finite (log : Fin s → Option (Cycle F)) : (contents log).Finite :=
    ((Set.finite_range log).preimage (Option.some_injective _).injOn :)
  induction n with
  | zero => exact .inl (Nat.zero_le _)
  | succ n ih =>
    obtain ⟨Z, found, window, new⟩ | ⟨found, finished⟩ := next_cases (log := after s F given n) sound
    · have count := (ih (by omega)).resolve_right fun finished => new (finished Z window)
      have grows : insert Z (contents (after s F given n)) ⊆ contents (after s F given (n + 1)) := by
        refine Set.insert_subset ⟨⟨n, hn⟩, (ite_eq_left rfl).trans found⟩ fun Y ⟨j, logged⟩ => ⟨j, (ite_eq_right ?_).trans logged⟩
        exact fun same => nomatch (after_eq_none same.ge).symm.trans logged
      have more := Set.ncard_le_ncard grows (finite _)
      rw [Set.ncard_insert_of_notMem new (finite _)] at more
      exact .inl (by omega)
    · have unused : after s F given n ⟨n, hn⟩ = none := after_eq_none le_rfl
      rw [after_succ ⟨n, hn⟩, found, ← unused, Function.update_eq_self]
      exact .inr finished

/-- If there are at most `s` cycles to complete, then `s` stages complete them all. -/
theorem contents_after (sound : contents given ⊆ F.entries) (finite : (cycles F (generated F (contents given))).Finite)
    (few : (cycles F (generated F (contents given))).ncard ≤ s) :
    contents (rounds given (after s F given s)) = generated F (contents given) := by
  have inside := contents_rounds_subset (after_subset (s := s) sound s)
  have finished : Finished given (after s F given s) := by
    obtain many | finished := after_progress sound (le_refl s)
    · intro Z window
      rw [Set.eq_of_subset_of_ncard_le (after_subset sound s) (few.trans many) finite]
      exact saturated_generated Z (window.mono inside)
    · exact finished
  refine inside.antisymm (generated_subset (contents_rounds given _ ▸ Set.subset_union_left) fun Z window i => ?_)
  exact contents_rounds given _ ▸ .inr ⟨Z, finished Z window, i, rfl⟩

end QuantumIdealCipher.Closure
