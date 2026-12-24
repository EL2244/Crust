import MappingClasses.Words.Programs
import MappingClasses.Words.Runs

/-!
# From a program for a word to a program for its runs

Given a program for a word, we compute one for the sequence of its runs, each run being a letter of a new alphabet. The
method is that of Jeż's recompression. Each register is made to hold the inner runs of its former word. The runs that
form where two symbols of a phrase meet are written into the phrase as letters. No register is added, and a rule gains
at most two letters for each register in it, so that over many rounds the program grows only linearly.
-/

noncomputable section

namespace MappingClasses

open Complexity

namespace StraightLine

variable {α : Type*} {e : α → Tree} {ι β γ : Type}

/-- The registers that occur in a phrase. -/
def registers (r : Phrase ι β) : List ι := r.filterMap Sum.getLeft?

@[simp] theorem registers_append (r s : Phrase ι β) : registers (r ++ s) = registers r ++ registers s :=
  List.filterMap_append

@[simp] theorem registers_map_inl (l : List ι) : registers (l.map .inl : Phrase ι β) = l := by
  induction l <;> simp_all [registers]

@[simp] theorem registers_map_inr (l : List β) : registers (l.map .inr : Phrase ι β) = [] := by
  simp [registers]

theorem mem_registers {r : Phrase ι β} {i : ι} : i ∈ registers r ↔ .inl i ∈ r := by
  simp [registers]

variable [DecidableEq ι] [DecidableEq β] (t : List β)

/-- The outer runs of the word of a program. -/
def outerRuns (P : Program ι β) : List Run := outer (runs t (word P))

/-- The inner runs of a phrase that form where its first symbol meets the rest. -/
def seam (R : Rules ι β) (r : Phrase ι β) : List Run :=
  inner (join (outerRuns t (R, r.take 1)) (outerRuns t (R, r.tail)))

/-- A phrase for the inner runs of the phrase `r`. -/
def innerPhrase (R : Rules ι β) (r : Phrase ι β) : Phrase ι Run :=
  r.tails.flatMap fun s => (registers (s.take 1)).map .inl ++ (seam t R s).map .inr

/-- Rules that put in each register the inner runs of what it held. -/
def innerRules (R : Rules ι β) : Rules ι Run :=
  R.tails.filterMap fun S => S.head?.map fun rule => (rule.1, innerPhrase t S.tail rule.2)

/-- A program for the runs. -/
def runsProgram (P : Program ι β) : Program ι Run :=
  (innerRules t P.1, ((outerRuns t P).take 1).map .inr ++ innerPhrase t P.1 P.2 ++ (outerRuns t P).tail.map .inr)

theorem innerPhrase_cons (R : Rules ι β) (s : ι ⊕ β) (r : Phrase ι β) :
    innerPhrase t R (s :: r) = (registers [s]).map .inl ++ (seam t R (s :: r)).map .inr ++ innerPhrase t R r := by
  simp [innerPhrase]

theorem innerRules_cons (rule : ι × Phrase ι β) (R : Rules ι β) :
    innerRules t (rule :: R) = (rule.1, innerPhrase t R rule.2) :: innerRules t R := by
  simp [innerRules]

theorem inner_runs_word_cons (R : Rules ι β) (s : ι ⊕ β) (r : Phrase ι β) : inner (runs t (word (R, s :: r))) =
    inner (runs t (word (R, [s]))) ++ seam t R (s :: r) ++ inner (runs t (word (R, r))) := by
  rw [word_cons, runs_append]
  exact (outer_join_and_inner_join ..).2

/-- The new program spells the runs. -/
theorem word_runsProgram (P : Program ι β) : word (runsProgram t P) = runs t (word P) := by
  have phrase (R : Rules ι β) (r) :
      spell (fun i => inner (runs t (contents R i))) (innerPhrase t R r) = inner (runs t (word (R, r))) := by
    induction r with
    | nil => rfl
    | cons s r ih =>
      rw [innerPhrase_cons, inner_runs_word_cons, spell_append, spell_append, spell_map_inr, ih]
      cases s; exacts [by simp [registers, word], rfl]
  have rules (R : Rules ι β) : contents (innerRules t R) = fun i => inner (runs t (contents R i)) := by
    induction R with
    | nil => rfl
    | cons rule R ih => funext i; simp only [innerRules_cons, contents, ih, phrase]; split_ifs <;> rfl
  rw [← outer_inner (runs t (word P))]
  simp only [word, runsProgram, outerRuns, rules, spell_append, spell_map_inr, phrase]

/-! ## The size of the new program -/

/-- The symbols `S'` have the same registers as `S`, and at most two more letters for each of them, besides `k` others.
The new letters are runs within the bounds `N` and `n`. -/
structure Grows (N n k : ℕ) (S : Phrase ι β) (S' : Phrase ι Run) : Prop where
  registers_eq : registers S' = registers S
  length_le : S'.length ≤ S.length + 2 * (registers S).length + k
  within : ∀ r : Run, .inr r ∈ S' → r.Within N n

omit [DecidableEq ι] [DecidableEq β] in
theorem Grows.append {N n : ℕ} {S U : Phrase ι β} {S' U' : Phrase ι Run} (h : Grows N n 0 S S')
    (h' : Grows N n 0 U U') : Grows N n 0 (S ++ U) (S' ++ U') :=
  ⟨by simp [h.1, h'.1], by have := h.2; have := h'.2; simp; omega,
    fun r hr => (List.mem_append.1 hr).elim (h.3 r) (h'.3 r)⟩

theorem grows_innerPhrase {n : ℕ} (R : Rules ι β) (r : Phrase ι β) (short : (word (R, r)).length ≤ n) :
    Grows t.length n 0 r (innerPhrase t R r) := by
  induction r with
  | nil => exact ⟨rfl, le_rfl, fun _ h => nomatch h⟩
  | cons s r ih =>
    rw [innerPhrase_cons]
    refine Grows.append (S := [s]) ⟨by simp, ?_, fun ρ h => within_of_mem_runs (inner_subset _ ?_) short⟩
      (ih (le_trans (by simp [word]) short))
    · have := length_join_le (outerRuns t (R, [s])) (outerRuns t (R, r))
      have one (x) : (runs t (word (R, [.inr x]))).length = 1 := rfl
      cases s <;> simp [seam, inner, registers, outerRuns, length_outer, one] at this ⊢ <;> omega
    · rw [inner_runs_word_cons]
      exact List.mem_append_left _ (List.mem_append_right _ (by simpa using h))

/-- The new program is not much longer than the old one. -/
theorem grows_runsProgram (P : Program ι β) :
    Grows t.length (2 ^ (symbols P).length) 2 (symbols P) (symbols (runsProgram t P)) := by
  have rules (R : Rules ι β) (r) (le : (symbols (R, r)).length ≤ (symbols P).length) :
      Grows t.length (2 ^ (symbols P).length) 0 (symbols (R, r)) (symbols (innerRules t R, innerPhrase t R r)) := by
    induction R generalizing r <;>
      have phrase := grows_innerPhrase t _ r ((length_word_le _).trans (Nat.pow_le_pow_right Nat.two_pos le))
    case nil => simpa [symbols, innerRules, List.filterMap_cons] using phrase
    case cons rule R ih =>
      rw [symbols_cons] at le ⊢
      rw [innerRules_cons, symbols_cons]
      exact phrase.append <| .append (S := [_]) (S' := [_]) ⟨rfl, by simp, by simp⟩ (ih _ (by simp at le; omega))
  obtain ⟨same, few, within⟩ := rules P.1 P.2 le_rfl
  have two := length_outer (runs t (word P))
  refine ⟨by simpa only [symbols, runsProgram, registers_append, registers_map_inr, List.nil_append, List.append_nil]
    using same, by simp [symbols, runsProgram, outerRuns] at few ⊢; omega, fun r h => ?_⟩
  by_cases hr : r ∈ outerRuns t P
  · exact within_of_mem_runs (outer_subset _ hr) (length_word_le P)
  · refine within r ?_
    simpa [symbols, runsProgram, -List.map_take, -List.map_tail, mt List.mem_of_mem_take hr, mt List.mem_of_mem_tail hr]
      using h

/-! ## Time -/

@[ptime] theorem ptime_tails [Coded γ] {l : α → List γ} (hl : PTime e l) : PTime e fun a => (l a).tails :=
  .congr (f := fun a => (List.range ((l a).length + 1)).map ((l a).drop ·)) (by polytime) fun _ =>
    List.ext_getElem (by simp) (by simp)

theorem smallIf_within {N n : α → ℕ} (hN : PBound e N) (hn : BTime e n) : SmallIf e fun a => Run.Within (N a) (n a) :=
  (SmallIf.le hN).prod ((SmallIf.le hN).prod (.list hN (.le_binary hn)))

variable [Coded ι] [Coded β] {t : α → List β} {P : α → Program ι β}

theorem ptime_outerRuns (ht : PTime e t) (hP : PTime e P) : PTime e fun a => outerRuns (t a) (P a) :=
  ptime_fold (fun a u => outer (runs (t a) u)) (fun _ x y => outer (join x y))
    (fun a u v _ => by rw [runs_append, ← (outer_join_and_inner_join ..).1])
    (.list (.const 2) (smallIf_within (n := fun a => 2 ^ (symbols (P a)).length) ht.length.pbound (by polytime)))
    (fun a u h => ⟨by simp [length_outer], fun r hr =>
      within_of_mem_runs (outer_subset _ hr) (h.length_le.trans (length_word_le _))⟩) hP (.const [])
    (.congr (f := fun p => [describe (t p.1).length [(t p.1).idxOf p.2]]) (by polytime) fun _ => rfl) (by polytime)

attribute [local ptime] ptime_outerRuns in
/-- The new program can be computed in polynomial time. -/
theorem ptime_runsProgram (ht : PTime e t) (hP : PTime e P) : PTime e fun a => runsProgram (t a) (P a) := by
  polytime

end StraightLine

end MappingClasses
