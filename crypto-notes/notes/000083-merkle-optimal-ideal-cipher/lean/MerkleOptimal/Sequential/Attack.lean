import Shared.Cryptography.Ideal.Basic
import MerkleOptimal.Views.Idealized

/-!
# The sequential attack

Eve goes through the session in order. Before each step she asks heavy queries, one at a time, until there are no more,
and each of them moves her to the next threshold (Section 9). This file defines the attack and counts its queries.
-/

noncomputable section
namespace MerkleOptimal
open Finset Cryptography

variable {Q E C M K : Type} [Fintype Q] [DecidableEq Q] [Fintype E] [DecidableEq E] [Fintype C] {O : Oracle Q E}

/-! ## Reading entries -/

namespace Oracle

/-- Add to the entries `P` those of a list of queries. A query is asked only if its answer is not yet known. -/
def learn (O : Oracle Q E) : List Q → Finset E → QueryAlg Q E (Finset E)
  | [], P => .ret P
  | q :: rest, P => if q ∈ O.answered P then O.learn rest P else .ask q fun f => O.learn rest (insert f P)

/-- Add to the entries `P` those of `cl X`. -/
def learnCl (O : Oracle Q E) (X : Finset Q) (P : Finset E) : QueryAlg Q E (Finset E) := O.learn (O.cl X).toList P

variable {h : Table O.answers} {P : Finset E} {X : Finset Q}

theorem learn_spec (l : List Q) (sub : P ⊆ h.entries) : (O.learn l P).run h.entry = P ∪ l.toFinset.image h.entry ∧
    ((O.learn l P).asked h.entry).length + #P = #(P ∪ l.toFinset.image h.entry) := by
  induction l generalizing P with
  | nil => simp [learn]
  | cons q rest ih =>
    rw [learn, List.toFinset_cons, image_insert, union_insert, ← insert_union]
    split_ifs with known <;> rw [O.mem_answered_iff sub] at known
    · rw [insert_eq_of_mem known]
      exact ih sub
    · obtain ⟨run, count⟩ := ih (insert_subset (h.entry_mem q) sub)
      exact ⟨run, by rw [← count, card_insert_of_notMem known, QueryAlg.asked_ask, List.length_cons]; omega⟩

/-- Eve learns what `cl X` returns, at one query for each new entry. -/
theorem learnCl_spec (sub : P ⊆ O.read X h) : (O.learnCl X P).run h.entry = O.read X h ∧
    ((O.learnCl X P).asked h.entry).length + #P = #(O.read X h) := by
  have spec := learn_spec (O.cl X).toList (sub.trans (O.read_subset X h))
  rwa [toList_toFinset, ← read, union_eq_right.2 sub] at spec

end Oracle

/-! ## The attack -/

namespace Stepwise
variable {S : Stepwise O C M K}

/-- A query is *heavy* at the threshold `ξ` if `a(q) > ξ / Q_B` or `b(q) > ξ / Q_A`. -/
def Cell.Heavy (c : S.Cell) (ξ : ℝ) (q : Q) : Prop := ∃ i : Party, ξ / S.budget i.other < c.likelihood i q

open Classical in
/-- The first heavy query in a fixed order, if there is one. -/
def Cell.firstHeavy (c : S.Cell) (ξ : ℝ) : Option Q := univ.toList.find? (c.Heavy ξ ·)

/-- Eve's attack from time `t` on. Her threshold is `ξ`, with the thresholds `later` still to come. Her heavy queries so
far are `X`, and she knows the entries `P`. -/
def attackFrom (S : Stepwise O C M K) (transcript : List M) (ξ : ℝ) (later : List ℝ) (t : ℕ) (X : Finset Q)
    (P : Finset E) : QueryAlg Q E K :=
  let c : S.Cell := ⟨t, transcript.take t, P⟩
  match c.firstHeavy ξ, later with
  -- She asks a heavy query, and moves to the next threshold.
  | some q, ξ' :: later => (O.learnCl (insert q X) P).bind (S.attackFrom transcript ξ' later t (insert q X))
  -- If there is no next threshold, she gives up.
  | some _, [] => .ret c.guess
  -- If nothing is heavy, she lets a step pass, or makes her guess at the end.
  | none, later => if t < S.T then S.attackFrom transcript ξ later (t + 1) X P else .ret c.guess
termination_by (later.length, S.T - t)

/-- **The sequential attack.** Eve first reads `cl ∅`, which is empty except for the small tables of Section 12. -/
def attack (S : Stepwise O C M K) (ξ : ℝ) (later : List ℝ) (transcript : List M) : QueryAlg Q E K :=
  (O.learnCl ∅ ∅).bind (S.attackFrom transcript ξ later 0 ∅)

variable {c : S.Cell} {ξ ξ' : ℝ} {later : List ℝ} {X : Finset Q} {q : Q}

theorem Cell.heavy_of_firstHeavy (found : c.firstHeavy ξ = some q) : c.Heavy ξ q := by
  simpa using List.find?_some found

theorem Cell.likelihood_le (light : c.firstHeavy ξ = none) (i : Party) (q : Q) :
    c.likelihood i q ≤ ξ / S.budget i.other :=
  not_lt.1 fun lt => List.find?_eq_none.1 light q (by simp) (by simpa using ⟨i, lt⟩)

/-! ## Her number of queries -/

theorem length_asked_attackFrom (transcript : List M) (h : Table O.answers) (ξ : ℝ) (later : List ℝ) (t : ℕ)
    (X : Finset Q) : ∃ Y : Finset Q, #Y ≤ #X + later.length ∧
      ((S.attackFrom transcript ξ later t X (O.read X h)).asked h.entry).length + #(O.read X h) = #(O.read Y h) := by
  unfold attackFrom
  dsimp only
  split
  next q ξ' later _ =>
    obtain ⟨Y, few, after⟩ := length_asked_attackFrom transcript h ξ' later t (insert q X)
    obtain ⟨run, count⟩ := Oracle.learnCl_spec (O.read_mono (subset_insert q X) h)
    have := card_insert_le q X
    rw [QueryAlg.asked_bind, List.length_append, run, List.length_cons]
    exact ⟨Y, by omega, by omega⟩
  next => exact ⟨X, le_rfl, zero_add _⟩
  next =>
    split_ifs
    exacts [length_asked_attackFrom transcript h ξ _ (t + 1) X, ⟨X, Nat.le_add_right _ _, zero_add _⟩]
termination_by (later.length, S.T - t)

/-- Eve ends with at most one heavy query for each later threshold, and has asked one query for each entry she knows. -/
theorem length_asked_attack (S : Stepwise O C M K) (ξ : ℝ) (later : List ℝ) (m : List M) (h : Table O.answers) :
    ∃ X : Finset Q, #X ≤ later.length ∧ ((S.attack ξ later m).asked h.entry).length = #(O.read X h) := by
  obtain ⟨X, few, after⟩ := length_asked_attackFrom (S := S) m h ξ later 0 ∅
  obtain ⟨run, count⟩ := Oracle.learnCl_spec (empty_subset (O.read ∅ h))
  rw [card_empty] at few count
  rw [attack, QueryAlg.asked_bind, List.length_append, run]
  exact ⟨X, by omega, by omega⟩

/-! ## Her output -/

/-- What Eve outputs in the execution `e`, if she goes on from the cell `c` with the heavy queries `X`. -/
def Cell.outcome (c : S.Cell) (ξ : ℝ) (later : List ℝ) (X : Finset Q) (e : S.Execution) : K :=
  (S.attackFrom (e.messages S.T) ξ later c.time X c.known).run e.table.entry

theorem run_attack (e : S.Execution) :
    (S.attack ξ later (e.messages S.T)).run e.table.entry = (e.cell 0 ∅).outcome ξ later ∅ e := by
  rw [attack, QueryAlg.run_bind, (Oracle.learnCl_spec (empty_subset _)).1, Cell.outcome]

namespace Cell.OfEve
variable (hc : c.OfEve X) {e : S.Execution} (he : e ∈ c.executions)
include hc he

theorem take_messages : (e.messages S.T).take c.time = c.messages :=
  (e.take_messages hc.time_le).trans (c.mem_executions.1 he).1

theorem outcome_of_heavy (found : c.firstHeavy ξ = some q) :
    c.outcome ξ (ξ' :: later) X e = (e.cell c.time (insert q X)).outcome ξ' later (insert q X) e := by
  have learnt := Oracle.learnCl_spec ((hc.read_eq he).ge.trans (O.read_mono (subset_insert q X) _))
  rw [outcome, attackFrom.eq_def]
  simp only [hc.take_messages he, found, QueryAlg.run_bind, learnt.1, outcome]

theorem outcome_of_light (lt : c.time < S.T) (light : c.firstHeavy ξ = none) :
    c.outcome ξ later X e = (e.cell (c.time + 1) X).outcome ξ later X e := by
  rw [outcome, attackFrom.eq_def]
  simp only [hc.take_messages he, light, ite_eq_left lt, outcome, hc.read_eq he]

theorem outcome_final (final : c.time = S.T) (light : c.firstHeavy ξ = none) : c.outcome ξ later X e = c.guess := by
  rw [outcome, attackFrom.eq_def]
  simp only [hc.take_messages he, light, ite_eq_right final.not_lt, QueryAlg.run_ret]

end Cell.OfEve
end Stepwise
end MerkleOptimal
