import Garbling.Blind.Entries
import Garbling.Common.Tables

/-!
# Learning heavy queries

This is the count "Eve asks few queries" of Section 2.1, in the form that (P2) needs. A set `D i H` of at most `m`
queries depends on a sample `i` from `ν`, and on the table `H` in any way. Ask, up to `N` times, a query that the set
contains with probability above `ε` given the answers so far. Then no such query is left, except with probability
`m / (N ε)`.
-/

noncomputable section
namespace Garbling.Blind
open Cryptography Classical

variable (σ : Setting) {ι : Type} (ν : Law ι) (D : ι → Table → Finset Query) (ε : ℝ)

/-- A query that is heavy given the entries `P`. -/
def heavyQuery (P : Entries) : Option Query :=
  first fun q => q ∉ P ∧ ε < σ.table.ex fun H => ν.pr (q ∈ D · (P.overlay H))

/-- Starting from the entries `P`, ask up to `N` heavy queries, and return all the entries. -/
def learnHeavy : ℕ → Entries → QueryAlg Query Answer Entries
  | 0, P => .ret P
  | N + 1, P => (heavyQuery σ ν D ε P).elim (.ret P) fun q => .ask q fun r => learnHeavy N (P.insert q r)

variable {σ ν D ε}

theorem length_asked_learnHeavy (N : ℕ) (P : Entries) (H : Table) :
    ((learnHeavy σ ν D ε N P).asked H).length ≤ N := by
  induction N generalizing P with
  | zero => simp [learnHeavy]
  | succ N ih => cases h : heavyQuery σ ν D ε P <;> simp [learnHeavy, h, ih]

theorem run_learnHeavy (N : ℕ) (P : Entries) (H : Table) :
    (learnHeavy σ ν D ε N P).run H = P ∪ .of H ((learnHeavy σ ν D ε N P).asked H).toFinset := by
  induction N generalizing P with
  | zero => simp [learnHeavy]
  | succ N ih =>
    cases h : heavyQuery σ ν D ε P with
    | none => simp [learnHeavy, h]
    | some q =>
      have new := Finmap.lookup_eq_none.2 (of_first_eq_some h).1
      simp only [learnHeavy, h, Option.elim, QueryAlg.run_ask, QueryAlg.asked_ask, ih]
      refine Finmap.ext_lookup fun q' => ?_
      rcases eq_or_ne q' q with rfl | ne
      · simp [Entries.lookup_union, Entries.lookup_of, new]
      · simp [Entries.lookup_union, Entries.lookup_of, ne]

/-- Only possible members of the set are asked. -/
theorem of_asked_learnHeavy (nonneg : 0 ≤ ε) {N : ℕ} {P : Entries} {H : Table} {q : Query}
    (asked : q ∈ (learnHeavy σ ν D ε N P).asked H) : ∃ i T, q ∈ D i T := by
  induction N generalizing P with
  | zero => simp [learnHeavy] at asked
  | succ N ih =>
    cases h : heavyQuery σ ν D ε P with
    | none => simp [learnHeavy, h] at asked
    | some q' =>
      simp only [learnHeavy, h, Option.elim, QueryAlg.asked_ask, List.mem_cons] at asked
      refine asked.elim (fun eq => by_contra fun never => ?_) ih
      have heavy := (of_first_eq_some h).2
      simp only [not_exists] at never
      simp only [← eq, never, Law.pr_false, Law.ex_const] at heavy
      linarith

/-- Asking a new query draws its entry and leaves the others fresh. -/
theorem ex_overlay_insert {P : Entries} {q : Query} (new : q ∉ P) (φ : Answer → Table → ℝ) :
    (σ.table.ex fun H => φ (P.overlay H q) (P.overlay H)) =
      σ.table.ex fun H => σ.table.ex fun H' => φ (H q) (Entries.overlay (P.insert q (H q)) H') := by
  have reads : Reads (fun H : Table => H q) fun _ => {q} := fun _ _ same => ⟨same q (by simp), rfl⟩
  have single (H H' : Table) : Entries.overlay (P.insert q (H q)) H' = P.overlay (Finset.piecewise {q} H H') := by
    funext q'
    rcases eq_or_ne q' q with rfl | ne
    · simp [Entries.overlay, Finmap.lookup_eq_none.2 new]
    · simp [Entries.overlay, ne]
  simp only [Entries.overlay_of_notMem new, single]
  exact (reads.ex_resample fun r H => φ r (P.overlay H)).symm

variable (ν D) in
/-- The expected number of queries of `K` that are in the set, if the table is `T`. -/
def membersAmong (K : Finset Query) (T : Table) : ℝ := ∑ q ∈ K, ν.pr (q ∈ D · T)

variable {m : ℕ} (few : ∀ i ∈ ν.support, ∀ H, (D i H).card ≤ m)
include few

theorem membersAmong_le (K : Finset Query) (T : Table) : membersAmong ν D K T ≤ m := by
  simp only [membersAmong, ← Law.ex_card_filter]
  exact Law.ex_le_const_support _ fun i mem =>
    Nat.cast_le.2 ((Finset.card_le_card fun q hq => (Finset.mem_filter.1 hq).2).trans (few i mem T))

/-- Each heavy query adds `ε` to the expected number of members that have been asked, and this number stays below `m`.
If a heavy query is left at the end, then `N` have been asked. -/
theorem ex_learnHeavy_le (nonneg : 0 ≤ ε) (N : ℕ) (P : Entries) :
    (σ.table.ex fun H =>
      N * ε * (if heavyQuery σ ν D ε ((learnHeavy σ ν D ε N P).run (P.overlay H)) ≠ none then 1 else 0) +
        membersAmong ν D P.keys (P.overlay H)) ≤ m := by
  induction N generalizing P with
  | zero =>
    exact Law.ex_le_const _ fun H => by simpa only [Nat.cast_zero, zero_mul, zero_add] using membersAmong_le few _ _
  | succ N ih =>
    cases h : heavyQuery σ ν D ε P with
    | none => exact Law.ex_le_const _ fun H => by simpa [learnHeavy, h] using membersAmong_le few _ _
    | some q =>
      obtain ⟨new, heavy⟩ := of_first_eq_some h
      have later := (ex_overlay_insert (σ := σ) new fun r T =>
        N * ε * (if heavyQuery σ ν D ε ((learnHeavy σ ν D ε N (P.insert q r)).run T) ≠ none then 1 else 0) +
          membersAmong ν D (P.insert q r).keys T).le.trans (Law.ex_le_const _ fun H => ih (P.insert q (H q)))
      have more r T : membersAmong ν D (P.insert q r).keys T = ν.pr (q ∈ D · T) + membersAmong ν D P.keys T := by
        rw [show (P.insert q r).keys = insert q P.keys by ext; simp]
        exact Finset.sum_insert new
      simp only [more, Law.ex_add, Law.ex_const_mul, ← Law.pr_eq] at later
      simp only [Law.ex_add, Law.ex_const_mul, ← Law.pr_eq]
      simp only [learnHeavy, h, Option.elim, QueryAlg.run_ask, Nat.cast_succ, add_mul, one_mul]
      refine le_trans ?_ later
      rw [add_assoc]; gcongr
      exact (mul_le_of_le_one_right nonneg (Law.pr_le_one _ _)).trans heavy.le

/-- After `N` queries, a heavy one is left with probability at most `m / (N ε)`. -/
theorem pr_heavy_left (nonneg : 0 ≤ ε) (N : ℕ) :
    N * ε * (σ.table.pr fun H => heavyQuery σ ν D ε ((learnHeavy σ ν D ε N ∅).run H) ≠ none) ≤ m := by
  rw [Law.pr_eq, ← Law.ex_const_mul]
  exact (Law.ex_mono _ fun H => (add_zero _).ge).trans (ex_learnHeavy_le few nonneg N ∅)

end Garbling.Blind
