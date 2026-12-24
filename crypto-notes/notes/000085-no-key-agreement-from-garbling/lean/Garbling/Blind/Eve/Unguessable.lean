import Garbling.Common.Guessing

/-!
# Nobody evaluates a circuit before it has been garbled

This bounds the event (Guess) for any algorithm with few queries, such as the two parties followed by Eve. As long as
the event has not occurred, the oracle can be imitated by reading only the entries that the algorithm touches. So the
other garblings are still fresh, and the next query is unlikely to match one.

The paper bounds (Guess) only inside the process that Eve simulates. We need it for Eve herself, because our analysis of
her does not look inside that process.
-/

noncomputable section
namespace Garbling.Blind.Eve
open Cryptography Classical

/-- The hidden queries of a query, when circuits do not evaluate. -/
def hidden (F : Format) (H : Table) : Query → Finset Query
  | .eval e => (first (e.ValidFor H)).elim ∅ fun z => ((F.start z e).asked H).toFinset
  | _ => ∅

/-- Somewhere in the list `l`, a large garbled pair is evaluated that is valid for a circuit whose garbling is not in
`D` and has not been asked before, directly or as a hidden query. -/
def Guesses (F : Format) (x : ℕ) (H : Table) (D : Finset Query) (l : List EveQuery) : Prop :=
  ∃ before e z, before ++ [.ask (.eval e)] <+: l ∧ e.shape.Large x ∧ e.ValidFor H z ∧ .garble z ∉ D ∧
    ∀ q, .ask q ∈ before → .garble z ∉ insert q (hidden F H q)

/-- To answer the query, the oracle looks for a circuit for which `e` is valid. -/
def About : EveQuery → GarbledPair → Prop
  | .ask q, e => q = .eval e
  | .reveal e' _, e => e' = e

variable {α : Type} {F : Format} {x k : ℕ} {mode : Mode} {s : Finset Query}

/-- One who knows that the table agrees with `G` on `D` can answer any query that is not a guess, and needs to read only
that query and its hidden queries. -/
theorem exists_imitation (free : F.EvaluationFree) (D : Finset Query) (G : Table) (Q : EveQuery) :
    ∃ B : QueryAlg Query Answer Answer, ∀ H : Table, (∀ q ∈ D, H q = G q) →
      (∀ e z, About Q e → e.ValidFor H z → .garble z ∈ D) →
        B.run H = eveOracle F H Q ∧ ∀ p ∈ B.asked H, ∃ q, Q = .ask q ∧ p ∈ insert q (hidden F H q) := by
  have known {H : Table} (agree : ∀ q ∈ D, H q = G q) (e : GarbledPair) {z} (h : .garble z ∈ D) :
      e.ValidFor H z ↔ e.ValidFor G z := by unfold GarbledPair.ValidFor; rw [agree _ h]
  rcases Q with q | ⟨e, e'⟩
  · by_cases plain : q.IsPlain
    · exact ⟨.query q, fun H _ _ => ⟨(oracle_plain plain).symm, by simp⟩⟩
    -- For an evaluation, look for the circuit among the known garblings, and run it.
    obtain ⟨e, rfl⟩ : ∃ e, q = .eval e := by simpa [Query.IsPlain] using plain
    refine ⟨.ask (.eval e) fun r => (first fun z => .garble z ∈ D ∧ e.ValidFor G z).elim (.ret r)
      fun z => (F.start z e).map .word, fun H agree honest => ?_⟩
    rw [← first_congr (P := e.ValidFor H) fun z =>
      ⟨fun h => ⟨honest e z rfl h, (known agree e (honest e z rfl h)).1 h⟩, fun h => (known agree e h.1).2 h.2⟩]
    cases h : first (e.ValidFor H) with
    | none => simp [eveOracle, oracle_eval, h]
    | some z =>
      have : (F.start z e).run (oracle F H) = (F.start z e).run H :=
        QueryAlg.run_congr fun q hq => oracle_plain (free.isPlain hq)
      exact ⟨by simp [eveOracle, oracle_eval, h, this], fun p hp => ⟨_, rfl, by simpa [hidden, h] using hp⟩⟩
  · -- For `Reveal` there is nothing more to read.
    refine ⟨.ret ((first fun z => .garble z ∈ D ∧ e ≠ e' ∧ e.ValidFor G z ∧ e'.ValidFor G z).elim .error .circuit),
      fun H agree honest => ⟨congrArg (Option.elim · _ _) (first_congr fun z => ⟨fun h => ?_, fun h => ?_⟩), by simp⟩⟩
    · simpa only [known agree _ h.1] using h.2
    · have mem := honest e z rfl h.2.1
      exact ⟨mem, by simpa only [known agree _ mem] using h⟩

/-- One fixed query is unlikely to be about a large garbled pair that is valid. -/
theorem pr_about_le (pos : 0 < x) (Q : EveQuery) :
    ((tableOn mode s).pr fun H => ∃ e, About Q e ∧ e.shape.Large x ∧ ∃ z, e.ValidFor H z) ≤ 1 / (x : ℝ) ^ 18 := by
  by_cases h : ∃ e, About Q e
  · obtain ⟨e, he⟩ := h
    refine (Law.pr_mono _ fun H ⟨e', he', h⟩ => ?_).trans (pr_valid_le pos e)
    have : e' = e := by cases Q <;> simp_all [About]
    exact this ▸ h
  · exact (Law.pr_eq_zero _ fun H ⟨e, he, _⟩ => h ⟨e, he⟩).le.trans (by positivity)

/-- The bound on guessing, given the entries `D` that have been read so far. -/
theorem pr_guesses_given_le (free : F.EvaluationFree) (pos : 0 < x) {A : QueryAlg EveQuery Answer α} (few : A.AtMost k)
    {D : Finset Query} (small : smallQueries x ⊆ D) (G : Table) :
    ((tableOn mode s).pr fun H => Guesses F x (D.piecewise G H) D (A.asked (eveOracle F (D.piecewise G H)))) ≤
      k / (x : ℝ) ^ 18 := by
  induction A generalizing k D G with
  | ret a => exact (Law.pr_eq_zero _ fun H ⟨_, _, _, h, _⟩ => by simp at h).le.trans (by positivity)
  | ask Q next ih =>
    obtain _ | k := k
    · exact few.elim
    -- Answer the first query by imitation, and add what that reads to `D`. A later guess is then unlikely.
    obtain ⟨B, imitates⟩ := exists_imitation free D G Q
    let read (H : Table) := (B.asked (D.piecewise G H)).toFinset
    let later (out : Answer × Finset Query) (H : Table) :=
      Guesses F x (D.piecewise G H) (D ∪ out.2) ((next out.1).asked (eveOracle F (D.piecewise G H)))
    have reads : Reads (fun H => (B.run (D.piecewise G H), read H)) read := fun H H' agree => by
      have := reads_run B (D.piecewise G H) (D.piecewise G H') fun q hq => by simp only [Finset.piecewise, agree q hq]
      exact ⟨Prod.ext this.1 this.2, this.2⟩
    have rest : ((tableOn mode s).pr fun H => later (B.run (D.piecewise G H), read H) H) ≤ k / (x : ℝ) ^ 18 := by
      have fresh := reads.ex_resample (mode := mode) (s := s) fun out H => if later out H then 1 else 0
      simp only [← Law.pr_eq] at fresh
      refine fresh.ge.trans (Law.ex_le_const _ fun H => ?_)
      have assoc (H' : Table) :
          D.piecewise G ((read H).piecewise H H') = (D ∪ read H).piecewise (D.piecewise G H) H' := by
        funext q; by_cases q ∈ D <;> simp [Finset.piecewise, *]
      simp only [later, assoc]
      exact ih _ (few _) (small.trans Finset.subset_union_left) _
    -- The imitation is right unless the first query is itself a guess.
    rw [Nat.cast_succ, add_div]
    refine (Law.pr_le_add _ fun H => ?_).trans (add_le_add rest (pr_about_le pos Q))
    rintro ⟨before, e, z, pre, large, valid, new, untouched⟩
    refine or_iff_not_imp_right.2 fun lucky => ?_
    have honest (e z) (about : About Q e) (valid : e.ValidFor (D.piecewise G H) z) : .garble z ∈ D := by
      by_contra new
      exact lucky ⟨e, about, by_contra fun h => new (small (mem_smallQueries.2 ⟨z, rfl, valid.shape_eq ▸ h⟩)), z,
        by simpa only [GarbledPair.ValidFor, Finset.piecewise, ite_eq_right new] using valid⟩
    obtain ⟨run, asked⟩ := imitates (D.piecewise G H) (fun q hq => ite_eq_left hq) honest
    rcases before with _ | ⟨Q', before⟩ <;> obtain ⟨rfl, pre⟩ := List.cons_prefix_cons.1 pre
    · exact (new (honest e z rfl valid)).elim
    refine ⟨before, e, z, by simp only [run]; exact pre, large, valid, fun mem => ?_,
      fun q hq => untouched q (.tail _ hq)⟩
    obtain ⟨q, rfl, hq⟩ := asked _ (List.mem_toFinset.1 ((Finset.mem_union.1 mem).resolve_left new))
    exact untouched q (.head _) hq

/-- An algorithm with `k` queries guesses a garbled circuit with probability at most `k / x¹⁸`. -/
theorem pr_guesses_le (free : F.EvaluationFree) (pos : 0 < x) {A : QueryAlg EveQuery Answer α} (few : A.AtMost k) :
    ((tableOn mode s).pr fun H => Guesses F x H ∅ (A.asked (eveOracle F H))) ≤ k / (x : ℝ) ^ 18 := by
  have fresh := ex_swap_piecewise (mode := mode) (s := s) (smallQueries x) fun H _ =>
    if Guesses F x H ∅ (A.asked (eveOracle F H)) then 1 else 0
  simp only [Law.ex_const] at fresh
  simp only [← Law.pr_eq] at fresh
  refine fresh.ge.trans (Law.ex_le_const _ fun G =>
    (Law.pr_mono _ ?_).trans (pr_guesses_given_le free pos few (Finset.Subset.refl _) G))
  rintro H ⟨before, e, z, pre, large, valid, -, untouched⟩
  exact ⟨before, e, z, pre, large, valid, by simpa [mem_smallQueries] using valid.shape_eq ▸ large, untouched⟩

end Garbling.Blind.Eve
