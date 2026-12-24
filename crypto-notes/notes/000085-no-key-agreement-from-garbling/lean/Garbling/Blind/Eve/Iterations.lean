import Garbling.Blind.Eve.Serving

/-!
# An iteration that finds no new input is served correctly (Lemma A.26)

When Eve leaves a value to the oracle, the circuit reads the true table and not her overwritten copy. Call an iteration
*exceptional* if it has the oracle run a circuit that it has not run for her before. In any other iteration, all hidden
queries were already made in earlier ones. So they belong to a small set that does not depend on the present coins, and
harmless requests leave such a set alone.
-/

noncomputable section
namespace Garbling.Blind.Eve
open Cryptography Classical

variable {α : Type} {σ : Setting} {H : Table} {l : List EveQuery} {b c : ℕ} {K : Finset Query}

/-- A harmless request gets the right answer, if the hidden queries that serve it are in `K`. -/
theorem run_serve (free : CollisionFree σ.x H) (h : HasSmall σ l) {r : Request} (harmless : r.Harmless σ.n H K)
    (inside : ∀ e, .ask (.eval e) ∈ (serve σ (notesOf σ H l) r).asked (eveOracle σ.F H) → hidden σ.F H (.eval e) ⊆ K) :
    (serve σ (notesOf σ H l) r).run (eveOracle σ.F H) = r.answer σ.F H := by
  cases r with
  | ask q => rw [serve, ite_eq_left ⟨harmless.1, harmless.2⟩]; exact oracle_plain harmless.1
  | reveal e e' => rw [serve, ite_eq_left ⟨harmless.1, harmless.2⟩]; rfl
  | value e P =>
    rw [serve, ite_eq_left harmless.1] at inside ⊢
    obtain ⟨B, run, asked, ⟨z, hz, rfl⟩ | ⟨-, rfl⟩⟩ := serveValue_cases free h e P
    · rw [run, run_runHerself, Request.answer, hz]; rfl
    -- The oracle runs the circuit, which reads only entries that `P` does not change.
    have inside := inside e (by simp [asked])
    rw [run, QueryAlg.run_query, eveOracle, oracle_eval, Request.answer]
    cases hz : first (e.ValidFor H) with
    | none => rfl
    | some z =>
      rw [hidden, hz] at inside
      exact congrArg Answer.word <| (QueryAlg.run_congr fun q hq => oracle_plain (σ.free.isPlain hq)).trans
        (QueryAlg.run_congr fun q hq => harmless.2 q (inside (List.mem_toFinset.2 hq)) (σ.free.isPlain hq)).symm

/-- The same for all the requests of an iteration. -/
theorem run_play (free : CollisionFree σ.x H) (h : HasSmall σ l) {A : QueryAlg Request Answer α}
    (harmless : ∀ r ∈ A.asked (Request.answer σ.F H), r.Harmless σ.n H K)
    (inside : ∀ e, .ask (.eval e) ∈ (play σ A (notesOf σ H l)).asked (eveOracle σ.F H) → hidden σ.F H (.eval e) ⊆ K) :
    (play σ A (notesOf σ H l)).run (eveOracle σ.F H) = A.run (Request.answer σ.F H) := by
  induction A generalizing l with
  | ret a => rfl
  | ask r k ih =>
    simp only [play, QueryAlg.asked_bind, QueryAlg.run_bind, QueryAlg.asked_withTrace, QueryAlg.run_withTrace,
      trace_eq_notesOf, notesOf_append, List.mem_append] at inside ⊢
    rw [run_serve free h (harmless r (.head _)) fun e mem => inside e (.inl mem)] at inside ⊢
    exact ih _ (fun z small => List.mem_append_left _ (h z small)) (fun r mem => harmless r (.tail _ mem))
      fun e mem => inside e (.inr mem)

variable [Inhabited α] {A : QueryAlg Request Answer α} {earlier : List (QueryAlg Request Answer α)}

variable (σ H) in
/-- Eve's queries in the given iterations. -/
def queries (As : List (QueryAlg Request Answer α)) : List EveQuery := (iterate σ As).asked (eveOracle σ.F H)

theorem queries_cons : queries σ H (A :: earlier) =
    queries σ H earlier ++ (play σ A (notesOf σ H (queries σ H earlier))).asked (eveOracle σ.F H) := by
  simp only [queries, iterate, QueryAlg.asked_bind, QueryAlg.asked_withTrace, QueryAlg.run_withTrace, trace_eq_notesOf]

variable (pos : 0 < σ.Λ) (free : CollisionFree σ.x H) (cheap : ∀ A ∈ earlier, A.CostsAtMost (Request.price σ.Λ) c)
include pos free cheap

/-- Through all her iterations, Eve stays careful and keeps to the prices. -/
theorem served_queries : Served σ H (queries σ H earlier) (earlier.length * c) := by
  induction earlier with
  | nil =>
    rw [queries, iterate, QueryAlg.asked_map, asked_askAll]
    have plain (e) : .ask (.eval e) ∉ (smallQueries σ.x).toList.map EveQuery.ask := by simp [mem_smallQueries]
    refine ⟨fun z hz => by simpa [mem_smallQueries] using hz, Careful.nil.append plain, fun e mem => (plain e mem).elim,
      by simp [evaluated_eq_nil plain], le_trans (le_of_eq ?_) (Nat.le_add_right _ _)⟩
    rw [List.map_map, Finset.sum_map_toList]; rfl
  | cons A earlier ih =>
    rw [queries_cons, List.length_cons, Nat.succ_mul]
    exact (ih fun A mem => cheap A (.tail _ mem)).iteration pos free (cheap A (.head _))

/-- **Lemma A.26.** The last iteration has the right result, if it is not exceptional and its requests leave the closure
of the earlier ones alone. -/
theorem run_iterate {real : List Query}
    (harmless : ∀ r ∈ A.asked (Request.answer σ.F H), r.Harmless σ.n H (closure σ.F H real (queries σ H earlier)))
    (ordinary : hits H (queries σ H (A :: earlier)) ⊆ hits H (queries σ H earlier)) :
    (iterate σ (A :: earlier)).run (eveOracle σ.F H) = A.run (Request.answer σ.F H) := by
  simp only [iterate, QueryAlg.run_bind, QueryAlg.run_withTrace, trace_eq_notesOf]
  refine run_play free (served_queries pos free cheap).small harmless fun e mem =>
    (hidden_subset_closure ?_).trans (closure_mono ordinary)
  rw [queries_cons]
  exact List.mem_append_right _ mem

end Garbling.Blind.Eve
