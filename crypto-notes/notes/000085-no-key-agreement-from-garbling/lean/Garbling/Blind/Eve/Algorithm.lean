import Garbling.Blind.Requests
import Garbling.Blind.Eve.Closure
import Shared.Cryptography.Ideal.Simulation

/-!
# How Eve serves the requests (Appendix A.6.1)

Only a request for a value needs thought. Eve first tries `Reveal` on the garbled pair and each one that she has
evaluated before. If that shows her the circuit, or if she has garbled it, then she runs it herself. Otherwise she asks
the oracle, and hopes that the run avoids the entries that she has overwritten. She goes through the whole attack many
times, and keeps her notes from one iteration to the next.
-/

noncomputable section
namespace Garbling.Blind.Eve
open Cryptography Classical

/-- Eve's memory: all her queries so far, with their answers. -/
abbrev Notes : Type := List (EveQuery × Answer)

variable {α : Type} (σ : Setting)

/-- Run the circuit `z`, taking answers from `P` or else from the oracle. -/
def runHerself (z : LabeledCircuit) (e : GarbledPair) (P : Entries) : QueryAlg EveQuery Answer Answer :=
  ((σ.F.start z e).subst fun q => (P.lookup q).elim (.query (.ask q)) .ret).map .word

/-- The paper's rule for programming `Eval(e)`, when the published entries are `P`. -/
def serveValue (notes : Notes) (e : GarbledPair) (P : Entries) : QueryAlg EveQuery Answer Answer :=
  (askAll (fun _ => .error) ((evaluated (notes.map Prod.fst)).map (.reveal e))).bind fun revealed =>
    let knows z := (∃ r, (.ask (.garble z), r) ∈ notes ∧ e.Matches z r) ∨ ∃ e', revealed (.reveal e e') = .circuit z
    (first knows).elim (.query (.ask (.eval e))) fun z => runHerself σ z e P

/-- Serve one request. A request that is too long is not worth asking. -/
def serve (notes : Notes) : Request → QueryAlg EveQuery Answer Answer
  | .ask q => if q.IsPlain ∧ q.length ≤ σ.n then .query (.ask q) else .ret .error
  | .reveal e e' =>
    if (Query.eval e).length ≤ σ.n ∧ (Query.eval e').length ≤ σ.n then .query (.reveal e e') else .ret .error
  | .value e P => if (Query.eval e).length ≤ σ.n then serveValue σ notes e P else .ret .error

/-- One iteration: run an algorithm and serve its requests. -/
def play : QueryAlg Request Answer α → Notes → QueryAlg EveQuery Answer α
  | .ret a, _ => .ret a
  | .ask r k, notes => (serve σ notes r).withTrace.bind fun out => play (k out.1) (notes ++ out.2)

/-- Ask the small garblings, then perform the iterations, from the end of the list to its head. The output is that of
the last iteration. -/
def iterate [Inhabited α] : List (QueryAlg Request Answer α) → QueryAlg EveQuery Answer α
  | [] => (askAll (fun _ => .error) ((smallQueries σ.x).toList.map .ask)).map fun _ => default
  | A :: earlier => (iterate earlier).withTrace.bind fun out => play σ A out.2

/-! ## What happens when a value is served -/

variable (H : Table)

/-- Eve's notes after the queries `l`. -/
def notesOf (l : List EveQuery) : Notes := l.map fun Q => (Q, eveOracle σ.F H Q)

/-- After the queries `l` and her tries of `Reveal`, Eve knows that `e` is valid for the circuit `z`. -/
def Knows (l : List EveQuery) (e : GarbledPair) (z : LabeledCircuit) : Prop :=
  (.ask (.garble z) ∈ l ∧ e.ValidFor H z) ∨ ∃ e', .ask (.eval e') ∈ l ∧ eveOracle σ.F H (.reveal e e') = .circuit z

/-- The queries `l` include all the small garblings. -/
def HasSmall (l : List EveQuery) : Prop := ∀ z : LabeledCircuit, ¬z.shape.Large σ.x → .ask (.garble z) ∈ l

variable {σ H} {l : List EveQuery} {e : GarbledPair} {z : LabeledCircuit} {P : Entries}

theorem trace_eq_notesOf (A : QueryAlg EveQuery Answer α) :
    A.trace (eveOracle σ.F H) = notesOf σ H (A.asked (eveOracle σ.F H)) := rfl

theorem notesOf_append (l l' : List EveQuery) : notesOf σ H l ++ notesOf σ H l' = notesOf σ H (l ++ l') :=
  List.map_append.symm

theorem run_runHerself : (runHerself σ z e P).run (eveOracle σ.F H) = .word ((σ.F.start z e).run (P.overlay H)) := by
  rw [runHerself, QueryAlg.run_map, QueryAlg.run_subst]
  refine congrArg _ (QueryAlg.run_congr fun q hq => ?_)
  unfold Entries.overlay
  cases P.lookup q
  exacts [oracle_plain (σ.free.isPlain hq), rfl]

theorem runHerself_plain (e' : GarbledPair) : .ask (.eval e') ∉ (runHerself σ z e P).asked (eveOracle σ.F H) := by
  intro mem
  rw [runHerself, QueryAlg.asked_map, QueryAlg.asked_subst] at mem
  obtain ⟨q, hq, mem⟩ := List.mem_flatMap.1 mem
  have plain := σ.free.isPlain hq
  cases h : P.lookup q <;> simp [h] at mem
  exact plain e' mem.symm

theorem runHerself_cost : (runHerself σ z e P).CostsAtMost EveQuery.length z.shape.u :=
  ((σ.F.start_cost z e).subst fun q => by cases P.lookup q <;> simp [EveQuery.length]).map _

theorem Knows.valid (h : Knows σ H l e z) : e.ValidFor H z := by
  rcases h with h | ⟨e', -, h⟩
  · exact h.2
  rw [eveOracle] at h
  generalize hz : first _ = found at h
  cases found <;> cases h
  exact (of_first_eq_some hz).2.1

theorem HasSmall.knows (h : HasSmall σ l) (valid : e.ValidFor H z) (small : ¬e.shape.Large σ.x) : Knows σ H l e z :=
  .inl ⟨h z (valid.shape_eq ▸ small), valid⟩

/-- If Eve knows a circuit for `e`, then she picks the one that the oracle would run. -/
theorem HasSmall.picks_right (h : HasSmall σ l) (free : CollisionFree σ.x H) (found : first (Knows σ H l e) = some z) :
    first (e.ValidFor H) = some z := by
  have valid := Knows.valid (of_first_eq_some found)
  by_cases large : e.shape.Large σ.x
  · exact first_eq_some valid fun z' valid' => free.unique large valid' valid
  · exact (first_congr fun z => ⟨(h.knows · large), Knows.valid⟩).trans found

/-- If she knows none, then she has evaluated no other input of its circuit, or `Reveal` would have shown it to her. -/
theorem HasSmall.unknown (h : HasSmall σ l) (nothing : ∀ z, ¬Knows σ H l e z) : Unknown σ.x H l e := by
  refine fun z valid => ⟨by_contra fun small => nothing z (h.knows valid small),
    fun mem => nothing z (.inl ⟨mem, valid⟩), fun e' mem valid' => by_contra fun ne => ?_⟩
  cases hz : first fun z => e ≠ e' ∧ e.ValidFor H z ∧ e'.ValidFor H z with
  | none => exact first_eq_none.1 hz z ⟨Ne.symm ne, valid, valid'⟩
  | some z' => exact nothing z' (.inr ⟨e', mem, by rw [eveOracle, hz]; rfl⟩)

/-- After her tries of `Reveal`, Eve either runs the right circuit herself, or asks the oracle about a garbled pair that
is unknown to her. -/
theorem serveValue_cases (free : CollisionFree σ.x H) (h : HasSmall σ l) (e : GarbledPair) (P : Entries) :
    ∃ B : QueryAlg EveQuery Answer Answer,
      (serveValue σ (notesOf σ H l) e P).run (eveOracle σ.F H) = B.run (eveOracle σ.F H) ∧
      (serveValue σ (notesOf σ H l) e P).asked (eveOracle σ.F H) =
        (evaluated l).map (.reveal e) ++ B.asked (eveOracle σ.F H) ∧
      ((∃ z, first (e.ValidFor H) = some z ∧ B = runHerself σ z e P) ∨
        Unknown σ.x H l e ∧ B = .query (.ask (.eval e))) := by
  have queries : (notesOf σ H l).map Prod.fst = l := by simp [notesOf, Function.comp_def]
  have same : (first fun z => (∃ r, (.ask (.garble z), r) ∈ notesOf σ H l ∧ e.Matches z r) ∨ ∃ e',
      (askAll (fun _ => .error) ((evaluated l).map (.reveal e))).run (eveOracle σ.F H) (.reveal e e') = .circuit z) =
        first (Knows σ H l e) := by
    refine first_congr fun z =>
      or_congr ⟨?_, fun h => ⟨_, List.mem_map.2 ⟨_, h.1, rfl⟩, ?_⟩⟩ (exists_congr fun e' => ?_)
    · rintro ⟨r, noted, m⟩
      obtain ⟨_, mem, ⟨⟩⟩ := List.mem_map.1 noted
      exact ⟨mem, by simpa [eveOracle, GarbledPair.ValidFor] using m⟩
    · simpa [eveOracle, GarbledPair.ValidFor] using h.2
    · rw [run_askAll]; by_cases mem : .ask (.eval e') ∈ l <;> simp [mem]
  refine ⟨(first (Knows σ H l e)).elim (.query (.ask (.eval e))) fun z => runHerself σ z e P,
    by simp only [serveValue, QueryAlg.run_bind, queries, same],
    by simp only [serveValue, QueryAlg.asked_bind, queries, same, asked_askAll], ?_⟩
  cases found : first (Knows σ H l e) with
  | some z => exact .inl ⟨z, h.picks_right free found, rfl⟩
  | none => exact .inr ⟨h.unknown (first_eq_none.1 found), rfl⟩

end Garbling.Blind.Eve
