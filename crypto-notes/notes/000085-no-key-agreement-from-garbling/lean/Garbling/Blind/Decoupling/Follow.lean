import Garbling.Blind.Decoupling.Decoys
import Garbling.Blind.Truth
import Garbling.Blind.Leads

/-!
# Eve follows the learner

She samples the decoys herself. For the two real views and the table she has the oracle: a look is a query or a stored
value, and a test is a `Reveal`. This gives her the learner's record, unless a decoy holds a query that matters to the
real execution or a garbled circuit is guessed. It is the part of Lemma A.26 that concerns decoys, publications and
tests.
-/

noncomputable section
namespace Garbling.Blind.State
open Cryptography Classical Crowd

variable {σ : Setting} (S : State σ) (P : Seating) (c : (S.crowd P).Seat → View σ)

/-- The crowd in which the views `v` have the real seats, and the decoys `c` all others. -/
def seated (v : Party → View σ) : (S.crowd P).Seat → View σ := fun k => if k.2 = .inl 0 then v k.1 else c k

/-- The decoys alone, with nothing on the real seats. -/
def decoysOnly : (S.crowd P).Seat → View σ := fun k => if k.2 = .inl 0 then (c k).abort else c k

/-- The oracle's share in a probe. It consists of the garblings that a test uncovers, of which there is at most one, and
of the true answer to that garbling or to the query that is looked up. -/
def consult (stored : GarbledPair → Answer) : Probe → QueryAlg Request Answer (Finset Query × Answer)
  | .look (.eval e) => .ret (∅, stored e)
  | .look q => (QueryAlg.query (.ask q)).map (∅, ·)
  | .test e e' => (QueryAlg.query (.reveal e e')).map fun
    | .circuit z => ({.garble z} \ S.board.pub.keys, .word e.circuit)
    | _ => (∅, .error)

/-- Eve's computation of the record at the time `t`. An answer in the list of a decoy has priority over the oracle's. -/
def follow (stored : GarbledPair → Answer) : ℕ → QueryAlg Request Answer (S.crowd P).Record
  | 0 => .ret ⟨∅, fun _ => True⟩
  | t + 1 => (follow stored t).bind fun R =>
    R.probe.elim (.ret ((S.crowd P).extend t R R.pub c)) fun r => (S.consult stored r).map fun out =>
      (S.crowd P).extend t R (R.pub ∪ .of ((S.crowd P).merged (S.decoysOnly P c, fun _ => out.2))
        ((S.crowd P).exposed (S.decoysOnly P c) r ∪ out.1)) c

/-- The queries that matter to the real execution. -/
def sensitive (v : Party → View σ) (ω : Reality σ) : Finset Query :=
  (lists v).keys ∪ ω.K ∪ (S.board.world (ω.truth S.board.prog)).needs σ.F (S.board.rest v)

/-- The event (Decoy): a decoy holds one of these queries. -/
def Intrudes (v : Party → View σ) (ω : Reality σ) : Prop := ∃ k, ∃ q ∈ S.sensitive v ω, S.board.Carries (c k) q

/-- The event (Guess): the test at the time `t` concerns a garbling that nobody has drawn. -/
def Guessed (t : ℕ) (x : (S.crowd P).Sample) : Prop :=
  ∃ e e', ((S.crowd P).record t x).probe = some (.test e e') ∧
    ∃ z, .garble z ∉ ((S.crowd P).record t x).pub ∧ e.ValidFor x.2 z

variable {S P c} {v : Party → View σ} {H : Table} {ω : Reality σ} {q : Query} {a : Answer} {t : ℕ}

theorem lists_decoysOnly : (S.crowd P).Lists (S.decoysOnly P c) q a ↔
    ∃ k : (S.crowd P).Seat, k.2 ≠ .inl 0 ∧ (S.board.learnable (c k)).lookup q = some a :=
  exists_congr fun k => by
    by_cases h : k.2 = .inl 0
    · exact iff_of_false (by rw [decoysOnly, ite_eq_left h]; exact fun e => nomatch (Board.lookup_learnable.1 e).1)
        fun e => e.1 h
    · rw [decoysOnly, ite_eq_right h]; exact (and_iff_right h).symm

theorem lists_seated : (S.crowd P).Lists (S.seated P c v) q a ↔
    (S.crowd P).Lists (S.decoysOnly P c) q a ∨ ∃ p, (S.board.learnable (v p)).lookup q = some a := by
  rw [lists_decoysOnly]
  refine ⟨fun ⟨k, h⟩ => ?_, fun h => h.elim (fun ⟨k, ne, h⟩ => ⟨k, by rwa [seated, ite_eq_right ne]⟩)
    fun ⟨p, h⟩ => ⟨(p, .inl 0), by rwa [seated, ite_eq_left rfl]⟩⟩
  by_cases real : k.2 = .inl 0
  · exact .inr ⟨k.1, by rwa [seated, ite_eq_left real] at h⟩
  · exact .inl ⟨k, real, by rwa [seated, ite_eq_right real] at h⟩

/-- Under the decoys lies the real table. -/
theorem merged_seated (tracks : Tracks S.board v H ω) (safe : ¬S.Intrudes P c v ω) (learnable : S.board.Learnable q) :
    (S.crowd P).merged (S.seated P c v, H) q = (S.crowd P).merged (S.decoysOnly P c, ω.truth S.board.prog) q := by
  by_cases real : ∃ p, q ∈ (v p).list
  · have alone (a : Answer) : ¬(S.crowd P).Lists (S.decoysOnly P c) q a := fun h =>
      have ⟨k, _, get⟩ := lists_decoysOnly.1 h
      safe ⟨k, q, by simp [sensitive, mem_lists.2 real], Board.carries_of_learnable (Finmap.mem_of_lookup_eq_some get)⟩
    obtain ⟨p, mem⟩ := real
    have listed := lists_merged (K := S.crowd P) (ω := (S.seated P c v, H))
      (lists_seated.2 (.inr ⟨p, Board.lookup_learnable.2 ⟨Entries.lookup_eq_overlay mem H, learnable⟩⟩))
    obtain ⟨p', get⟩ := (lists_seated.1 listed).resolve_left (alone _)
    exact (tracks.listed p' q _ (Board.lookup_learnable.1 get).1).1.symm.trans
      (merged_of_unlisted (K := S.crowd P) (ω := (S.decoysOnly P c, ω.truth S.board.prog)) alone).symm
  · exact congr_arg₂ Option.getD (first_congr fun a => lists_seated.trans (or_iff_left fun ⟨p, get⟩ =>
      real ⟨p, Finmap.mem_of_lookup_eq_some (Board.lookup_learnable.1 get).1⟩))
      (tracks.fresh q learnable.not_public (not_exists.1 real))

/-! ## One probe -/

variable (S v ω) in
/-- The oracle's share in the probe `r` is `out`, and this is correct if the entries `pub` have been published so
far. -/
structure Consulted (pub : Entries) (r : Probe) (out : Finset Query × Answer) : Prop where
  yields : Yields (S.consult ω.stored r) ω 1 out
  answer : ∀ q ∈ r.asks ∪ out.1, out.2 = ω.truth S.board.prog q
  /-- It uncovers exactly what the probe finds in the real views. -/
  uncovers : ∀ q ∉ pub, q ∉ r.asks →
    (q ∈ out.1 ↔ ∃ a, (∃ p, (S.board.learnable (v p)).lookup q = some a) ∧ r.Finds q a)

/-- A look is a query to the oracle, or the value that Eve stored when the evaluation was programmed. -/
theorem consulted_look (pub : Entries) (learnable : S.board.Learnable q) (short : q.length ≤ σ.n) :
    S.Consulted v ω pub (.look q) (∅, ω.truth S.board.prog q) := by
  refine ⟨?_, by simp [Probe.asks], by simp +contextual [Probe.asks, Probe.Finds]⟩
  cases q with
  | eval e => rw [Reality.truth, ite_eq_left (learnable.1 e rfl)]; exact (yields_ret _).mono (Nat.zero_le 1)
  | hash x => exact (yields_query (r := .ask (.hash x)) ⟨by simp, short⟩).map rfl
  | garble z => exact (yields_query (r := .ask (.garble z)) ⟨by simp, short⟩).map rfl

/-- A test is a `Reveal`. A circuit of a real view that both pairs match is returned, because there is no collision. A
circuit that is returned belongs to a real view, because nothing is guessed. -/
theorem exists_consulted_test (proper : S.Proper) (tracks : Tracks S.board v H ω) {R : (S.crowd P).Record}
    {e e' : GarbledPair} (chosen : R.probe = some (.test e e'))
    (unguessed : ∀ z, .garble z ∉ R.pub → ¬e.ValidFor H z) : ∃ out, S.Consulted v ω R.pub (.test e e') out := by
  obtain ⟨large, short⟩ := proper.of_test chosen
  have query := yields_query (ω := ω) (r := .reveal e e') short
  have revealed {q a p} (get : (S.board.learnable (v p)).lookup q = some a) (finds : (Probe.test e e').Finds q a) :
      ∃ z, q = .garble z ∧ (first fun z => e ≠ e' ∧ e.ValidFor ω.H z ∧ e'.ValidFor ω.H z) = some z := by
    obtain ⟨ne, z, rfl, m, m'⟩ := finds
    have get := (Board.lookup_learnable.1 get).1
    exact ⟨z, rfl, first_eq_some ⟨ne, tracks.valid_of_listed get m, tracks.valid_of_listed get m'⟩
      fun _ h => tracks.collisionFree.unique large h.2.1 (tracks.valid_of_listed get m)⟩
  cases found : first fun z => e ≠ e' ∧ e.ValidFor ω.H z ∧ e'.ValidFor ω.H z with
  | none =>
    refine ⟨(∅, .error), query.map (by simp only [Request.answer, eveOracle, found]; rfl), by simp [Probe.asks],
      fun q _ _ => iff_of_false (Finset.notMem_empty q) fun ⟨a, ⟨p, get⟩, finds⟩ => ?_⟩
    obtain ⟨z, -, h⟩ := revealed get finds
    exact nomatch found.symm.trans h
  | some z =>
    obtain ⟨ne, valid, valid'⟩ := of_first_eq_some found
    refine ⟨({.garble z} \ S.board.pub.keys, .word e.circuit),
      query.map (by simp only [Request.answer, eveOracle, found]; rfl), fun q h => ?_, fun q new _ => ?_⟩
    · simp only [Probe.asks, Finset.empty_union, Finset.mem_sdiff, Finset.mem_singleton] at h
      rw [h.1]
      exact (GarbledPair.Matches.answer_eq valid).symm
    rw [Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl, secret⟩
      have learnable := proper.board.learnable_garble secret
      obtain ⟨p, mem⟩ : ∃ p, .garble z ∈ (v p).list := by_contra fun none => unguessed z new <| by
        rwa [GarbledPair.ValidFor, tracks.fresh _ learnable.not_public (not_exists.1 none)]
      obtain ⟨a, get⟩ := Finmap.mem_iff.1 mem
      obtain rfl := (tracks.listed p _ _ get).1
      exact ⟨_, ⟨p, Board.lookup_learnable.2 ⟨get, learnable⟩⟩, ne, z, rfl, valid, valid'⟩
    · rintro ⟨a, ⟨p, get⟩, finds⟩
      obtain ⟨z', rfl, h⟩ := revealed get finds
      exact ⟨by rw [Option.some.inj (h.symm.trans found)], (Board.lookup_learnable.1 get).2.2.2⟩

/-- From the oracle's share and her decoys, Eve obtains just the new entries that the probe publishes. -/
theorem Consulted.entry_eq {pub : Entries} {r : Probe} {out : Finset Query × Answer} (h : S.Consulted v ω pub r out)
    (tracks : Tracks S.board v H ω) (safe : ¬S.Intrudes P c v ω) (new : q ∉ pub)
    (learnable : q ∈ (S.crowd P).exposed (S.seated P c v) r → S.board.Learnable q) :
    (Entries.of ((S.crowd P).merged (S.decoysOnly P c, fun _ => out.2))
        ((S.crowd P).exposed (S.decoysOnly P c) r ∪ out.1)).lookup q =
      (Entries.of ((S.crowd P).merged (S.seated P c v, H)) ((S.crowd P).exposed (S.seated P c v) r)).lookup q := by
  have same : q ∈ (S.crowd P).exposed (S.decoysOnly P c) r ∪ out.1 ↔ q ∈ (S.crowd P).exposed (S.seated P c v) r := by
    simp only [Finset.mem_union, mem_exposed, lists_seated, or_and_right, exists_or, or_assoc]
    by_cases asked : q ∈ r.asks
    · exact iff_of_true (.inl asked) (.inl asked)
    · rw [h.uncovers q new asked]
  simp only [Entries.lookup_of, same]
  split_ifs with exposed
  · rw [merged_seated tracks safe (learnable exposed)]
    simp only [merged]
    cases decoy : first ((S.crowd P).Lists (S.decoysOnly P c) q) with
    | some a => rfl
    | none =>
      exact congrArg some (h.answer q (Finset.mem_union.2 ((Finset.mem_union.1 (same.2 exposed)).imp_left fun h =>
        (mem_exposed.1 h).resolve_right fun ⟨a, h, _⟩ => first_eq_none.1 decoy a h)))
  · rfl

/-! ## The whole record -/

/-- Only decoys are opened. -/
theorem extend_seated (R : (S.crowd P).Record) (pub : Entries) :
    (S.crowd P).extend t R pub (S.seated P c v) = (S.crowd P).extend t R pub c :=
  congrArg (Record.mk pub) <| funext fun _ => propext <| and_congr_right' <| and_congr_right' <|
    forall₂_congr fun k ⟨u, e, _⟩ => by rw [seated, ite_eq_right (by simp [e])]

/-- **Eve computes the learner's record,** with one request for each probe. -/
theorem yields_follow (proper : S.Proper) (tracks : Tracks S.board v H ω) (safe : ¬S.Intrudes P c v ω)
    (unguessed : ∀ t' < t, ¬S.Guessed P t' (S.seated P c v, H)) :
    Yields (S.follow P c ω.stored t) ω t ((S.crowd P).record t (S.seated P c v, H)) := by
  induction t with
  | zero => exact yields_ret _
  | succ t ih =>
    refine (ih fun t' lt => unguessed t' (Nat.lt_succ_of_lt lt)).bind ?_
    have old (q : Query) := congrArg (·.lookup q) (pub_record (K := S.crowd P) t (S.seated P c v, H))
    have learnable (q : Query) := proper.learnable_of_published (q := q) (t := t + 1) (ω := (S.seated P c v, H))
    have unguessed := unguessed t t.lt_succ_self
    simp only [mem_pub_succ] at learnable
    rw [Guessed] at unguessed
    rw [record]
    generalize (S.crowd P).record t (S.seated P c v, H) = R at *
    rw [extend_seated, Record.nextPub_eq]
    cases chosen : R.probe with
    | none => rw [Option.elim_none, Option.elim_none, Finset.union_empty, ← Finmap.ext_lookup old]; exact yields_ret _
    | some r =>
      obtain ⟨out, consulted⟩ : ∃ out, S.Consulted v ω R.pub r out := by
        cases r with
        | look q => exact ⟨_, consulted_look _ (proper.of_look chosen).1 (proper.of_look chosen).2⟩
        | test e e' =>
          exact exists_consulted_test proper tracks chosen fun z new valid => unguessed ⟨e, e', chosen, z, new, valid⟩
      refine consulted.yields.map (congrArg ((S.crowd P).extend t R · c) (Finmap.ext_lookup fun q => ?_))
      by_cases mem : q ∈ R.pub
      · simp [old q, Entries.lookup_of, mem]
      · rw [Finmap.lookup_union_right mem,
          consulted.entry_eq tracks safe mem fun exposed => learnable q (.inr ⟨r, chosen, exposed⟩)]
        simp only [Entries.lookup_of, Option.elim_some, Finset.mem_union, Finmap.mem_keys, mem, false_or]

end Garbling.Blind.State
