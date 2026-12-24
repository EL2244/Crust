import MALowerBound.Background.Oracles
import Shared.Complexity.Machines.Space

/-!
# Dialogues with an oracle

A dialogue is a convenient form of an algorithm with an oracle that uses polynomial space. It has any number of rounds.
Each takes polynomial time and asks one question, and the state that is kept between them has polynomial size.

Dialogues decide every language of the polynomial hierarchy with that oracle, since they can try all witnesses in turn.
-/

noncomputable section

namespace MALowerBound

open Complexity Classical

/-- A dialogue with states in `σ`. From a state and the answer to its question, it computes a new state or a verdict. -/
structure Dialogue (σ : Type) [Coded σ] where
  start : List Bool → σ
  question : σ → List Bool
  next : σ → Bool → σ ⊕ Bool
  fast_start : PolyTime start
  fast_question : PolyTime question
  fast_next : PolyTime fun p : σ × Bool => next p.1 p.2

variable {σ τ : Type} [Coded σ] [Coded τ] {A : Lang}

/-- `D.Ends A b v r`: from `r` on, with the oracle `A`, all states have size at most `b`, and the verdict is `v`. -/
inductive Dialogue.Ends (D : Dialogue σ) (A : Lang) (b : ℕ) (v : Bool) : σ ⊕ Bool → Prop
  | verdict : D.Ends A b v (.inr v)
  | ask {s : σ} : (enc s).size ≤ b → D.Ends A b v (D.next s (D.question s ∈ A)) → D.Ends A b v (.inl s)

/-- The languages that a dialogue with `A` decides with states of polynomial size. -/
def ByDialogue (A : Lang) : Set Lang := {L | ∃ (σ : Type) (_ : Coded σ) (D : Dialogue σ) (b : List Bool → ℕ),
  PBound enc b ∧ ∀ x, D.Ends A (b x) (x ∈ L) (.inl (D.start x))}

/-- The dialogue `D'` calls `D` as a subroutine, where `wrap` says what becomes of a state or verdict of `D`. -/
theorem Dialogue.Ends.call {D : Dialogue σ} {D' : Dialogue τ} {b b' : ℕ} {v v' : Bool} {r : σ ⊕ Bool}
    (h : D.Ends A b v r) (wrap : σ ⊕ Bool → τ ⊕ Bool)
    (follows : ∀ s, (enc s).size ≤ b → ∃ t, wrap (.inl s) = .inl t ∧ D'.question t = D.question s ∧
      (∀ a, D'.next t a = wrap (D.next s a)) ∧ (enc t).size ≤ b')
    (after : D'.Ends A b' v' (wrap (.inr v))) : D'.Ends A b' v' (wrap r) := by
  induction h with
  | verdict => exact after
  | ask small _ ih =>
    obtain ⟨t, eq, question, next, small'⟩ := follows _ small
    exact eq ▸ .ask small' (by rwa [question, next])

/-- For polynomial time with an oracle, the state is the input and the list of the answers so far. -/
theorem PWith_subset_ByDialogue : PWith {A} ⊆ ByDialogue A := by
  rintro L ⟨A, rfl, M, ⟨rounds, query, output, -⟩, run, -⟩
  let D : Dialogue (List Bool × List Bool) :=
    { start x := (x, [])
      question s := M.query s.1 s.2
      next s a := if s.2.length < M.rounds s.1 then .inl (s.1, s.2 ++ [a]) else .inr (M.output s.1 s.2)
      fast_start := by polytime
      fast_question := query
      fast_next := by polytime }
  let answers := M.answers fun q => decide (q ∈ A)
  let b (x : List Bool) := (enc x).size + (4 * M.rounds x + 1) + 1
  refine ⟨_, _, D, b, (PBound.size.add (((PBound.const 4).mul rounds.ptime.pbound).add (.const 1))).add (.const 1),
    fun x => ?_⟩
  have small {i} (le : i ≤ M.rounds x) : (enc (x, answers x i)).size ≤ b x :=
    Nat.succ_le_succ (Nat.add_le_add_left ((Tree.size_ofBits_le _).trans (by rw [M.length_answers]; omega)) _)
  suffices ∀ left i, i + left = M.rounds x → D.Ends A (b x) (x ∈ L) (.inl (x, answers x i)) from
    this _ 0 (Nat.zero_add _)
  intro left
  induction left with
  | zero =>
    rintro i (rfl : i = _)
    refine .ask (small le_rfl) ?_
    rw [show D.next _ _ = _ from ite_eq_right (by simp [answers]), ← congrFun run x]
    exact .verdict
  | succ left ih =>
    refine fun i sum => .ask (small (by omega)) ?_
    rw [show D.next _ _ = _ from ite_eq_left (by rw [M.length_answers]; dsimp only; omega)]
    exact ih (i + 1) (by omega)

theorem co_ByDialogue_subset : co (ByDialogue A) ⊆ ByDialogue A := by
  rintro L ⟨σ, _, D, b, hb, ends⟩
  let negate : σ ⊕ Bool → σ ⊕ Bool := Sum.elim (fun s => .inl s) fun v => .inr !v
  let D' : Dialogue σ :=
    { D with next s a := negate (D.next s a), fast_next := by unfold negate; polytime [D.fast_next] }
  refine ⟨σ, _, D', b, hb, fun x => (ends x).call negate (fun s small => ⟨s, rfl, rfl, fun _ => rfl, small⟩) ?_⟩
  simpa [negate] using Dialogue.Ends.verdict

namespace Dialogue

variable (D : Dialogue σ) (c : ℕ)

/-- What a state or verdict of `D` becomes while the witness `w` is tried for `x`. If `D` rejects, we go on to the next
witness, as long as there is one. -/
def trying (x w : List Bool) (r : σ ⊕ Bool) : (List Bool × List Bool × σ) ⊕ Bool :=
  r.elim (fun s => .inl (x, w, s)) fun v =>
    if v = false ∧ (nextString w).length ≤ poly c x.length then
      .inl (x, nextString w, D.start (encode (x, nextString w)))
    else .inr v

/-- The dialogue that tries all witnesses of length at most `poly c n`. -/
def search : Dialogue (List Bool × List Bool × σ) where
  start x := (x, [], D.start (encode (x, ([] : List Bool))))
  question s := D.question s.2.2
  next s a := D.trying c s.1 s.2.1 (D.next s.2.2 a)
  fast_start := by polytime [D.fast_start]
  fast_question := by polytime [D.fast_question]
  fast_next := by unfold trying; polytime [D.fast_start, D.fast_next]

end Dialogue

theorem withWitness_ByDialogue_subset : withWitness (ByDialogue A) ⊆ ByDialogue A := by
  rintro L ⟨V, ⟨σ, _, D, b, hb, ends⟩, c, spec⟩
  have long : PBound enc fun x : List Bool => 4 * poly c x.length + 1 := by ptime
  obtain ⟨B, hB, le⟩ := PBound.uniform (m := fun x w : List Bool => b (encode (x, w)))
    (hb.pull _ (PTime.self.weaken.pair .var).encode) long
  let b' (x : List Bool) := (enc x).size + (4 * poly c x.length + 1 + B x + 1) + 1
  refine ⟨_, _, D.search c, b', (PBound.size.add ((long.add hB).add (.const 1))).add (.const 1), fun x => ?_⟩
  -- When the search comes to `w`, no earlier string was a witness.
  suffices ∀ left w, stringRank (.replicate (poly c x.length + 1) false) ≤ stringRank w + left →
      w.length ≤ poly c x.length → (∀ u, stringRank u < stringRank w → encode (x, u) ∉ V) →
      (D.search c).Ends A (b' x) (x ∈ L) (D.trying c x w (.inl (D.start (encode (x, w))))) from
    this _ [] (Nat.le_add_left ..) (Nat.zero_le _) fun _ h => absurd h (Nat.not_lt_zero _)
  intro left
  induction left with
  | zero => exact fun w past short _ => absurd (stringRank_lt_iff.2 (Nat.lt_succ_of_le short)) (not_lt.2 past)
  | succ left ih =>
    intro w far short none
    have size : (enc w).size ≤ 4 * poly c x.length + 1 := (Tree.size_ofBits_le w).trans (by omega)
    refine (ends _).call (D.trying c x w) (fun s small => ⟨(x, w, s), rfl, rfl, fun _ => rfl, ?_⟩) ?_
    · have := le x w size
      show (enc x).size + ((enc w).size + (enc s).size + 1) + 1 ≤ _ + 1
      omega
    by_cases found : encode (x, w) ∈ V
    · simpa [Dialogue.trying, found, (spec x).2 ⟨w, short, found⟩] using Dialogue.Ends.verdict
    have next := stringRank_nextString w
    have none' (u) (h : stringRank u < stringRank (nextString w)) : encode (x, u) ∉ V :=
      (Nat.lt_succ_iff_lt_or_eq.1 (h.trans_eq next)).elim (none u) fun eq => stringRank_injective eq ▸ found
    by_cases more : (nextString w).length ≤ poly c x.length
    · simpa [Dialogue.trying, found, more] using ih _ (by omega) more none'
    have out : x ∉ L := fun mem => by
      obtain ⟨u, short, good⟩ := (spec x).1 mem
      exact none' u (not_le.1 fun h => more ((length_le_of_stringRank_le h).trans short)) good
    simpa [Dialogue.trying, found, more, out] using Dialogue.Ends.verdict

/-- Dialogues decide the polynomial hierarchy with their oracle. -/
theorem alternating_subset_ByDialogue : ∀ k, alternating (PWith {A}) k ⊆ ByDialogue A
  | 0 => PWith_subset_ByDialogue
  | k + 1 => (withWitness_mono ((co_mono (alternating_subset_ByDialogue k)).trans co_ByDialogue_subset)).trans
    withWitness_ByDialogue_subset

end MALowerBound
