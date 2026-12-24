import Garbling.Blind.World
import Garbling.Common.Guessing

/-!
# The ideal execution and the real one

The paper couples the ideal execution with the real one through a third, hybrid execution, and argues by induction on
time about all good executions (Appendix A.4). We use a relation instead, so that each step of the attack can be treated
by itself and has only its own bad events to bound.

* `Tracks` says that an ideal configuration is a true account of a real execution. It collects the conclusions of Lemmas
  A.16 and A.17.
* Eve `Wins` from a state if, for views drawn from that state, she does well in every real execution that they track.
* A state `Leads` to a random next state if she wins from the first whenever she wins from the second, at some extra
  price and loss. The attack is built backwards from its end out of such implications.
* A `Step` is what it takes to prove one: a rule of the ideal execution, the requests by which Eve follows it, and the
  bad events outside which `Tracks` is preserved.
-/

noncomputable section
namespace Garbling.Blind
open Cryptography Classical

/-- A real execution, with the values that Eve has stored for the programmed evaluations. -/
structure Reality (σ : Setting) where
  /-- The table of the real oracle. -/
  H : Table
  /-- The entries that Eve must not overwrite. -/
  K : Finset Query
  K_card : K.card ≤ σ.n
  /-- The real transcript and keys. -/
  outcome : σ.C.Outcome
  /-- The values of the programmed evaluations (Definition A.15). -/
  stored : GarbledPair → Answer

variable {σ : Setting}

/-- The real table, with the stored values in the place of the programmed entries. An answer is *true* if it agrees with
this. -/
def Reality.truth (ω : Reality σ) (prog : Finset GarbledPair) : Table
  | .eval e => if e ∈ prog then ω.stored e else ω.H (.eval e)
  | q => ω.H q

/-- The board `B`, the views `v` and the table `H` of entries not yet drawn give a true account of the real execution
`ω`. -/
structure Tracks (B : Board σ) (v : Party → View σ) (H : Table) (ω : Reality σ) : Prop where
  alive : ∀ p, (v p).alive
  /-- The messages and memories are real. -/
  outcome : (B.rest v).run (oracle σ.F ω.H) = ω.outcome
  /-- The parties will never notice an answer that came from a decoy. -/
  agrees : ∀ q ∈ (B.rest v).asked (oracle σ.F ω.H), (B.world (ω.truth B.prog)).answer σ.F q = oracle σ.F ω.H q
  /-- The answers in the private lists are true, and no publication contradicts them. -/
  listed : ∀ p q r, (v p).list.lookup q = some r → ω.truth B.prog q = r ∧ B.pub.overlay (ω.truth B.prog) q = r
  /-- Every draw that is still to come will return the true answer. -/
  fresh : ∀ q, ¬B.Public q → (∀ p, q ∉ (v p).list) → H q = ω.truth B.prog q
  /-- If a published garbling came from a decoy, then the true one is still undrawn. -/
  published : ∀ z r, B.pub.lookup (.garble z) = some r →
    ω.H (.garble z) = r ∨ z.shape.Large σ.x ∧ H (.garble z) = ω.H (.garble z)
  /-- A party holds only those deferred queries that it has reserved. -/
  reserves : ∀ p, ∀ q ∈ B.deferred, B.Holds (v p) q → q ∈ (v p).reserved
  /-- The parties will make no deferred query that neither has reserved. -/
  foreseen : ∀ q ∈ (B.rest v).asked (oracle σ.F ω.H), q ∈ B.deferred → ¬B.Public q → ∃ p, q ∈ (v p).reserved
  /-- No decoy has overwritten an entry of `K`. -/
  harmless : ∀ q ∈ ω.K, q.IsPlain → B.pub.overlay ω.H q = ω.H q
  collisionFree : CollisionFree σ.x ω.H

/-- What Eve does, given the transcript and her stored values. -/
abbrev Plan (σ : Setting) (α : Sort*) := List σ.C.Msg → (GarbledPair → Answer) → α

/-- From the state `S`, Eve can finish the attack within the budget and with loss `2 ε`.

She has to do well against every test `T` in the following game. The views `v` are drawn from `S`, and the table `H` is
fresh. An opponent then picks any real execution that they track, and `φ v H` bounds her penalty for the worst choice.
Penalties lie between `-1` and `1`, so with the factor 2 a failure of probability `δ` adds `δ` to `ε`. -/
def Wins (S : State σ) (budget : ℕ) (ε : ℝ) : Prop :=
  ∃ A : Plan σ (RandAlg Request Answer σ.C.Key), ∀ T, ∃ φ : (Party → View σ) → Table → ℝ,
    (∀ v H, -1 ≤ φ v H ∧ φ v H ≤ 1) ∧ (S.views.ex fun v => σ.table.ex (φ v)) ≤ 2 * ε ∧
    ∀ v H ω, Tracks S.board v H ω → σ.regret ω.H ω.K (σ.gap T ω.outcome) (A ω.outcome.1 ω.stored) budget ≤ φ v H

/-- At the given price, Eve can get from `S` to a state drawn from `μ`, and loses track of the real execution with
probability at most `δ`. -/
def Leads (S : State σ) (μ : Law (State σ)) (price : ℕ) (δ : ℝ) : Prop :=
  ∀ budget (ε : State σ → ℝ), (∀ S' ∈ μ.support, Wins S' budget (ε S')) → Wins S (price + budget) (δ + μ.ex ε)

/-- In the real execution `ω`, the requests of `A` are harmless, cost at most `price` and lead to the output `a`. -/
structure Yields {α : Type} (A : QueryAlg Request Answer α) (ω : Reality σ) (price : ℕ) (a : α) : Prop where
  run : A.run (Request.answer σ.F ω.H) = a
  harmless : ∀ r ∈ A.asked (Request.answer σ.F ω.H), r.Harmless σ.n ω.H ω.K
  price : ((A.asked (Request.answer σ.F ω.H)).map (Request.price σ.Λ)).sum ≤ price

/-- One step of the ideal execution, with the way in which Eve follows it. -/
structure Step (S : State σ) (ι : Type) (price : ℕ) where
  /-- Eve's coins. -/
  coins : Law ι
  /-- The next state and views, if draws are taken from the given table. -/
  next : ι → (Party → View σ) → Table → State σ × (Party → View σ)
  /-- The entries that the step draws. -/
  drawn : ι → (Party → View σ) → Table → Finset Query
  reads : ∀ c v, Reads (next c v) (drawn c v)
  /-- The requests by which Eve finds the next state, and the values that she then has stored. -/
  eve : ι → Plan σ (QueryAlg Request Answer (State σ × (GarbledPair → Answer)))
  /-- The bad events that concern the ideal execution alone, such as (Guess), (Intersection) and aborts. -/
  bad : ι → (Party → View σ) → Table → Prop
  /-- The coins that are bad for a given real execution. This is the event (Decoy). -/
  unlucky : ι → (Party → View σ) → Reality σ → Prop
  /-- Outside the bad events Eve reaches the same state, and the new configuration tracks the real execution, whatever
  is put in the place of the entries that were drawn. -/
  sound : ∀ c ∈ coins.support, ∀ v ∈ S.views.support, ∀ H ∈ σ.table.support, ∀ ω, Tracks S.board v H ω →
    ¬bad c v H → ¬unlucky c v ω → ∃ stored, Yields (eve c ω.outcome.1 ω.stored) ω price ((next c v H).1, stored) ∧
      ∀ H', (∀ q ∉ drawn c v H, H' q = H q) → Tracks (next c v H).1.board (next c v H).2 H' { ω with stored }

end Garbling.Blind
