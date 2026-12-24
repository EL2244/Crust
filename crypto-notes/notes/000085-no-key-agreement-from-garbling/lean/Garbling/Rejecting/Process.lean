import Garbling.Rejecting.Actions
import Garbling.Rejecting.Independence

/-!
# The imagined conversation (Section 6.1)

A party's *seed* consists of its coins and a table. In place of the history, the public state records what the history
is used for: the view that each seed would have led to, and whether that seed would have made the same announcements.
-/

noncomputable section
namespace Garbling.Rejecting
open Cryptography Classical

namespace Setting
variable (σ : Setting)

/-- The threshold for evaluations. -/
def ε : ℝ := 1 / (σ.n : ℝ) ^ 3

/-- The threshold for hashes and garblings. -/
def η : ℝ := σ.ε / (4 * σ.n)

abbrev table : Law Table := tableOn .rejecting (queriesUpTo σ.L)

/-- A party's initial memory, with a table. -/
abbrev Seed : Type := σ.C.Mem × Table

def seedLaw (p : Party) : Law σ.Seed := (σ.C.start p).prod σ.table

/-- All the randomness of an execution: the table and the coins of both parties. -/
abbrev Sample : Type := Table × (Party → σ.C.Mem)

def samples : Law σ.Sample := σ.table.prod (Law.pi σ.C.start)

theorem one_le_n : (1 : ℝ) ≤ σ.n := by exact_mod_cast σ.n_pos

theorem ε_pos : 0 < σ.ε := by have := σ.one_le_n; unfold ε; positivity

theorem ε_le_one : σ.ε ≤ 1 := by
  have := σ.one_le_n
  exact (div_le_one (by positivity)).2 (one_le_pow₀ this)

theorem η_pos : 0 < σ.η := by have := σ.one_le_n; have := σ.ε_pos; unfold η; positivity

theorem n_mul_η : σ.n * σ.η = σ.ε / 4 := by
  have : (σ.n : ℝ) ≠ 0 := by linarith [σ.one_le_n]
  unfold η; field_simp

theorem η_le : σ.η ≤ σ.ε / 4 := by nlinarith [σ.n_mul_η, σ.one_le_n, σ.η_pos]

end Setting

variable {σ : Setting}

def seedOf (ω : σ.Sample) (p : Party) : σ.Seed := (ω.2 p, ω.1)

/-- The public state. -/
structure State (σ : Setting) where
  board : Board σ
  /-- The view that a party would now have, if it had started from this seed. -/
  view : Party → σ.Seed → View σ
  /-- With this seed, the party would have announced what it did announce. -/
  fits : Party → σ.Seed → Prop

namespace State
variable (S : State σ)

/-- The seed makes the recorded announcements, and its table agrees with the board. -/
def Consistent (p : Party) (s : σ.Seed) : Prop := S.fits p s ∧ S.board.pub.TrueOf s.2

/-- The law of a party's seed, given that it is consistent with the state. -/
def seeds (p : Party) : Law σ.Seed := (σ.seedLaw p).cond (S.Consistent p)

/-- The paper's `α` and `β`. -/
def law (p : Party) : Law (View σ) := (S.seeds p).map (S.view p)

def HoldsPlain (w : View σ) (q : Query) : Prop := S.board.pub.HoldsPlain w.known q

/-- Given that the views are disjoint, `p` holds the hash or garbling `q` with probability above `η`. -/
def Heavy (p : Party) (q : Query) : Prop :=
  σ.η * jointly S.HoldsPlain S.law p (fun _ => True) < jointly S.HoldsPlain S.law p (S.HoldsPlain · q)

/-- The probability that `p` holds the evaluation of `e`. -/
def weight (p : Party) (e : GarbledPair) : ℝ := (S.law p).pr fun w => S.board.pub.HoldsEval w.known e

/-- The order of business: heavy hashes and garblings, then a shortest heavy evaluation, then the next round. -/
def Allows : Action → Prop
  | .learn p q => S.Heavy p q
  | .examine p e => (∀ p q, ¬S.Heavy p q) ∧ σ.ε ≤ S.weight p e ∧
      ∀ p' e', e'.shape.u < e.shape.u → S.weight p' e' < σ.ε
  | .turn => (∀ p q, ¬S.Heavy p q) ∧ (∀ p e, S.weight p e < σ.ε) ∧ S.board.msgs.length < σ.n
  | .stop => (∀ p q, ¬S.Heavy p q) ∧ σ.n ≤ S.board.msgs.length

/-- There is always something to do, if only to stop. -/
theorem exists_allows : ∃ act, S.Allows act := by
  by_contra none
  have quiet (p q) : ¬S.Heavy p q := fun h => none ⟨.learn p q, h⟩
  have light (u : ℕ) : ∀ p e, e.shape.u < u → S.weight p e < σ.ε := by
    induction u with
    | zero => simp
    | succ u ih =>
      exact fun p e he => not_le.1 fun h => none ⟨.examine p e, quiet, h, fun p' e' lt => ih p' e' (by omega)⟩
  rcases Nat.lt_or_ge S.board.msgs.length σ.n with h | h
  · exact none ⟨.turn, quiet, fun p e => light _ p e (Nat.lt_succ_self _), h⟩
  · exact none ⟨.stop, quiet, h⟩

/-- The next action. It is a function of the state, and so Eve knows it. -/
def action : Action := S.exists_allows.choose

theorem allows_action : S.Allows S.action := S.exists_allows.choose_spec

def actor : Party := S.board.actor S.action

/-- What the acting party announces if its seed is `s`. -/
def news (s : σ.Seed) : News σ := S.board.reply S.action (S.view S.actor s) s.2

/-- The state after the acting party has announced `news`. -/
def next (news : News σ) : State σ where
  board := S.board.post news
  view p s := if p = S.actor then S.board.perform S.action (S.view p s) s.2 else S.view p s
  fits p s := S.fits p s ∧ (p = S.actor → S.news s = news)

/-- At the start both parties have asked the garblings of small shape, and `pub` lists the answers. -/
def initial (σ : Setting) (pub : Pub) : State σ where
  board := ⟨pub, []⟩
  view _ s := ⟨s.1, (smallQueries σ.n).toList.map fun q => (q, s.2 q)⟩
  fits _ s := pub.TrueOf s.2

theorem exists_holds_of_heavy {S : State σ} {p : Party} {q : Query} (h : S.Heavy p q) :
    ∃ w ∈ (S.law p).support, S.HoldsPlain w q := by
  by_contra none
  have zero : jointly S.HoldsPlain S.law p (S.HoldsPlain · q) ≤ 0 :=
    Law.ex_le_const_support _ fun w hw => (ite_eq_right fun held => none ⟨w, hw, held⟩).le
  have nonneg : 0 ≤ jointly S.HoldsPlain S.law p fun _ => True := Law.ex_nonneg _ _ fun w => by simp [Law.pr_nonneg]
  exact absurd (lt_of_lt_of_le h zero) (not_lt.2 (mul_nonneg σ.η_pos.le nonneg))

theorem permits_action : S.board.Permits S.action := by
  have h := S.allows_action
  cases act : S.action <;> rw [act] at h
  · obtain ⟨_, _, held⟩ := exists_holds_of_heavy h
    exact held.1
  · obtain ⟨_, held⟩ := Law.exists_of_pr_pos _ (σ.ε_pos.trans_le h.2.1)
    exact ⟨held.1, held.2.1⟩
  · exact h.2.2
  · exact h.2

end State

/-- The garblings of small shape, with their table entries. -/
def smallEntries (n : ℕ) (H : Table) : Pub := fun q => if q ∈ smallQueries n then some (H q) else none

/-- The state after `t` actions. -/
def state (ω : σ.Sample) : ℕ → State σ
  | 0 => .initial σ (smallEntries σ.n ω.1)
  | t + 1 => (state ω t).next ((state ω t).news (seedOf ω (state ω t).actor))

/-- The view of `p` after `t` actions. -/
def viewAt (ω : σ.Sample) (t : ℕ) (p : Party) : View σ := (state ω t).view p (seedOf ω p)

variable (ω : σ.Sample) (t : ℕ)

theorem board_succ : (state ω (t + 1)).board =
    (state ω t).board.post ((state ω t).board.reply (state ω t).action (viewAt ω t (state ω t).actor) ω.1) := rfl

theorem viewAt_succ_actor : viewAt ω (t + 1) (state ω t).actor =
    (state ω t).board.perform (state ω t).action (viewAt ω t (state ω t).actor) ω.1 := ite_eq_left rfl

theorem viewAt_succ_other : viewAt ω (t + 1) (state ω t).actor.other = viewAt ω t (state ω t).actor.other :=
  ite_eq_right (Party.other_ne _)

end Garbling.Rejecting
