import Garbling.Blind.World

/-!
# The quantities that the analysis follows

Some risks are not paid for in the step that creates them. We measure them by functions of the state, and Eve's loss
from a state is bounded by a combination of these.

* `Φ` and `Ψ` are the potentials of Definition A.19, which show that the parties avoid deferred queries. Where the paper
  takes a random party, we add over the two.
* `Γ` is the probability that both parties have reserved the same deferred query. It pays for examining such queries
  (Lemma A.11).
* `slack` is how many more of the parties' entries can become programmed. It shows that a polynomial number of
  programming steps exhausts the evaluations that they hold (the closing step in Lemma A.12).

`Ready` and `Decoupled` describe the states between steps, and take the place of Lemma A.10.
-/

noncomputable section
namespace Garbling.Blind
open Cryptography Classical

variable {σ : Setting}

namespace Board
variable (B : Board σ)

/-- The probability that the remaining rounds make a query of `X`, if Alice's view is `a` and Bob's is `b`. -/
def hit (a b : View σ) (X : Query → Prop) : ℝ := σ.table.pr fun H => ∃ q ∈ B.future (Party.alice.pair a b) H, X q

/-- The paper's `ψ_S(Y, X)`: the expected number, cut off at 1, of the `d²` pairs of views in `Y` whose remaining rounds
make a query of `X`. -/
def ψ {d : ℕ} (Y : Party × Fin d → View σ) (X : Query → Prop) : ℝ :=
  min 1 (∑ i, ∑ j, B.hit (Y (.alice, i)) (Y (.bob, j)) X)

/-- How many more entries of the view's list can become programmed. -/
def slack (w : View σ) : ℕ := if w.alive then σ.n - (B.prog.filter fun e => .eval e ∈ w.list).card else 0

end Board

namespace State
variable (S : State σ) (d : ℕ) (ε : ℝ)

/-- `d` independent views of each party. -/
def sample : Law (Party × Fin d → View σ) := Law.pi fun i => S.law i.1

/-- The set `V` of queries that are too heavy for a decoupling step, and not yet deferred. -/
def heavy : Finset Query := (queriesUpTo σ.n).filter fun q => q ∉ S.board.deferred ∧ ∃ p, ε < S.weight p q

/-- The set `X(w)` of queries that the view holds and that are neither deferred nor heavy. -/
def lightlyHeld (w : View σ) (q : Query) : Prop := S.board.Holds w q ∧ q ∉ S.board.deferred ∧ ∀ p, S.weight p q ≤ ε

/-- The potential. Roughly, it is the probability that one of `d²` continuations makes a query that an independent view
holds. -/
def Φ : ℝ := ∑ p, (S.law p).ex fun w => (S.sample d).ex fun Y => S.board.ψ Y (S.lightlyHeld ε w)

/-- Roughly, this is the number of distinct heavy queries that `d²` continuations make. -/
def Ψ : ℝ := ∑ q ∈ S.heavy ε, (S.sample d).ex fun Y => S.board.ψ Y (· = q)

/-- The probability that the parties have reserved a common query that is not public. -/
def Γ : ℝ := S.views.pr fun v => ∃ q, ¬S.board.Public q ∧ ∀ p, q ∈ (v p).reserved

/-- The expected slack of the two parties together. It is at most `2 n`. -/
def slack : ℝ := ∑ p, (S.law p).ex fun w => S.board.slack w

/-- The expected number of parties who hold an evaluation of `W`. -/
def holding (W : Finset GarbledPair) : ℝ := ∑ p, (S.law p).pr fun w => ∃ e ∈ W, S.board.Holds w (.eval e)

/-- A state between steps, after `i` messages, with at most `k` programmed evaluations and with weights of at most `ε`
on the queries that are not deferred. -/
structure Ready (i k : ℕ) (ε : ℝ) : Prop where
  proper : S.Proper
  settled : S.board.Settled
  round : S.board.msgs.length = i
  prog : S.board.prog.card ≤ k
  light : ∀ p, S.Light p ε

/-- A state at the end of a decoupling step (Lemma A.10(c)). All that is still heavy is a set `W` of evaluations that
have not been programmed. -/
structure Decoupled (W : Finset GarbledPair) (ε₁ ε₂ : ℝ) : Prop where
  /-- The evaluations of `W` can be programmed. -/
  fresh : ∀ e ∈ W, e ∉ S.board.prog ∧ ¬S.board.Public (.eval e) ∧ (Query.eval e).length ≤ σ.n
  plain : ∀ p, ∀ q ∉ S.board.deferred, S.board.Plain q → S.weight p q ≤ ε₁
  rest : ∀ p, ∀ e ∉ W, .eval e ∉ S.board.deferred → S.weight p (.eval e) ≤ ε₂
  /-- Programming them makes no view run a circuit twice. -/
  once : ∀ p, ∀ w ∈ (S.law p).support, ¬S.board.RunsTwice w W

variable {S}

theorem Γ_nonneg (S : State σ) : 0 ≤ S.Γ := Law.pr_nonneg _ _

theorem Γ_abortIf (bad : Party → View σ → Prop) : (S.abortIf bad).Γ =
    S.views.pr fun v => ∃ q, ¬S.board.Public q ∧ ∀ p, ¬bad p (v p) ∧ q ∈ (v p).reserved := by
  simp only [Γ, views, abortIf, Law.pi_map, Law.pr_map, View.mem_reserved_abortIf]

theorem Γ_abortIf_le (bad : Party → View σ → Prop) : (S.abortIf bad).Γ ≤ S.Γ :=
  (Γ_abortIf bad).le.trans (Law.pr_mono _ fun _ ⟨q, secret, all⟩ => ⟨q, secret, fun p => (all p).2⟩)

end State

end Garbling.Blind
