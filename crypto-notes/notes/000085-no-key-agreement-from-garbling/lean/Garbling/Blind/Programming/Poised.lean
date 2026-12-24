import Garbling.Blind.Powers
import Garbling.Blind.Programming.Slack
import Garbling.Blind.Programming.Updates

/-!
# The states inside a programming step

A programming step has three parts. Deferring (P1) makes a state *poised*, publishing (P2) also makes it *prepared*, and
the programming runs (P3) make it ready for the next decoupling step. This file says what these words mean, and which
quantity each part has to keep from growing.
-/

noncomputable section
namespace Garbling.Blind.State
open Cryptography Classical

variable {σ : Setting} (S : State σ)

/-- The evaluations `W` are about to be programmed, and those of them that were too heavy have been deferred. There have
been `i` messages, and there will be at most `k` programmed evaluations. -/
structure Poised (W : Finset GarbledPair) (i k : ℕ) : Prop where
  proper : S.Proper
  round : S.board.msgs.length = i
  prog : (S.board.prog ∪ W).card ≤ k
  card : W.card ≤ σ.n ^ 390
  ready : S.board.Programmable W
  /-- The queries that have just been deferred belong to `W`. -/
  settled : (S.board.program W).Settled
  /-- No circuit will get a second turn. -/
  once : ∀ p, ∀ w ∈ (S.law p).support, ¬S.board.RunsTwice w W
  /-- Hashes and garblings are as light as the decoupling step left them, -/
  plain : ∀ p q, q.IsPlain → S.weight p q ≤ σ.ε₁
  /-- and so are the evaluations outside `W`. -/
  rest : ∀ p, ∀ e ∉ W, .eval e ∉ S.board.deferred → S.weight p (.eval e) ≤ σ.ε₂
  /-- Everything that is not deferred is light enough for the next decoupling step. -/
  light : ∀ p, S.Light p σ.ε₄
  /-- Even a deferred evaluation of `W` is seldom in a list. -/
  listed : ∀ p, ∀ e ∈ W, (S.law p).pr (.eval e ∈ ·.list) ≤ σ.ρ

/-- The probability that the programming runs of a party draw the query. -/
def drawChance (W : Finset GarbledPair) (p : Party) (q : Query) : ℝ :=
  (S.law p).ex fun w => σ.table.pr (q ∈ S.board.draws w W ·)

/-- The programming runs are unlikely to draw any given query. -/
def Prepared (W : Finset GarbledPair) : Prop := ∀ p q, S.drawChance W p q ≤ σ.ε₃

/-- The part of Eve's loss that depends on the state. Its three terms pay for the deferred queries that the parties will
fail to foresee, for those that both have reserved, and for the aborts that close the epoch. The prices `a` and `c` are
chosen in `Blind/Epoch`. -/
def loss (a c : ℝ) (W : Finset GarbledPair) : ℝ := a * S.Φ σ.d σ.ε₄ + S.Γ / σ.ε₅ + c * S.slackAfter W

theorem loss_nonneg (t : σ.Tuned) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (W : Finset GarbledPair) : 0 ≤ S.loss a c W :=
  add_nonneg (add_nonneg (mul_nonneg ha S.Φ_nonneg) (div_nonneg (Law.pr_nonneg _ _) (t.inv_pos _).le))
    (mul_nonneg hc slackAfter_nonneg)

end Garbling.Blind.State
