import KeysThatCompose.Walk.Vote
import Shared.Cryptography.PublicKey.ProtocolRepetition

/-!
# Outcomes that two efficient parties produce

The walk is analyzed through the distribution of its outcome. A *realization* ties such a distribution to two parties
who really exchange messages. In the library's protocols the party `A` speaks first and holds the key that has to stay
secret, so `A` is the paper's Bob and `B` is its Alice.
-/

noncomputable section
namespace KeysThatCompose.Walk
open Complexity Cryptography

/-- The parties run in polynomial time, and can draw their secrets to any precision. -/
structure PProtocol {α : Type} (e : α → Tree) {A B M : α → Type} [∀ a, Coded (A a)] [∀ a, Coded (B a)]
    [∀ a, Coded (M a)] (P : ∀ a, Protocol (A a) (B a) (M a) F2) : Prop where
  secretA : PApprox e fun a => (P a).secretA
  secretB : PApprox e fun a => (P a).secretB
  sayA : PTime (ext e fun a => A a × List (M a)) fun p => (P p.1).sayA p.2.1 p.2.2
  sayB : PTime (ext e fun a => B a × List (M a)) fun p => (P p.1).sayB p.2.1 p.2.2
  keyA : PTime (ext e fun a => A a × List (M a)) fun p => (P p.1).keyA p.2.1 p.2.2
  keyB : PTime (ext e fun a => B a × List (M a)) fun p => (P p.1).keyB p.2.1 p.2.2

variable {W V : ℕ → Type} [∀ n, Coded (W n)] [∀ n, Bits (V n)]

/-- Two efficient parties who both know the input `w` exchange `R n` messages, and the outcome is distributed as
`run n w`. The messages consist of bits of Eve's view in that outcome, and of constants. -/
structure Realization (R : ℕ → ℕ) (run : ∀ n, W n → Law (Outcome (V n))) where
  {A B M : ℕ → Type}
  [codedA : ∀ n, Coded (A n)]
  [codedB : ∀ n, Coded (B n)]
  [codedM : ∀ n, Coded (M n)]
  [bitsM : ∀ n, Bits (M n)]
  [codedIdx : ∀ n, Coded (Idx (M n))]
  [zeroM : ∀ n, Zero (M n)]
  protocol : ∀ n, W n → Protocol (A n) (B n) (M n) F2
  efficient : PProtocol (ext enc W) fun p => protocol p.1 p.2
  space : PSpace enc M
  blank : PTime enc fun n => (0 : M n)
  count : PTime enc R
  messages : ∀ n w, (protocol n w).messages = R n
  /-- Message number `i`, given Eve's view. -/
  layout : ∀ n, V n → (i : ℕ) → M n
  wiring : ∀ n i, IsProj fun v => layout n v i
  outcome : ∀ n w, (protocol n w).outcome = (run n w).map fun r => (fun i => layout n r.1 i.val, r.2)

namespace Realization
attribute [instance] codedA codedB codedM bitsM codedIdx zeroM

variable {R N : ℕ → ℕ} {run : ∀ n, W n → Law (Outcome (V n))} (h : Realization R run)

theorem efficient_vote (hN : PTime enc N) : PProtocol (ext enc W) fun p => (h.protocol p.1 p.2).vote (Fin (N p.1)) := by
  obtain ⟨secretA, secretB, sayA, sayB, keyA, keyB⟩ := h.efficient
  have blank : PTime enc fun n => (0 : Fin (N n) → h.M n) := .lam (.fin hN) h.blank.weaken
  have silent : PTime enc fun n => (0 : Fin (N n) → F2) := .lam (.fin hN) (.const (0 : F2))
  have count := h.count
  constructor <;> simp only [majority, h.messages] <;> ptime

/-- The runs of a vote share their messages, and Bob's announcements follow at his next turn. -/
def voteLayout (n : ℕ) (view : Fin (N n) → V n × F2) (i : ℕ) : (Fin (N n) → h.M n) × (Fin (N n) → F2) :=
  if i < R n then (fun k => h.layout n (view k).1 i, 0) else (0, if i % 2 = 0 then fun k => (view k).2 else 0)

theorem isProj_voteLayout (n i : ℕ) : IsProj fun view => h.voteLayout (N := N) n view i := by
  have := h.wiring n i
  unfold voteLayout
  fun_prop

theorem outcome_vote (n : ℕ) (w : W n) : ((h.protocol n w).vote (Fin (N n))).outcome =
    (vote (run n w) (N n)).map fun r => (fun i => h.voteLayout n r.1 i.val, r.2) := by
  rw [Protocol.outcome_thenSend, Protocol.outcome_copies, h.outcome, Law.iid, Law.pi_map]
  simp only [vote, Law.bind_map, Law.map_map]
  refine Law.bind_congr _ fun key => Law.map_congr _ fun r => ?_
  refine Prod.ext ?_ rfl
  funext ⟨i, _⟩
  have := h.messages n w
  simp only [Protocol.extendView, voteLayout]
  split_ifs <;> first | rfl | omega

/-- If it is Bob's turn after a run, then the vote takes one more message. -/
def withVote (even : ∀ n, R n % 2 = 0) (hN : PTime enc N) :
    Realization (fun n => R n + 1) fun n w => vote (run n w) (N n) where
  protocol n w := (h.protocol n w).vote (Fin (N n))
  efficient := h.efficient_vote hN
  space := .prod (.arrow (.fin hN) h.space) (.cube hN)
  blank := .pair (.lam (.fin hN) h.blank.weaken) (.lam (.fin hN) (.const (0 : F2)))
  count := h.count.succ
  messages n w := by simp only [h.messages, even]
  layout := h.voteLayout
  wiring := h.isProj_voteLayout
  outcome := h.outcome_vote

end Realization
end KeysThatCompose.Walk
