import KeysThatCompose.Background.Groups

/-!
# Staircases

Both protocols of the paper are walks down a staircase. Alice has a secret bit. In each of the rounds `0, …, m` Bob
sends a request, which is real or a dummy, and Alice replies as her bit dictates. Her bit is hidden at the top and
public at the bottom, and Bob can *relay*: he turns her reply to a real request into a request for the next round that
is real if her bit is 1 and a dummy if it is 0.
-/

noncomputable section
namespace KeysThatCompose
open Complexity Cryptography

/-- A staircase with requests in `Q` and replies in `R`. In one round Bob uses coins in `K` and Alice coins in `A`. -/
structure Staircase (P K A Q R : Type) where
  /-- Bob's secret plan, which ties his real requests together. -/
  plan : Law P
  /-- His coins for a real request in a given round. -/
  real : P → ℕ → Law K
  /-- His coins for a dummy. -/
  dummy : ℕ → Law K
  ask : ℕ → K → Q
  /-- Alice's coins in a given round, given her bit. -/
  choices : ℕ → F2 → Law A
  reply : ℕ → A → Q → R
  /-- The request for round `j + 1`, made from Bob's coins and Alice's reply in round `j`, and the coins of a dummy. -/
  relay : (j : ℕ) → K → R → K → Q
  /-- The bit that Bob sees in the reply to his last real request. -/
  read : K → R → F2

namespace Staircase
variable {P K A Q R : Type} (St : Staircase P K A Q R) (m : ℕ)

/-- The request `q` in round `i`, with the reply of an Alice whose bit is `a`. -/
def exchange (i : ℕ) (a : F2) (q : Q) : Law (Q × R) := (St.choices i a).map fun c => (q, St.reply i c q)

/-- The transcript of the strategy Stop `j`: real requests up to round `j`, and dummies afterwards. -/
def stop (j : ℕ) (a : F2) : Law (Fin (m + 1) → Q × R) :=
  St.plan.bind fun p => Law.pi fun i : Fin (m + 1) =>
    (if i.val ≤ j then St.real p i else St.dummy i).bind fun k => St.exchange i a (St.ask i k)

/-- Relays are perfect, and Bob reads Alice's bit without error at the bottom. -/
structure IsExact : Prop where
  relay : ∀ p ∈ St.plan.support, ∀ j < m, ∀ a, ∀ k ∈ (St.real p j).support, ∀ c ∈ (St.choices j a).support,
    (St.dummy (j + 1)).map (St.relay j k (St.reply j c (St.ask j k))) =
      (if a = 1 then St.real p (j + 1) else St.dummy (j + 1)).map (St.ask (j + 1))
  read : ∀ p ∈ St.plan.support, ∀ a, ∀ k ∈ (St.real p m).support, ∀ c ∈ (St.choices m a).support,
    St.read k (St.reply m c (St.ask m k)) = a

end Staircase

/-- Both parties' coins can be drawn, and their messages computed, in polynomial time. -/
structure PStaircase {α : Type} (e : α → Tree) {P K A Q R : α → Type} [∀ a, Coded (P a)] [∀ a, Coded (K a)]
    [∀ a, Coded (A a)] [∀ a, Coded (Q a)] [∀ a, Coded (R a)] (St : ∀ a, Staircase (P a) (K a) (A a) (Q a) (R a)) :
    Prop where
  plan : PApprox e fun a => (St a).plan
  real : PApprox (ext e fun a => P a × ℕ) fun p => (St p.1).real p.2.1 p.2.2
  dummy : PApprox (ext e fun _ => ℕ) fun p => (St p.1).dummy p.2
  ask : PTime (ext e fun a => ℕ × K a) fun p => (St p.1).ask p.2.1 p.2.2
  choices : PApprox (ext e fun _ => ℕ × F2) fun p => (St p.1).choices p.2.1 p.2.2
  reply : PTime (ext e fun a => ℕ × A a × Q a) fun p => (St p.1).reply p.2.1 p.2.2.1 p.2.2.2
  relay : PTime (ext e fun a => ℕ × K a × R a × K a) fun p => (St p.1).relay p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
  read : PTime (ext e fun a => K a × R a) fun p => (St p.1).read p.2.1 p.2.2

end KeysThatCompose
