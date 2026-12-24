import Vrf.Hash.Signed.Statement
/-! # Forks and bias beside signing keys, for any number of requests

An owner of clocked keys has a last slot and a last key, so its hashes have a total that no number of requests exceeds. -/
noncomputable section
namespace Vrf.Hash.Signed
open Classical Common Quantum Clock Lottery
/-- S makes at most a hashes at the start and l in all its answers together. `left u m` says that m hashes serve all requests
from the state u on. -/
def Side.Lasts {I X : Type} (S : Side I X) (a l : ℕ) : Prop := ∃ left : S.σ → ℕ → Prop,
  (∀ i, Law.Calls (fun _ => true) (S.first i) a ∧ Leaves (left ·.2 l) (S.first i)) ∧
  ∀ c u m, left u m → Law.Spends (fun _ => true) (S.answer c u) m fun y j => left y.2 j
/-- The hashes of all moves to the next slot and of all keys that are tried. -/
def life (s : Shape) : ℕ := s.N * (2 * s.m + 1) + (s.m + s.m * 2 ^ (s.h - s.a)) * (s.tries + s.c.v * s.c.L + 2 ^ s.g)
def LifePriced : Prop := ∀ (I X Msg Pk Aux : Type) (s : Shape) (n c : ℕ) (e : Fin n → Clock.Point s (Pk × Msg) ↪ X)
  (other : I → Fin n → Calls X Aux) pk, (∀ i u, Law.Calls (fun _ => true) (other i u) c) →
  (signers e other pk).Lasts (n * (makes s + c)) (n * life s)
/-- Beside such a program, requests add nothing to the count. -/
def LifeBeside : Prop := ∀ (X Msg Pk : Type) (s : Shape) (T : Terms) (f : Hash.Point Node Node Draw ↪ X) (a l : ℕ)
  (S : Side Unit X) [∀ x, Nonempty (S.Reply x)] (E : Half → Clock.Point s (Pk × Msg) ↪ X) pk, S.Lasts a l →
  NoFork T f E pk S (a + l) 0 ∧ Unbiased T f E pk S (a + l) 0
/-- **The signed lottery of 514 B.** Each owner costs 2^28 hashes in all. For 2^36 owners and 2^64 hashes of the attacker, two
signed tickets fork with chance at most 2^-56 after any number of requests. -/
def LifePage : Prop := let T := oneBeacon; let s := eights 13
  ∀ (X Msg Pk : Type) (f : Hash.Point Node Node Draw ↪ X) (E : Half → Clock.Point s (Pk × Msg) ↪ X)
    (pk : Node × s.Roots → Pk) (n : ℕ) (ρ : Fin n → Half),
  let S := signers (fun u => E (ρ u)) (fun (_ : Unit) _ => (ChainTree.scheme f T.shape).keygen) fun y => pk (y.1.1, y.2)
  NoFork T f E pk S (n * 2 ^ 28) 0 ∧ Unbiased T f E pk S (n * 2 ^ 28) 0 ∧
  ∀ A (q d h r : ℕ), n ≤ 2 ^ 36 → q + h ≤ 2 ^ 64 → Side.Plays (fun _ => true) q d h r A → forks T f E pk S 2 A ≤ 1 / 2 ^ 56
end Vrf.Hash.Signed
