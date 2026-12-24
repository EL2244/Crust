import Vrf.Hash.ChainTree.Statement
import Vrf.Core.Statement.Reductions
/-! # Uniqueness of the chain tree and the Merkle table at the page's figures -/
noncomputable section
namespace Vrf.Hash
open Classical Common Quantum Vrf.Core
variable {X : Type}
/-- The page's figures for two proofs and for a fork, where N counts all queries and those of the reduction. -/
def TwoProofs {α : Type} (games : List ((Unit → Prog X (Nodes X) α) → ℝ)) (n : ℕ) : Prop := ∀ win ∈ games,
  (∀ A (q : ℕ), Law.Calls All (A ()) q → win A ≤ (q + n : ℝ) ^ 2 / 2 ^ 257) ∧
  ∀ (A : Attacker ..) (q d c : ℕ), A.Caps All 1 q d c → d ≤ q → win A.shadow ≤ 8 * (q + c + n : ℝ) ^ 3 / 2 ^ 256
/-- These hold for both schemes, and quantum adversaries play the games by Born's rule. -/
def TreeFigures : Prop := ∀ X Msg : Type,
  (∀ (e : Point Node Node Msg ↪ X) s, Judged (ChainTree.reopens e s) ∧
    TwoProofs [ChainTree.reopens e s (rom X), (ChainTree.scheme e s).forks (rom X)] (2 * (s.L + s.h) + 2)) ∧
  ∀ (e : Point Table.Key Half Msg ↪ X) h, Judged (Table.reopens e h) ∧
    TwoProofs [Table.reopens e h (rom X), (Table.scheme e h).forks (rom X)] (2 * (1 + h) + 2)
end Vrf.Hash
