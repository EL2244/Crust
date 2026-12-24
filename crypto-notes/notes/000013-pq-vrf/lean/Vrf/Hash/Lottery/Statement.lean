import Vrf.Hash.Secrecy.Statement
import Vrf.Hash.Lottery.Statement.Fixed
import Vrf.Hash.Lottery.Statement.Simulator
import Vrf.Hash.Lottery.Statement.Broken
/-! # The spend-on-win lottery (d-hash, Theorem 3)

Law has the law of the schedule and the table, Fixed the claims under each hash, Games those with a random oracle, and
Simulator the step from the secrecy of chain trees. This file puts in the chain tree's bound and the page's numbers. -/
noncomputable section
namespace Vrf.Hash.Lottery
open Classical Common Quantum Quantum.Textbook
variable {X : Type} (T : Terms) {n : ℕ} (e : Point Node Node Draw ↪ X) (account : Fin n → Node)
/-- The simulator of the lottery on that of the chain tree. -/
def Terms.named : Terms.Sim X n := T.sim e account (Secrecy.chainLayout e T.shape n false).sim
/-- The real and the ideal game differ by at most b q d h, for q quantum hashes in d layers and h classical ones. -/
def Terms.Near (b : ℕ → ℕ → ℕ → ℝ) : Prop := ∀ A q d h, Delay.Plays Sum.isLeft q d h A →
  |T.real e account A - (T.named e account).ideal T A| ≤ b q d h
/-- **Secrecy.** δ counts the secrets, and the last terms pay for values that coincide and for rounding. Requests are free. -/
def Hidden : Prop := ∀ (X : Type) (T : Terms) (n : ℕ) (e : Point Node Node Draw ↪ X) (account : Fin n → Node),
  let δ : ℝ := n * 2 ^ T.h * T.shape.L / 2 ^ 256
  (T.named e account).Still T 1 ∧ T.Near e account fun q d h => 2 * √(q * d * δ) + h * δ +
    (n * (2 ^ T.h * (T.shape.L + 2) + 1)) ^ 2 / 2 ^ 257 + n * T.slots * T.slip
/-- The rows of the table: the bytes of a ticket, and the bounds with up to 2^40 owners. -/
def Page : Prop := [oneBeacon, oneChain, eightChains, sixteenChains].map (32 + 32 * ·.h) = [32, 32, 128, 160] ∧
  ∀ T ∈ [oneBeacon, oneChain, eightChains, sixteenChains], T.slots * T.slip < 2 ^ (-193 : ℤ) ∧
  T.checks < 2 ^ 21 ∧ (∀ (X : Type) (e : Point Node Node Draw ↪ X) A, T.errs e A ≤ 2 ^ (-200 : ℤ)) ∧
  ∀ (X : Type) (n : ℕ) (e : Point Node Node Draw ↪ X) (account : Fin n → Node), n ≤ 2 ^ 40 →
    T.Near e account fun q d h => 2 * √(q * d) / 2 ^ 64 + h / 2 ^ 128 + 2 ^ (-140 : ℤ)
end Vrf.Hash.Lottery
