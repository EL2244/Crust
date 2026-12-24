import Vrf.Hash.Audit.Statement.Salted
/-! # Bias under the hashed salt, where the hashes of narrow trees do not pay ε -/
noncomputable section
namespace Vrf.Hash.Audit.Salted
open Classical Common Quantum Quantum.Textbook Vrf.Core
variable {X Msg : Type} {k : Kind} (e : Pt k Node Msg ↪ X)
/-- The points that are no node of a narrow tree. -/
def outside (x : X) : Bool := decide (¬ ∃ s a y, e (.narrow s a y) = x)
/-- Classical calls, q in all and w of them outside the narrow trees. The factor on ε counts w, the hash of the heads, and
the way of each proof to its head, the salt and the output. N is that of `Fair`. -/
def Spared : Prop := ∀ (X Msg : Type) [Fintype Msg] k (e : Pt k Node Msg ↪ X) (n : ℕ) W (ε : ℝ) A (q w : ℕ), 0 ≤ ε →
  (∀ pk, ¬ W pk [] ∧ pr (unif (k.Pos × Msg → Node)) (Bias.Meets (W pk)) ≤ ε) → Law.Calls All A q → Law.Calls (outside e) A w →
  let N : ℝ := q + 2 ^ (k.h + 2) + n * (k.L + k.h + 2) + 2 * k.h + 4
  shows e (hashed e).verify W (n := n) (rom X) A ≤ (w + 1 + n * (k.L + 2)) * ε + N / 2 ^ 128 + (2 ^ k.h + 2) * N ^ 2 / 2 ^ 256
/-- One proof from a table of 2^20 slots, with up to 2^99 calls: (w + 4) ε + 2^-27. -/
def SparedPage : Prop := ∀ (X Msg : Type) [Fintype Msg] (e : Pt (.table 20 (by decide)) Node Msg ↪ X) W (ε : ℝ) A (q w : ℕ), 0 ≤ ε →
  (∀ pk, ¬ W pk [] ∧ pr (unif ((Kind.table 20 (by decide)).Pos × Msg → Node)) (Bias.Meets (W pk)) ≤ ε) →
  Law.Calls All A q → Law.Calls (outside e) A w → q ≤ 2 ^ 99 →
  shows e (hashed e).verify W (n := 1) (rom X) A ≤ (w + 4) * ε + 1 / 2 ^ 27
end Vrf.Hash.Audit.Salted
