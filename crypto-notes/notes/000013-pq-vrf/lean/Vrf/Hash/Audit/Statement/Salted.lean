import Vrf.Hash.Audit.Statement.Bias
/-! # Bias of a key whose salt is the hash of its heads

The owner draws the salt again with each hash of new heads, so the bound is that for any key. -/
noncomputable section
namespace Vrf.Hash.Audit.Salted
open Classical Common Quantum Quantum.Textbook Vrf.Core
variable {X Msg : Type} {k : Kind} (e : Pt k Node Msg ↪ X)
/-- **Bias.** The owner shows its heads and n proofs. Anyone repeats the audit, and the outputs that V accepts under the key
hold a list wanted for that key. -/
def shows (V : Check X k Node Msg) (W : k.Key Node → List ((k.Pos × Msg) × Node) → Prop) {n : ℕ} (E : Env X (Nodes X))
    (A : Prog X (Nodes X) (Str k.own × k.Heads × Claims k Msg n)) : ℝ :=
  E.Pr do
    let (ρ, v, l) ← A; let pk ← oracle e (.heads v) >>= audit (oracle e) ρ v
    Bias.Holds (W pk) <$> Bias.accepted ⟨_, _, Node, _, V⟩ (fun _ => some pk) l
/-- Classical calls. A random function holds a wanted list with chance at most ε. N counts the owner's calls, two trees and
the checks of the n proofs. -/
def Fair [Fintype Msg] (V : Check X k Node Msg) : Prop := ∀ (n : ℕ) W (ε : ℝ) A (q : ℕ), 0 ≤ ε →
  (∀ pk, ¬ W pk [] ∧ pr (unif (k.Pos × Msg → Node)) (Bias.Meets (W pk)) ≤ ε) → Law.Calls All A q →
  let N : ℝ := q + 2 ^ (k.h + 2) + n * (k.L + k.h + 2) + 2 * k.h + 4
  shows e V W (n := n) (rom X) A ≤ N * ε + N / 2 ^ 128 + (2 ^ k.h + 2) * N ^ 2 / 2 ^ 256
/-- The scheme with the hashed salt. -/
abbrev hashed := scheme e fun v => oracle e (.heads v)
def Unbiased : Prop := ∀ (X Msg : Type) [Fintype Msg] k (e : Pt k Node Msg ↪ X), Fair e (hashed e).verify
end Vrf.Hash.Audit.Salted
