import Vrf.Hash.Audit.Statement.Scheme
import Vrf.Hash.Bias.Statement.Schemes
/-! # Bias of an audited key

The salt follows the heads and is part of the key, so it acts on all outputs as a beacon does. -/
noncomputable section
namespace Vrf.Hash.Audit
open Classical Common Quantum Quantum.Textbook Vrf.Core
variable {X Msg : Type} {k : Kind} (e : Pt k Half Msg ↪ X)
/-- n inputs with proofs. -/
abbrev Claims (k : Kind) (Msg : Type) (n : ℕ) := Fin n → (k.Pos × Msg) × k.Proof
/-- **Bias.** The owner registers, and the outputs that V accepts under the audited key hold a list wanted for that key. -/
def shows (V : Check X k Half Msg) (W : k.Key Half → List ((k.Pos × Msg) × Node) → Prop) {n : ℕ} (E : Env X (Nodes X))
    (A : Owner X k Half (Claims k Msg n)) : ℝ :=
  E.Pr ((desk (oracle e) fun pk l => Bias.Holds (W pk) <$> Bias.accepted ⟨_, _, Node, _, V⟩ (fun _ => some pk) l).run A ())
/-- One registration. A random function holds a wanted list with chance at most ε, and c counts the checks of the n proofs.
The hashes that build the tree are not counted. Controls take one half alone. -/
def Fair [Fintype Msg] (V : Check X k Half Msg) (join : Prop → Prop → Prop := And) : Prop :=
  ∀ (n : ℕ) W (ε : ℝ), 0 ≤ ε → (∀ pk, pr (unif (k.Pos × Msg → Node)) (Bias.Meets (W pk)) ≤ ε) →
  let c : ℝ := n * (k.L + k.h + 2) + 1
  join (∀ A (q : ℕ), Law.Calls Sum.isLeft (A ()) q → let N := q + c
      shows e V W (n := n) (rom X) A ≤ ε + 2 * N / 2 ^ 128 + 3 * N * (N + 2 ^ k.h) / 2 ^ 256)
    <| ∀ (A : Attacker ..) (q d h : ℕ), A.Caps Sum.isLeft 1 q d h → let N := q + h + c
      let x := (√ε + N * √(30 * (N + 2 ^ k.h) / 2 ^ 256) + 2 * √(N / 2 ^ 128)) ^ 2
      shows e V W (n := n) (rom X) A.shadow ≤ work q d (h + c) / 2 ^ 128 + x ∧
      (d ≤ q → shows e V W (n := n) (rom X) A.shadow ≤ 4 * N ^ 2 / 2 ^ 128 + x)
/-- The scheme with the registrar's salt. -/
abbrev drawn := scheme e fun _ => sample (unif Half)
def Unbiased : Prop := ∀ (X Msg : Type) [Fintype Msg] k (e : Pt k Half Msg ↪ X), Fair e (drawn e).verify
/-- At 2^20 slots and ε = 2^-40, the bounds stay below 2^-26 for 2^100 classical calls and 2^-5 for 2^60 quantum calls. -/
def Small : Prop := (1 / 2 ^ 40 + 2 * 2 ^ 100 / 2 ^ 128 + 3 * 2 ^ 100 * (2 ^ 100 + 2 ^ 20) / 2 ^ 256 : ℝ) < 1 / 2 ^ 26 ∧
  4 * (2 ^ 60) ^ 2 / 2 ^ 128 + (√(1 / 2 ^ 40) + 2 ^ 60 * √(30 * (2 ^ 60 + 2 ^ 20) / 2 ^ 256) + 2 * √(2 ^ 60 / 2 ^ 128)) ^ 2 <
    (1 / 2 ^ 5 : ℝ)
end Vrf.Hash.Audit
