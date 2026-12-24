import Vrf.Hash.Audit.Statement
import Vrf.Hash.Bias.Statement.Schemes
/-! # Bias under a deadline

The owner sees the beacon before it registers, so it may try several keys. Only the calls before the deadline buy tries. -/
noncomputable section
namespace Vrf.Hash.Audit.Timed
open Classical Common Quantum Quantum.Textbook Vrf.Core
variable {X Y Acc B S In N Msg : Type} {h : ℕ}
/-- The salt (account and beacon) and the root. -/
abbrev Key (Acc B N : Type) := (Acc × B) × N
abbrev Input (h : ℕ) (Msg : Type) := Fin (2 ^ h) × Msg
/-- Nodes of the tree under a salt, and outputs, which hash the key, the input and the secret. -/
abbrev Points (Acc B S In N Msg : Type) (h : ℕ) := (Acc × B) × Addr × In ⊕ Key Acc B N × Input h Msg × S
abbrev Check (X Y Acc B S N Msg : Type) (h : ℕ) := Key Acc B N → Input h Msg → S × List N → Prog X (fun _ => Y) (Option Y)
variable (e : Points Acc B S In N Msg h ↪ X) (π : Y → N) (lift : S ↪ In) (join : N × N ↪ In)
def th (s : Acc × B) (a : Addr) (x : In) : Prog X (fun _ => Y) N := π <$> call (e (.inl (s, a, x)))
/-- A proof is a secret and a path. -/
def verify : Check X Y Acc B S N Msg h := fun pk i w => do
  if ← accepts (th e π pk.1) join h pk.2 i.1 (lift w.1, w.2) then some <$> call (e (.inr (pk, i, w.1))) else pure none
/-- An account, and n inputs with proofs. -/
abbrev Claims (Acc S N Msg : Type) (h n : ℕ) := Acc × (Fin n → Input h Msg × S × List N)
abbrev Owner (X Y Acc B N α : Type) := Unit → Prog _ (Two (fun _ : X => Y) (Step.Reply (Acc := Acc) (N := N) B)) α
variable [Fintype Y] [Nonempty Y] [Fintype Msg]
/-- The run of `deadline`, with another last step. The outputs that V accepts under the key of one account hold a list
wanted for that key. -/
def game (V : Check X Y Acc B S N Msg h) (W : Key Acc B N → List (Input h Msg × Y) → Prop) (χ : PMF B) (q₀ n : ℕ) :
    Code Unit (Two (fun _ : X => Y) (Step.Reply (Acc := Acc) (N := N) B)) (Claims Acc S N Msg h n) Unit (fun _ : X => Y) Prop :=
  { deadline (th e π) lift join χ h q₀ with
    last | (a, l), (some b, some r, m) =>
            (fun L => m ≤ q₀ ∧ Bias.Holds (W ((a, b), r a)) L) <$> Bias.accepted ⟨_, _, Y, _, V⟩ (fun _ => some ((a, b), r a)) l
         | _, _ => pure False }
/-- **Bias.** -/
def shows (V : Check X Y Acc B S N Msg h) (W : Key Acc B N → List (Input h Msg × Y) → Prop) (χ : PMF B) (q₀ n : ℕ)
    (A : Owner X Y Acc B N (Claims Acc S N Msg h n)) : ℝ :=
  (Env.random fun _ : X => unif Y).Pr ((game e π lift join V W χ q₀ n).run A ())
/-- Classical calls, q in all, and any number of accounts. A random function holds a wanted list with chance at most ε, and
a node or the beacon is guessed with chance at most μ. -/
def Fair (V : Check X Y Acc B S N Msg h) : Prop := ∀ W χ (q₀ n q : ℕ) (ε μ : ℝ) A, 0 ≤ ε →
  (∀ pk, ¬ W pk [] ∧ pr (unif (Input h Msg → Y)) (Bias.Meets (W pk)) ≤ ε) → Spread χ μ → Spread ((unif Y).map π) μ →
  Law.Calls Sum.isLeft (A ()) q → shows e π lift join V W χ q₀ n A ≤ q₀ * ε + q₀ ^ 2 / 2 * μ + (q + n * (h + 2)) * μ
def Unbiased : Prop := ∀ (X Y Acc B S In N Msg : Type) [Fintype Y] [Nonempty Y] [Fintype Msg] [Fintype S] [Nonempty S] (h : ℕ)
  (e : Points Acc B S In N Msg h ↪ X) (π : Y → N) lift join, h ≤ 31 → Fair e π lift join (verify e π lift join)
/-- Nodes of 192 bits, a beacon of 256 bits, 2^20 slots and 2^80 hashes before the deadline. -/
def Unbiased192 : Prop := ∀ (X Acc Msg : Type) [Fintype Msg] (e : Points Acc Node Half (Half ⊕ Str 24 × Str 24) (Str 24) Msg 20 ↪ X)
  W (n q : ℕ) (ε : ℝ) A, 0 ≤ ε → (∀ pk, ¬ W pk [] ∧ pr (unif (Input 20 Msg → Node)) (Bias.Meets (W pk)) ≤ ε) →
  Law.Calls Sum.isLeft (A ()) q → shows e (cut 24 ·) .inl .inr (verify e (cut 24 ·) .inl .inr) W (unif Node) (2 ^ 80) n A ≤
    2 ^ 80 * ε + 1 / 2 ^ 33 + (q + 22 * n) / 2 ^ 192
end Vrf.Hash.Audit.Timed
