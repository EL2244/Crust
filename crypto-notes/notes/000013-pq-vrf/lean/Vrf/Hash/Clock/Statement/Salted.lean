import Vrf.Hash.Clock.Statement.JoinedTable
/-! # Keys of 48 bytes: one salt for the VRF and the signing keys

The key is the salt of the signing keys and the root, as in ref.py. The chain tree hashes the salt into its outputs. The
Merkle table also takes it as the salt of its leaves. -/
noncomputable section
namespace Vrf.Hash.Clock
open Classical Common Quantum Vrf.Core Vrf.Hash.Delay Vrf.Hash.Secrecy
variable {M : Type → Type _} [Monad M] {X Msg : Type}

namespace Joined
/-- The verifier of the chain tree under a key of 48 bytes. An output point holds the salt beside the message, so Hides and
Unique apply with such messages. -/
@[reducible] def salted (e : Spot (Half × Msg) ↪ X) (s : ChainTree.Shape) : Verifier X fun _ => Node :=
  ⟨Hash.Table.Key, s.Pos × Msg, Node, Proof, fun pk x π => verify (oracle e) s pk.root x.1 (pk.salt, x.2) π⟩
/-- **Bias** keeps its bounds if the owner also picks the salt. -/
def FairSalted : Prop := ∀ (X Msg : Type) [Fintype Msg] (e : Spot (Half × Msg) ↪ X) (s : ChainTree.Shape),
  Bias.Bounds (salted e s) (s.L + s.h + 2) (3 / 2 ^ 256)
end Joined

/-! ## The Merkle table under given salts
Only the keys differ from JoinedTable, so its claims on the verifier hold here. -/
namespace Given
open JoinedTable (Spot Name tree)
def key (H : Spot Msg → M Node) (h : ℕ) (sub : ℕ → Half) (salt : Half) (seed : Node) : M Hash.Table.Key := do
  pure (Fin.append salt (← node (JoinedTable.wide H) (JoinedTable.leaf H sub seed salt) h 0))
variable (e : Spot Msg ↪ X) (h : ℕ)
def keygen (sub : ℕ → Half) (salt : Half) : Calls X (Hash.Table.Key × Node × (ℕ → Half)) := do
  let seed ← sample (unif Node); let pk ← key (oracle e) h sub salt seed; pure (pk, seed, sub)
variable {n : ℕ} (sub : Fin n → ℕ → Half) (salt : Fin n → Half)
/-- The owner u has the salt u and the roots sub u. -/
@[reducible] def system (corrupt : Bool) : System X fun _ => Node :=
  { JoinedTable.system e h sub corrupt with
    start := (fun k : Fin n → Hash.Table.Key × Node × (ℕ → Half) => (fun u => (k u).1, fun u => ((k u).2, (k u).2))) <$>
      each n fun u => keygen e h (sub u) (salt u) }
def pk {h n : ℕ} (salt : Fin n → Half) (v : Fin n × Name h → Node) (u : Fin n) : Hash.Table.Key :=
  Fin.append (salt u) (v (u, tree h 1))
/-- The values of JoinedTable, where no point reads the value named salt. -/
def family : Family X (Fin n × Name h) (Fin n × Fin (2 ^ h) × Msg) Node where
  hashed | (_, .seed) | (_, .salt) => False | (_, .inner k) => k.1 ≠ 0 | _ => True
  rank := (JoinedTable.family e h sub).rank
  ins | .inl (_, .seed) | .inl (_, .salt) => ∅
      | .inl (u, .secret _) => {(u, .seed)}
      | .inl (u, .head c) => {(u, .secret c)}
      | .inl (u, .leaf c) => {(u, .head c)}
      | .inl (u, .inner k) => {(u, tree h (2 * k)), (u, tree h (2 * k + 1))}
      | .inr (u, c, _) => {(u, tree h 1), (u, .secret c)}
  point | .inl (_, .seed), _ | .inl (_, .salt), _ => e (.inl (.salt 0))
        | .inl (u, .secret c), v => e (.inl (.secret (v (u, .seed)) (ix c)))
        | .inl (u, .head c), v => e (.inl (.leaf (salt u) (ix c) (cut 16 (v (u, .secret c)))))
        | .inl (u, .leaf c), v => e (.inr (.join (v (u, .head c)) (sub u c)))
        | .inl (u, .inner k), v => e (.inr (.wide (v (u, tree h (2 * k))) (v (u, tree h (2 * k + 1)))))
        | .inr (u, c, m), v => e (.inl (.output (pk salt v u) (ix c) (ix 1) (cut 16 (v (u, .secret c))) m))
  pub := {i | (∃ c, i.2 = .leaf c) ∨ (∃ k, i.2 = .inner k) ∨ ∃ c, i.2 = .head c}
  good := Function.Injective
def layout (corrupt : Bool) : Layout (system e h sub salt corrupt) (Fin n × Name h) :=
  { JoinedTable.layout e h sub corrupt with F := family e h sub salt, pub := pk salt }
/-- **Secrecy** under distinct salts, with any roots. Both are fixed, so the roots may have been made under the salts. -/
def Hides : Prop := ∀ (X Msg : Type) (e : Spot Msg ↪ X) (h n : ℕ) (sub : Fin n → ℕ → Half) (salt : Fin n → Half) corrupt,
  h ≤ 32 → n ≤ 2 ^ 128 → Function.Injective salt →
    Secret (layout e h sub salt corrupt).sim (1 / 2 ^ 128) ((n * (4 * 2 ^ h + 2)) ^ 2 / 2 ^ 257)
def Opens : Prop := ∀ (Msg : Type) (g : Spot Msg → Node) (h : ℕ) sub salt seed c m, let pk := key (M := Id) g h sub salt seed
  pk.salt = salt ∧ JoinedTable.verify (M := Id) g h pk c m (JoinedTable.prove (M := Id) g h sub seed pk c) =
    some (Hash.Table.eval (M := Id) (g ∘ .inl) h seed pk c m)
end Given
end Vrf.Hash.Clock
