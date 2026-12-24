import Vrf.Core.Statement.Scheme
import Vrf.Hash.Statement.Model
/-! # The chain tree and the Merkle table as schemes

The oracle has the domain X and 32-byte answers, and e places the scheme's points in X. A key is made from a uniform seed. -/
noncomputable section
namespace Vrf.Hash
open Common Vrf.Core
variable {X Msg P : Type}
/-- The hash as calls of the oracle. -/
def oracle (e : P ↪ X) (p : P) : Prog X (fun _ => Node) Node := call (e p)
/-- The random oracle. -/
def rom (X : Type) : Env X fun _ => Node := .random fun _ => unif Node

@[reducible] def ChainTree.scheme (e : Point Node Node Msg ↪ X) (s : ChainTree.Shape) : Scheme X fun _ => Node where
  PK := Node
  SK := Node
  In := s.Pos × Msg
  Out := Node
  Proof := ChainTree.Proof
  Aux := Unit
  Leak := Unit
  keygen := do let seed ← sample (unif Node); let pk ← key (oracle e) s seed; pure (pk, seed)
  eval pk k x := some <$> eval (oracle e) s k pk x.1 x.2
  prove _ k x _ := (fun π => ((some π, ()), k)) <$> prove (oracle e) s k x.1
  verify pk x π := verify (oracle e) s pk x.1 x.2 π
/-- n owners. A proof shows its position and the earlier ones of its chain, on all messages. -/
abbrev ChainTree.users (e : Point Node Node Msg ↪ X) (s : ChainTree.Shape) (n : ℕ) (corrupt := false) : (scheme e s).Users :=
  { n, shows := fun x y => y.1.1 = x.1.1 ∧ y.1.2 ≤ x.1.2, corrupt }

@[reducible] def Table.scheme (e : Point Table.Key Half Msg ↪ X) (h : ℕ) : Scheme X fun _ => Node where
  PK := Key
  SK := Node
  In := Fin (2 ^ h) × Msg
  Out := Node
  Proof := Table.Proof
  Aux := Unit
  Leak := Unit
  keygen := do let seed ← sample (unif Node); let pk ← key (oracle e) h seed; pure (pk, seed)
  eval pk k x := some <$> eval (oracle e) h k pk x.1 x.2
  prove pk k x _ := (fun π => ((some π, ()), k)) <$> prove (oracle e) h k pk x.1
  verify pk x π := verify (oracle e) h pk x.1 x.2 π
/-- n owners. A proof shows its slot, on all messages. -/
abbrev Table.users (e : Point Table.Key Half Msg ↪ X) (h n : ℕ) (corrupt := false) : (scheme e h).Users :=
  { n, shows := fun x y => y.1 = x.1, corrupt }
end Vrf.Hash
