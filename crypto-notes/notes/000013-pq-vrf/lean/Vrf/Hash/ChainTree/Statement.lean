import Vrf.Hash.Statement.Finder
/-! # Correctness and uniqueness of the chain tree and the Merkle table (d-hash, Theorem 1, first item)

The owner of a key may be anyone. An environment is tabled if it answers from tables, as fixed hashes and random oracles do. -/
noncomputable section
namespace Vrf.Hash
open Classical Common Quantum Vrf.Core
variable {X P Msg α : Type}
/-- A node and then a path, as bytes. -/
def wire {a b : ℕ} (π : Str a × List (Str b)) : Bytes := .ofFn π.1 ++ π.2.flatMap .ofFn

namespace ChainTree
variable (e : Point Node Node Msg ↪ X) (s : Shape) (E : Env X (Nodes X))
/-- The last pair of points that differ in the checks of two proofs. -/
def clash (g : Point Node Node Msg → Node) (p : s.Pos) (π π' : Proof) :=
  lastDiff (root (noted g) s p π).2 (root (noted g) s p π').2
/-- **Two proofs:** both open one position of one key, and they differ. -/
def reopens (A : Unit → Prog X (Nodes X) ((scheme e s).Claim × Proof)) : ℝ := E.Pr do
  let (c, π) ← A (); let a ← opens (oracle e) s c.1 c.2.1.1 c.2.2; let b ← opens (oracle e) s c.1 c.2.1.1 π
  pure (a ∧ b ∧ c.2.2 ≠ π)
/-- The reduction to collisions. It cuts paths to h nodes, since longer ones are refused. -/
def finder := finally' fun ((c, π) : (scheme e s).Claim × Proof) =>
  let check (π : Proof) := root (logged e) s c.2.1.1 (π.1, π.2.take s.h)
  compare (check c.2.2) (check π) (.step π.1)
/-- Honest proofs verify under every hash, at each input and at any input that an attacker picks. -/
def Correct : Prop := ∀ (X Msg : Type) (e : Point Node Node Msg ↪ X) s E, Tabled E All →
  (∀ x, (scheme e s).gapAt E x () = 0) ∧
  ∀ U due A, ((scheme e s).system U).chance E (Scheme.gaps U due) A = 0 ∧ ((scheme e s).system U).chance E (Scheme.errs U) A = 0
/-- For every fixed hash, key and position, `clash` of two accepted proofs is a collision. -/
def Extracts : Prop := ∀ (Msg : Type) (g : Point Node Node Msg → Node) s pk p m m' π π', verify (M := Id) g s pk p m π ≠ none →
  verify (M := Id) g s pk p m' π' ≠ none → π ≠ π' → ∃ u ∈ clash s g p π π', Collides g u
def Unique : Prop := ∀ (X Msg : Type) (e : Point Node Node Msg ↪ X) s,
  (∀ E A, Tabled E All → (scheme e s).forks E A ≤ reopens e s E A ∧
    reopens e s E A ≤ collision E (oracle e) ((finder e s).run A ())) ∧
  Adds (finder e s) All All (2 * (s.L + s.h)) ∧ Rare (reopens e s (rom X)) All (2 * (s.L + s.h) + 2)
end ChainTree

namespace Table
variable (e : Point Key Half Msg ↪ X) (h : ℕ) (E : Env X (Nodes X))
def clash (g : Point Key Half Msg → Node) (pk : Key) (c : Fin (2 ^ h)) (π π' : Proof) :=
  lastDiff (root (noted g) h pk c π).2 (root (noted g) h pk c π').2
def reopens (A : Unit → Prog X (Nodes X) ((scheme e h).Claim × Proof)) : ℝ := E.Pr do
  let (c, π) ← A (); let a ← opens (oracle e) h c.1 c.2.1.1 c.2.2; let b ← opens (oracle e) h c.1 c.2.1.1 π
  pure (a ∧ b ∧ c.2.2 ≠ π)
def finder := finally' fun ((c, π) : (scheme e h).Claim × Proof) =>
  let check (π : Proof) := root (logged e) h c.1 c.2.1.1 (π.1, π.2.take h)
  compare (check c.2.2) (check π) (.salt c.1.root)
def Correct : Prop := ∀ (X Msg : Type) (e : Point Key Half Msg ↪ X) h E, Tabled E All →
  (∀ x, (scheme e h).gapAt E x () = 0) ∧
  ∀ U due A, ((scheme e h).system U).chance E (Scheme.gaps U due) A = 0 ∧ ((scheme e h).system U).chance E (Scheme.errs U) A = 0
def Extracts : Prop := ∀ (Msg : Type) (g : Point Key Half Msg → Node) h pk c m m' π π', verify (M := Id) g h pk c m π ≠ none →
  verify (M := Id) g h pk c m' π' ≠ none → π ≠ π' → ∃ u ∈ clash h g pk c π π', Collides g u
def Unique : Prop := ∀ (X Msg : Type) (e : Point Key Half Msg ↪ X) h,
  (∀ E A, Tabled E All → (scheme e h).forks E A ≤ reopens e h E A ∧
    reopens e h E A ≤ collision E (oracle e) ((finder e h).run A ())) ∧
  Adds (finder e h) All All (2 * (1 + h)) ∧ Rare (reopens e h (rom X)) All (2 * (1 + h) + 2)
end Table

/-- With N queries in all, a collision is no likelier than a key search on AES-128, up to 2^127 queries. -/
def BelowSearch : Prop := ∀ q d c : ℕ, d ≤ q → let N : ℝ := q + c
  cubic q d c ≤ 8 * N ^ 3 / 2 ^ 256 ∧ cubic 0 d c ≤ birthday c ∧
  (N ≤ 2 ^ 127 → birthday N ≤ N / 2 ^ 128 ∧ cubic q d c ≤ 4 * N ^ 2 / 2 ^ 128)
/-- Different points of one scheme are different inputs of SHA-256, and no input begins another while messages are below 2^64 bytes. -/
def Separated : Prop := ∀ (a b : ℕ) (x y : Point (Str a) (Str b) Bytes), (x.bytes = y.bytes → x = y) ∧
  ((∀ z ∈ [x, y], ∀ pk c j v m, z = .output pk c j v m → m.length < 2 ^ 64) → x.bytes <+: y.bytes → x = y)
/-- The bytes of an accepted proof, which they determine, and the rows for 2^20 slots. -/
def Sizes : Prop := (∀ (a b : ℕ) (π π' : Str a × List (Str b)), (wire π).length = a + b * π.2.length ∧
    (π.2.length = π'.2.length → wire π = wire π' → π = π')) ∧
  (∀ (Msg : Type) (g : Point Table.Key Half Msg → Node) pk c m π,
    Table.verify (M := Id) g 20 pk c m π ≠ none → (wire π).length = 656) ∧
  ∀ r ∈ [(15, 32, 512), (12, 256, 416), (10, 1024, 352), (8, 4096, 288), (4, 65536, 160), (0, 2 ^ 20, 32)],
    ∃ s : ChainTree.Shape, (s.h, s.L) = (r.1, r.2.1) ∧ Fintype.card s.Pos = 2 ^ 20 ∧
      ∀ (Msg : Type) (g : Point Node Node Msg → Node) pk p m π,
        ChainTree.verify (M := Id) g s pk p m π ≠ none → (wire π).length = r.2.2
end Vrf.Hash
