import Common.Basic
import Common.Prog
/-! # Table VRFs: nodes, hash inputs, chains and trees

The algorithms are written once, for any monad M and any hash H into M. At M = Id they are functions of a fixed hash, and
at M = Prog they call an oracle. A game reads H at e p, for a one-to-one e from points into the oracle's domain. `bytes`
is the map of the Rust crate. -/
namespace Vrf.Hash
open Common
/-- A string of n bytes. -/
abbrev Str (n : ℕ) := Fin n → Fin 256
abbrev Node := Str 32
abbrev Half := Str 16
/-- The first k bytes. -/
def cut {n : ℕ} (k : ℕ) (x : Str n) (h : k ≤ n := by decide) : Str k := fun i => x (i.castLE h)
variable {M : Type → Type _} [Monad M] {N : Type}

/-- Applies step j times. step i is the hash that leads from position i + 1 to position i. -/
def walk (step : ℕ → N → M N) : (j : ℕ) → N → M N
  | 0, x => pure x
  | j + 1, x => step j x >>= walk step j
/-- The root that a path implies for the node x at level l and index c. par l i hashes the children of the node at
level l + 1 and index i. -/
def climb (par : ℕ → ℕ → N → N → M N) : (l c : ℕ) → N → List N → M N
  | _, _, x, [] => pure x
  | l, c, x, s :: p => (if c % 2 = 0 then par l (c / 2) x s else par l (c / 2) s x) >>= fun y => climb par (l + 1) (c / 2) y p
/-- The node at level l and index i of the tree over the leaves. -/
def node (par : ℕ → ℕ → N → N → M N) (leaf : ℕ → M N) : (l i : ℕ) → M N
  | 0, i => leaf i
  | l + 1, i => do par l i (← node par leaf l (2 * i)) (← node par leaf l (2 * i + 1))
/-- The h siblings of leaf c, from the leaf upwards. -/
def siblings (par : ℕ → ℕ → N → N → M N) (leaf : ℕ → M N) (h c : ℕ) : M (List N) :=
  (List.range h).mapM fun l => node par leaf l ((c / 2 ^ l) ^^^ 1)

/-! ## The chain tree and the Merkle table -/
/-- The uses of the hash. Pk is the public key and S the secret in an output. Indices have four bytes. -/
inductive Point (Pk S Msg : Type)
  | salt (seed : Node) | secret (seed : Node) (c : Fin (2 ^ 32)) | step (x : Node)
  | leaf (salt : Half) (c : Fin (2 ^ 32)) (x : Half) | parent (l r : Node)
  | output (pk : Pk) (c j : Fin (2 ^ 32)) (x : S) (m : Msg)
/-- The n low bytes of a number, big-endian. -/
def be (n a : ℕ) : Bytes := (List.range n).reverse.map fun i => Fin.ofNat 256 (a / 256 ^ i)
/-- The inputs of SHA-256 in rust/src/hash.rs. -/
def Point.bytes {a b : ℕ} : Point (Str a) (Str b) Bytes → Bytes
  | .salt s => be 4 1 ++ .ofFn s
  | .secret s c => be 4 2 ++ .ofFn s ++ be 4 c
  | .step x => be 4 3 ++ .ofFn x
  | .leaf t c x => be 4 4 ++ .ofFn t ++ be 4 c ++ .ofFn x
  | .parent l r => be 4 5 ++ .ofFn l ++ .ofFn r
  | .output pk c j x m => be 4 6 ++ .ofFn pk ++ be 4 c ++ be 4 j ++ .ofFn x ++ be 8 m.length ++ m
/-- An index as four bytes. Shapes keep indices below 2^32. -/
abbrev ix (c : ℕ) : Fin (2 ^ 32) := Fin.ofNat _ c
variable {Msg : Type}

namespace ChainTree
/-- 2^h chains of length L. -/
structure Shape where
  (h L : ℕ) (hh : h ≤ 32) (hL : 0 < L ∧ L < 2 ^ 32)
/-- Position (c, j), with j from 1 to L, is held as (c, j - 1). -/
abbrev Shape.Pos (s : Shape) := Fin (2 ^ s.h) × Fin s.L
abbrev Proof := Node × List Node
variable (H : Point Node Node Msg → M Node) (s : Shape)
def down : ℕ → Node → M Node := walk fun _ x => H (.step x)
def par (_ _ : ℕ) (l r : Node) : M Node := H (.parent l r)
/-- x(c, j), for j from 0 to L. -/
def secret (seed : Node) (c j : ℕ) : M Node := H (.secret seed (ix c)) >>= down H (s.L - j)
def key (seed : Node) : M Node := node (par H) (secret H s seed · 0) s.h 0
def output (pk : Node) (p : s.Pos) (x : Node) (m : Msg) : M Node := H (.output pk (ix p.1) (ix (p.2 + 1)) x m)
def eval (seed pk : Node) (p : s.Pos) (m : Msg) : M Node := do output H s pk p (← secret H s seed p.1 (p.2 + 1)) m
def prove (seed : Node) (p : s.Pos) : M Proof := do
  pure (← secret H s seed p.1 (p.2 + 1), ← siblings (par H) (secret H s seed · 0) s.h p.1)
/-- The root that a proof implies. -/
def root (p : s.Pos) (π : Proof) : M Node := do climb (par H) 0 p.1 (← down H (p.2 + 1) π.1) π.2
def opens (pk : Node) (p : s.Pos) (π : Proof) : M Bool :=
  if π.2.length = s.h then root H s p π >>= fun r => pure (decide (r = pk)) else pure false
def verify (pk : Node) (p : s.Pos) (m : Msg) (π : Proof) : M (Option Node) := do
  if ← opens H s pk p π then some <$> output H s pk p π.1 m else pure none
end ChainTree

namespace Table
/-- The salt and then the root. -/
abbrev Key := Str 48
def Key.salt (k : Key) : Half := cut 16 k
def Key.root (k : Key) : Node := fun i => k (Fin.natAdd 16 i)
abbrev Proof := Half × List Node
variable (H : Point Key Half Msg → M Node) (h : ℕ)
def par (_ _ : ℕ) (l r : Node) : M Node := H (.parent l r)
def secret (seed : Node) (c : ℕ) : M Half := (cut 16 ·) <$> H (.secret seed (ix c))
def leaf (seed : Node) (salt : Half) (c : ℕ) : M Node := do H (.leaf salt (ix c) (← secret H seed c))
def key (seed : Node) : M Key := do
  let salt := cut 16 (← H (.salt seed))
  pure (Fin.append salt (← node (par H) (leaf H seed salt) h 0))
def output (pk : Key) (c : Fin (2 ^ h)) (x : Half) (m : Msg) : M Node := H (.output pk (ix c) (ix 1) x m)
def eval (seed : Node) (pk : Key) (c : Fin (2 ^ h)) (m : Msg) : M Node := do output H h pk c (← secret H seed c) m
def prove (seed : Node) (pk : Key) (c : Fin (2 ^ h)) : M Proof := do
  pure (← secret H seed c, ← siblings (par H) (leaf H seed pk.salt) h c)
def root (pk : Key) (c : Fin (2 ^ h)) (π : Proof) : M Node := do climb (par H) 0 c (← H (.leaf pk.salt (ix c) π.1)) π.2
def opens (pk : Key) (c : Fin (2 ^ h)) (π : Proof) : M Bool :=
  if π.2.length = h then root H h pk c π >>= fun r => pure (decide (r = pk.root)) else pure false
def verify (pk : Key) (c : Fin (2 ^ h)) (m : Msg) (π : Proof) : M (Option Node) := do
  if ← opens H h pk c π then some <$> output H h pk c π.1 m else pure none
end Table
end Vrf.Hash
