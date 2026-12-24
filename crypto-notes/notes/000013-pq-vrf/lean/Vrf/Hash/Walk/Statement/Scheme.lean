import Vrf.Hash.Statement.Schemes
import Vrf.Hash.Statement.Trace
/-! # The secret walk

A key commits to k tables of t = 2^h secrets. The index into a table is a hash of the key, the input and the secrets met in
the tables before it. The key hashes the roots of k Merkle trees, or lists all leaves. The algorithms follow ref.py. -/
noncomputable section
namespace Vrf.Hash.Walk
open Common Vrf.Core
inductive Kind | tree | flat
/-- Positions have four bytes. `hides` is true for the walk. At false the indices are public, which is a broken scheme. -/
structure Shape where
  (k h : ℕ) (kind : Kind) (small : k * 2 ^ h ≤ 2 ^ 32) (hides : Bool := true)
variable (s : Shape)
abbrev Shape.Idx := Fin (2 ^ s.h)
/-- The uses of the hash. -/
inductive Point (k : ℕ) (Pk Msg : Type)
  | secret (seed : Node) (c : Fin (2 ^ 32)) | leaf (salt : Half) (c : Fin (2 ^ 32)) (x : Half) | parent (l r : Node)
  | roots (r : Fin k → Node) | index (pk : Pk) (j : Fin k) (m : Msg) (met : Fin j → Half)
  | output (pk : Pk) (m : Msg) (x : Fin k → Half)
/-- What the key holds after its salt: one node, or all leaves. -/
def Top (k h : ℕ) : Kind → Type | .tree => Node | .flat => Fin k → Fin (2 ^ h) → Node
abbrev Key := Half × Top s.k s.h s.kind
/-- A secret and a path for each table. -/
abbrev Proof := Fin s.k → Half × List Node
/-- The length of a path. -/
def depth (h : ℕ) : Kind → ℕ | .tree => h | .flat => 0
/-- A node as a big-endian number, modulo t. -/
def pos (h : ℕ) (y : Node) : Fin (2 ^ h) := Fin.ofNat _ (finFunctionFinEquiv fun i => y i.rev)
def addr (j : Fin s.k) (i : s.Idx) : Fin (2 ^ 32) := ix (j * 2 ^ s.h + i)

variable {M : Type → Type _} [Monad M] {Msg Pk : Type} {k h : ℕ}
section Trees
variable (H : Point k Pk Msg → M Node) (leaf : Fin k → Fin (2 ^ h) → M Node)
def par (_ _ : ℕ) (l r : Node) : M Node := H (.parent l r)
def top : (κ : Kind) → M (Top k h κ)
  | .tree => do H (.roots (← each k fun j => node (par H) (leaf j <| Fin.ofNat _ ·) h 0))
  | .flat => each k fun j => each _ (leaf j)
def path (κ : Kind) (j : Fin k) (i : Fin (2 ^ h)) : M (List Node) := siblings (par H) (leaf j <| Fin.ofNat _ ·) (depth h κ) i
/-- The nodes r that the paths imply, at the indices i, are those of the key. -/
def fits (r : Fin k → Fin (2 ^ h) × Node) : (κ : Kind) → Top k h κ → M Bool
  | .tree, T => (fun y : Node => decide (y = show Node from T)) <$> H (.roots fun j => (r j).2)
  | .flat, T => pure (decide (∀ j, T j (r j).1 = (r j).2))
end Trees

variable (H : Point s.k (Key s) Msg → M Node)
def secret (seed : Node) (j : Fin s.k) (i : s.Idx) : M Half := (cut 16 ·) <$> H (.secret seed (addr s j i))
def leaf (seed : Node) (salt : Half) (j : Fin s.k) (i : s.Idx) : M Node := do
  H (.leaf salt (addr s j i) (← secret s H seed j i))
def key (seed : Node) (salt : Half) : M (Key s) := (salt, ·) <$> top H (leaf s H seed salt) s.kind
/-- The index into table j, from the secrets of the tables before it. -/
def index (pk : Key s) (m : Msg) (j : Fin s.k) (met : Fin j → Half) : M s.Idx :=
  pos s.h <$> H (.index pk j m (if s.hides then met else 0))
/-- The secrets that the input m meets in the first j tables. -/
def meets (seed : Node) (pk : Key s) (m : Msg) : (j : ℕ) → j ≤ s.k → M (Fin j → Half)
  | 0, _ => pure Fin.elim0
  | j + 1, hj => do
    let met ← meets seed pk m j (Nat.le_of_succ_le hj)
    Fin.snoc met <$> (index s H pk m ⟨j, hj⟩ met >>= secret s H seed ⟨j, hj⟩)
/-- The members of x before j. -/
def before {α : Type} (x : Fin k → α) (j : Fin k) : Fin j → α := fun i => x (i.castLE j.2.le)
def eval (seed : Node) (pk : Key s) (m : Msg) : M Node := do H (.output pk m (← meets s H seed pk m s.k le_rfl))
def prove (seed : Node) (pk : Key s) (m : Msg) : M (Proof s) := do
  let x ← meets s H seed pk m s.k le_rfl
  each s.k fun j => do (x j, ·) <$> path H (leaf s H seed pk.1) s.kind j (← index s H pk m j (before x j))
/-- The index into table j, and the node that the proof implies there. -/
def reach (pk : Key s) (m : Msg) (π : Proof s) (j : Fin s.k) : M (s.Idx × Node) := do
  let i ← index s H pk m j (before (π · |>.1) j)
  (i, ·) <$> (H (.leaf pk.1 (addr s j i) (π j).1) >>= fun y => climb (par H) 0 i y (π j).2)
def verify (pk : Key s) (m : Msg) (π : Proof s) : M (Option Node) :=
  if ∀ j, (π j).2.length = depth s.h s.kind then do
    if ← fits H (← each s.k (reach s H pk m π)) s.kind pk.2 then some <$> H (.output pk m (π · |>.1)) else pure none
  else pure none

variable {X : Type}
@[reducible] def scheme (e : Point s.k (Key s) Msg ↪ X) : Scheme X fun _ => Node where
  PK := Key s
  SK := Node
  In := Msg
  Out := Node
  Proof := Proof s
  Aux := Unit
  Leak := Unit
  keygen := do
    let seed ← sample (unif Node); let salt ← sample (unif Half); let pk ← key s (oracle e) seed salt; pure (pk, seed)
  eval pk k m := some <$> eval s (oracle e) k pk m
  prove pk k m _ := (fun π => ((some π, ()), k)) <$> prove s (oracle e) k pk m
  verify := verify s (oracle e)

/-- The hashes of one verification. -/
def Shape.checks : ℕ := s.k * (2 + depth s.h s.kind) + 2
/-- Strings one after another. -/
def joined {α : Type} {n : ℕ} (f : α → Bytes) (x : Fin n → α) : Bytes := (List.ofFn x).flatMap f
def Proof.bytes (π : Proof s) : Bytes := joined (fun u => .ofFn u.1 ++ u.2.flatMap .ofFn) π
def Top.bytes : (κ : Kind) → Top k h κ → Bytes | .tree, T => .ofFn T | .flat, T => joined (joined .ofFn) T
def Key.bytes (pk : Key s) : Bytes := .ofFn pk.1 ++ Top.bytes _ pk.2
/-- Inputs whose length fits eight bytes. -/
abbrev Input := {m : Bytes // m.length < 2 ^ 64}
/-- The inputs of SHA-256 in ref.py. The first byte is the letter s, l, t, R, i or Z. -/
def Point.bytes : Point s.k (Key s) Input → Bytes
  | .secret seed c => 115 :: (.ofFn seed ++ be 4 c)
  | .leaf salt c x => 108 :: (.ofFn salt ++ (be 4 c ++ .ofFn x))
  | .parent l r => 116 :: (.ofFn l ++ .ofFn r)
  | .roots r => 82 :: joined .ofFn r
  | .index pk j m met => 105 :: (pk.bytes s ++ (be 4 j ++ (be 8 m.1.length ++ (m.1 ++ joined .ofFn met))))
  | .output pk m x => 90 :: (pk.bytes s ++ (joined .ofFn x ++ (be 8 m.1.length ++ m.1)))
def Shape.keyBytes : ℕ := 16 + 32 * match s.kind with | .tree => 1 | .flat => s.k * 2 ^ s.h
/-- 14 tables of 2^20 under one root, and 35 tables of 2^14 in the key. -/
abbrev short : Shape := ⟨14, 20, .tree, by norm_num, true⟩
abbrev long : Shape := ⟨35, 14, .flat, by norm_num, true⟩
end Vrf.Hash.Walk
