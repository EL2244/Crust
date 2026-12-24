import Vrf.Hash.Statement.Model
/-! # Clocked keys: the algorithms of ref.py

The class Signer and signature_root, for any monad M and any hash H into M. The salt is a fixed part of each address, so it
belongs to the map from points to hash inputs (`bytes`). The type Msg holds what the digest covers beside key, clock, slot and
counter, which is the public key and the message. -/
namespace Vrf.Hash.Clock
open Common
/-- A key has v chains of 2^β values. Its counter shares b bytes with the key's number within its run. -/
structure Chains where
  (v β b : ℕ) (hv : v ≤ 16 ∧ β ≤ 16 ∧ 128 ≤ v * β) (hb : b ≤ 4)
namespace Chains
variable (c : Chains)
abbrev L := 2 ^ c.β
/-- The last position of a chain, and the sum of the digits. -/
def top := c.L - 1
def sum := c.v * c.top / 2
abbrev Digits := Fin c.v → Fin c.L
/-- The digits are the first vβ bits of a digest, β at a time. -/
def read (x : Node) : c.Digits := fun i => .ofNat _ ((∑ j : Fin 32, 256 ^ (31 - j : ℕ) * (x j : ℕ)) / 2 ^ (256 - c.β * (i + 1)))
def Fits (d : c.Digits) : Prop := ∑ i, (d i : ℕ) = c.sum
instance : DecidablePred c.Fits := fun _ => Nat.decEq ..
/-- 16 chains of 256 values with two bytes, and 13 chains of 1,024 values with three. -/
def bytes : Chains := ⟨16, 8, 2, by decide, by decide⟩
def long : Chains := ⟨13, 10, 3, by decide, by decide⟩
end Chains
/-- Runs of w slots have 2^a keys each. There are 2^h keys in all, in trees of height g. -/
structure Shape where
  (c : Chains) (w a g h : ℕ) (hw : 0 < w ∧ w ≤ 2 ^ 16) (ha : a ≤ 8 * c.b ∧ a ≤ h)
  (hg : g ≤ h ∧ h ≤ 27) (hN : 2 ^ (h - a) * w ≤ 2 ^ 32)
variable (s : Shape)
namespace Shape
abbrev m := 2 ^ s.a
/-- The number of slots. -/
abbrev N := 2 ^ (s.h - s.a) * s.w
/-- The number of counters. -/
abbrev tries := 2 ^ (8 * s.c.b - s.a)
abbrev Key := Fin (2 ^ s.h)
abbrev Roots := Fin (2 ^ (s.h - s.g)) → Half
instance : NeZero s.w := ⟨s.hw.1.ne'⟩
/-- Key o of run k, and the tree that holds a key. -/
def key (k : ℕ) (o : Fin s.m) : s.Key := .ofNat _ (k * s.m + o)
def tree (k : s.Key) : Fin (2 ^ (s.h - s.g)) := .ofNat _ (k / 2 ^ s.g)
end Shape

inductive Point (Msg : Type)
  | next (x : Node) | seed (x : Node) (o : Fin s.m) | clock (x : Node) (o : Fin s.m) | start (x : Node) (i : Fin s.c.v)
  | step (k : s.Key) (i : Fin s.c.v) (j : Fin s.c.L) (x : Half) | tick (k : s.Key) (j : Fin s.w) (x : Half)
  | digest (k : s.Key) (r : Half) (t : Fin s.N) (m : Msg) (c : Fin s.tries)
  | leaf (k : s.Key) (ends : Fin s.c.v → Half) (r : Half) | node (a : s.Key) (l r : Half)
def flat {n : ℕ} (v : Fin n → Half) : Bytes := (List.ofFn fun i => List.ofFn (v i)).flatten
/-- The inputs of SHA-256 in ref.py, under the salt ρ and a public key of n bytes. The first byte is a letter. -/
def Point.bytes {s : Shape} {n : ℕ} (ρ : Half) : Point s (Str n × Bytes) → Bytes
  | .next x => 78 :: .ofFn x
  | .seed x o => 75 :: .ofFn x ++ be 4 o
  | .clock x o => 67 :: .ofFn x ++ be 4 o
  | .start x i => 107 :: .ofFn x ++ be 4 i
  | .step k i j x => 119 :: .ofFn ρ ++ be 4 (32 * k + i) ++ be 2 j ++ .ofFn x
  | .tick k j x => 119 :: .ofFn ρ ++ be 4 (32 * k + 16) ++ be 2 j ++ .ofFn x
  | .digest k r t m c => 100 :: .ofFn m.1 ++ be 4 k ++ .ofFn r ++ be 8 (4 + m.2.length) ++ be 4 t ++ m.2 ++ be 4 c
  | .leaf k v r => 101 :: .ofFn ρ ++ be 4 k ++ flat v ++ .ofFn r
  | .node a l r => 110 :: .ofFn ρ ++ be 4 a ++ .ofFn l ++ .ofFn r

structure Sig where (clock : Half) (ctr : Fin s.tries) (o : Fin s.m) (vals : Fin s.c.v → Half) (path : List Half)
def Sig.bytes {s : Shape} (σ : Sig s) : Bytes :=
  .ofFn σ.clock ++ be s.c.b (σ.ctr * s.m + σ.o) ++ flat σ.vals ++ (σ.path.map List.ofFn).flatten
/-- An unspent key: its number, its seed and its clock. -/
abbrev Entry := s.Key × Node × Half
/-- All that the owner holds. The leaves stand for the stored tree. -/
structure State where (now : ℕ) (next : Node) (keys : List (Entry s)) (leaves : s.Key → Half)

variable {s} {M : Type → Type _} [Monad M] {Msg α β : Type} (H : Point s Msg → M Node)
def short (p : Point s Msg) : M Half := (cut 16 ·) <$> H p
/-- The n steps of a chain from position a upwards. -/
def run (step : ℕ → Half → M Half) : (a n : ℕ) → Half → M Half
  | _, 0, x => pure x
  | a, n + 1, x => step a x >>= run step (a + 1) n
def steps (k : s.Key) (i : Fin s.c.v) := run fun j x => short H (.step k i (.ofNat _ j) x)
def ticks (k : s.Key) := run fun j x => short H (.tick k (.ofNat _ j) x)
def par (l i : ℕ) (x y : Half) : M Half := short H (.node (.ofNat _ (2 ^ (s.h - 1 - l) + i)) x y)
/-- The first result other than none. -/
def first (f : α → M (Option β)) : List α → M (Option β)
  | [] => pure none
  | a :: l => do (← f a).elim (first f l) fun b => pure (some b)
def digits (k : s.Key) (r : Half) (t : ℕ) (m : Msg) (c : Fin s.tries) : M (Option s.c.Digits) :=
  (fun x => if s.c.Fits (s.c.read x) then some (s.c.read x) else none) <$> H (.digest k r (.ofNat _ t) m c)
/-- The least counter whose digits fit. -/
def least (k : s.Key) (r : Half) (t : ℕ) (m : Msg) : M (Option (Fin s.tries × s.c.Digits)) :=
  first (fun c => Option.map (c, ·) <$> digits H k r t m c) (List.finRange _)
def values (e : Entry s) (d : s.c.Digits) : M (Fin s.c.v → Half) :=
  each _ fun i => short H (.start e.2.1 i) >>= steps H e.1 i 0 (d i)

/-! ## The owner -/
def entry (x : Node) (k : ℕ) (o : Fin s.m) : M (Entry s) := do pure (s.key k o, ← H (.seed x o), ← short H (.clock x o))
def leafOf (e : Entry s) : M Half := do
  short H (.leaf e.1 (← values H e fun _ => .ofNat _ s.c.top) (← ticks H e.1 0 (s.w - 1) e.2.2))
/-- Expands the seed x into the keys of run k and the next seed. -/
def enter (x : Node) (k : ℕ) (leaves : s.Key → Half) : M (State s) := do
  pure ⟨k * s.w, ← H (.next x), ← (List.finRange _).mapM (entry H x k), leaves⟩
def keygen (x : Node) : M (s.Roots × State s) := do
  let leaves ← each _ fun k : s.Key => do
    entry H (← walk (fun _ y => H (.next y)) (k / s.m) x) (k / s.m) (.ofNat _ k) >>= leafOf H
  pure (← each _ fun c => node (par H) (fun k => pure (leaves (.ofNat _ k))) s.g c, ← enter H x 0 leaves)
/-- The move to the next slot. Old clocks, seeds and the keys of a past run are erased. -/
def tick (u : State s) : M (State s) :=
  if s.N ≤ u.now + 1 then pure { u with now := u.now + 1, keys := [] }
  else if (u.now + 1) % s.w = 0 then enter H u.next ((u.now + 1) / s.w) u.leaves
  else do pure { u with
    now := u.now + 1, keys := ← u.keys.mapM fun e => do pure (e.1, e.2.1, ← ticks H e.1 (u.now % s.w) 1 e.2.2) }
/-- Takes keys in turn until one has a counter that fits, and returns the keys that are left. -/
def spend (u : State s) (m : Msg) : List (Entry s) → M (Option (Sig s) × List (Entry s))
  | [] => pure (none, [])
  | e :: l => do
    (← least H e.1 e.2.2 u.now m).elim (spend u m l) fun d => do
      pure (some ⟨e.2.2, d.1, .ofNat _ e.1, ← values H e d.2,
        ← siblings (par H) (fun k => pure (u.leaves (.ofNat _ k))) s.g e.1⟩, l)
/-- The state moves on before the signature leaves. -/
def sign (u : State s) (m : Msg) : M (Option (Sig s) × State s) := do
  let r ← spend H u m u.keys
  (r.1, ·) <$> if r.1.isSome then tick H { u with keys := r.2 } else pure { u with keys := r.2 }

/-! ## The verifier -/
def Sig.key (σ : Sig s) (t : ℕ) : s.Key := s.key (t / s.w) σ.o
/-- The root that a signature implies for slot t. -/
def root (t : ℕ) (m : Msg) (σ : Sig s) : M (Option Half) :=
  if σ.path.length ≠ s.g then pure none else do
  (← digits H (σ.key t) σ.clock t m σ.ctr).elim (pure none) fun d => do
    let ends ← each _ fun i => steps H (σ.key t) i (d i) (s.c.top - d i) (σ.vals i)
    let r ← ticks H (σ.key t) (t % s.w) (s.w - 1 - t % s.w) σ.clock
    some <$> climb (par H) 0 (σ.key t) (← short H (.leaf (σ.key t) ends r)) σ.path
end Vrf.Hash.Clock
