import Vrf.Hash.Statement.Schemes
/-! # The one-input VRF

The algorithms of `ref.py`, for any monad M and any hash H into M. `ref.py` takes a seed for each slot as given. Here slot c
has the seed H(seed, c), as the tables have. A shape also covers the variant with short inputs, whose digits are given. -/
noncomputable section
namespace Vrf.Hash.OneInput
open Classical Common Vrf.Core
abbrev Ix := Fin (2 ^ 32)
/-- The salt and then the root. -/
abbrev Key := Table.Key
/-- The uses of the hash, with v chains in a leaf and a randomiser r of n bytes. -/
inductive Point (v n : ℕ) (Msg : Type)
  | slot (seed : Node) (c : Ix) | rand (k : Node) | start (k : Node) (i : Ix)
  | step (salt : Half) (a : Ix) (j : Fin 65536) (x : Node) | leaf (salt : Half) (c : Ix) (r : Str n) (ends : Fin v → Node)
  | parent (l r : Node) | digest (pk : Key) (c : Ix) (r : Str n) (m : Msg) (t : Ix)
  | output (pk : Key) (c t : Ix) (r : Str n) (vals : Fin v → Node) (m : Msg)
/-- The inputs of SHA-256 in `ref.py`. The first byte is a letter. -/
def Point.bytes {v n : ℕ} : Point v n Bytes → Bytes
  | .slot s c => 115 :: .ofFn s ++ be 4 c
  | .rand k => 114 :: .ofFn k
  | .start k i => 107 :: .ofFn k ++ be 4 i
  | .step t a j x => 87 :: .ofFn t ++ be 4 a ++ be 2 j ++ .ofFn x
  | .leaf t c r y => 111 :: .ofFn t ++ be 4 c ++ .ofFn r ++ (List.ofFn fun i => .ofFn (y i)).flatten
  | .parent l r => 116 :: .ofFn l ++ .ofFn r
  | .digest pk c r m t => 100 :: .ofFn pk ++ be 4 c ++ .ofFn r ++ be 8 m.length ++ m ++ be 4 t
  | .output pk c t r y m =>
    89 :: .ofFn pk ++ be 4 c ++ be 4 t ++ .ofFn r ++ (List.ofFn fun i => .ofFn (y i)).flatten ++ be 8 m.length ++ m

/-- 2^h slots, each with v chains of top + 1 values. `read` gives the digits of the first 16 bytes of a digest, and they must
add up to `sum`. The search takes at most `tries` counters, and then falls back on `given`. -/
structure Shape (Msg : Type) where
  (h v top sum n tries : ℕ) (read : Half → Fin v → Fin (top + 1)) (given : Msg → Option (Fin v → Fin (top + 1)))
  /-- Whether the output hashes the counter. -/
  (counter : Bool) (short : n ≤ 32)
variable {Msg X : Type} (s : Shape Msg)
namespace Shape
abbrev Digits := Fin s.v → Fin (s.top + 1)
abbrev Slot := Fin (2 ^ s.h)
abbrev Pt := Point s.v s.n Msg
/-- The randomiser, a value of each chain, and the path. -/
abbrev Proof := Str s.n × (Fin s.v → Node) × List Node
def Valid (d : s.Digits) : Prop := ∑ i, (d i : ℕ) = s.sum
instance (d : s.Digits) : Decidable (s.Valid d) := Nat.decEq ..
/-- Digits come from digests under a randomiser of 16 bytes or more. -/
def Searches : Prop := 16 ≤ s.n ∧ Function.Injective s.read ∧ ∀ m, s.given m = none
/-- Each input has valid digits of its own, and there are no digests. -/
def Direct : Prop := s.tries = 0 ∧ Function.Injective s.given ∧ ∀ m, ∃ d ∈ s.given m, s.Valid d
/-- Addresses fit their bytes: 32 c + i takes four, a step two and a counter four. -/
structure Ok : Prop where
  (slots : s.h ≤ 27) (some : 0 < s.v) (chains : s.v ≤ 32) (steps : s.top ≤ 65536) (counters : s.tries < 2 ^ 32) (positive : 0 < s.sum)
  (kind : s.Searches ∨ s.Direct)
/-- The bytes of a proof. -/
def size (π : s.Proof) : ℕ := s.n + 32 * s.v + 32 * π.2.2.length
end Shape
/-- The page's parameters: 16 chains of 256 values, the sum 2,040 and 2^17 counters. -/
@[reducible] def page (Msg : Type) (h : ℕ) (counter := true) : Shape Msg :=
  ⟨h, 16, 255, 2040, 16, 2 ^ 17, id, fun _ => none, counter, by decide⟩
/-- Ten-bit inputs i have the digits (i, 1023 - i), with no digest and no randomiser. -/
@[reducible] def ten (h : ℕ) : Shape (Fin 1024) :=
  ⟨h, 2, 1023, 1023, 0, 0, fun _ _ => 0, fun i => some ![i, i.rev], true, by decide⟩

section Code
variable {M : Type → Type _} [Monad M] (H : s.Pt → M Node)
/-- The least counter whose digest has valid digits, with these digits. `row t` is the digest under the counter t. -/
def choose (row : Fin s.tries → M Node) (m : Msg) : M (Option (ℕ × s.Digits)) := do
  let z ← (List.finRange s.tries).findSomeM? fun t => do
    let d := s.read (cut 16 (← row t)); pure (if s.Valid d then some (t.1, d) else none)
  pure (z.or ((s.given m).map (0, ·)))
def pick (pk : Key) (c : ℕ) (r : Str s.n) (m : Msg) : M (Option (ℕ × s.Digits)) :=
  choose s (fun t => H (.digest pk (ix c) r m (ix t))) m
/-- From value a to value b of chain i. -/
def run (salt : Half) (c i a b : ℕ) : Node → M Node :=
  walk (fun k x => H (.step salt (ix (32 * c + i)) (.ofNat _ (b - 1 - k)) x)) (b - a)
def rand (k : Node) : M (Str s.n) := (cut s.n · s.short) <$> H (.rand k)
/-- The values at the digits d, from the slot's seed k. -/
def values (salt : Half) (c : ℕ) (k : Node) (d : s.Digits) : M (Fin s.v → Node) :=
  each s.v fun i => H (.start k (ix i)) >>= run s H salt c i 0 (d i)
def leaf (seed : Node) (salt : Half) (c : ℕ) : M Node := do
  let k ← H (.slot seed (ix c)); H (.leaf salt (ix c) (← rand s H k) (← values s H salt c k fun _ => .last _))
def par (_ _ : ℕ) (l r : Node) : M Node := H (.parent l r)
def key (seed : Node) (salt : Half) : M Key := Fin.append salt <$> node (par s H) (leaf s H seed salt) s.h 0
def output (pk : Key) (c t : ℕ) (r : Str s.n) (vals : Fin s.v → Node) (m : Msg) : M Node :=
  H (.output pk (ix c) (ix (if s.counter then t else 0)) r vals m)
/-- The counter, the randomiser and the values for an input, or none if the search gives up. -/
def opening (seed : Node) (pk : Key) (c : ℕ) (m : Msg) : M (Option (ℕ × Str s.n × (Fin s.v → Node))) := do
  let k ← H (.slot seed (ix c)); let r ← rand s H k
  (← pick s H pk c r m).mapM fun z => do pure (z.1, r, ← values s H pk.salt c k z.2)
def eval (seed : Node) (pk : Key) (c : ℕ) (m : Msg) : M (Option Node) := do
  (← opening s H seed pk c m).mapM fun z => output s H pk c z.1 z.2.1 z.2.2 m
def prove (seed : Node) (pk : Key) (c : ℕ) (m : Msg) : M (Option s.Proof) := do
  (← opening s H seed pk c m).mapM fun z => do pure (z.2.1, z.2.2, ← siblings (par s H) (leaf s H seed pk.salt) s.h c)
/-- The root that a proof implies at the digits d. -/
def root (salt : Half) (c : ℕ) (d : s.Digits) (π : s.Proof) : M Node := do
  let ends ← each s.v fun i => run s H salt c i (d i) s.top (π.2.1 i)
  climb (par s H) 0 c (← H (.leaf salt (ix c) π.1 ends)) π.2.2
def verify (pk : Key) (c : ℕ) (m : Msg) (π : s.Proof) : M (Option Node) :=
  if π.2.2.length = s.h then do
    (← pick s H pk c π.1 m).elim (pure none) fun z => do
      if (← root s H pk.salt c z.2 π) = pk.root then some <$> output s H pk c z.1 π.1 π.2.1 m else pure none
  else pure none
end Code

variable (e : s.Pt ↪ X)
/-- A key under a given salt, from a uniform seed. -/
def keygen (salt : Half) : Prog X (fun _ => Node) (Key × Node) := do
  let seed ← sample (unif Node); let pk ← key s (oracle e) seed salt; pure (pk, seed)
@[reducible] def scheme : Scheme X fun _ => Node where
  PK := Key
  SK := Node
  In := s.Slot × Msg
  Out := Node
  Proof := s.Proof
  Aux := Unit
  Leak := Unit
  keygen := sample (unif Half) >>= keygen s e
  eval pk k x := eval s (oracle e) k pk x.1 x.2
  prove pk k x _ := (fun π => ((π, ()), k)) <$> prove s (oracle e) k pk x.1 x.2
  verify pk x π := verify s (oracle e) pk x.1 x.2 π
end Vrf.Hash.OneInput
