import Shared.Cryptography.Definitions.Attackers

/-!
# The full pseudorandom function

This follows Section 4. It starts from any keyed functions `f M`, with inputs of `M` bits and keys of `k M` bits. Unlike in
the paper, the dimensions are rounded to powers of two, and inputs are not padded to the length of a key. Theorem 1.1 and
Corollary 4.1 are stated without this file.
-/

namespace WeightedVote
open Complexity Cryptography

/-- An entry of a table: `n` strings of `n` bits. It can be read as a list of keys, or as a list of inputs. -/
abbrev Entry (n : ℕ) : Type := Fin n → Str n

/-- The function `f` applied to every pair of a key from `κ` and an input from `ξ`. A key is the beginning of a string,
and an input is its end. -/
def allPairs {k M : ℕ} (f : Str k → Str M → F2) (κ ξ : Entry (k + M)) : Entry (k + M) :=
  fun i l => f (κ i ∘ Fin.castAdd M) (ξ l ∘ Fin.natAdd k)

/-- The value at the root of a complete binary tree of height `h`. The leaf `v` has the value `y v`, and an inner node
combines the values of its children by `op`. -/
def root {Y : Type} (op : Y → Y → Y) : ∀ h : ℕ, (Str h → Y) → Y
  | 0, y => y 0
  | h + 1, y => op (root op h fun v => y (Fin.snoc v 0)) (root op h fun v => y (Fin.snoc v 1))

/-- The key of a tree of height `h`. Every leaf has a linear hash from `N` bits to `l` bits, and a table with an index of
`l` bits. -/
abbrev TreeKey (N l h n : ℕ) : Type := (Str h → Fin l → Str N) × (Str h → Str l → Entry n)

/-- There are finitely many keys, so a key can be drawn uniformly. -/
instance (N l h n : ℕ) : Finite (TreeKey N l h n) := inferInstance

/-- One tree. Every leaf looks up its hash of `x` in its table, and the output is the first bit at the root. -/
def oneTree {N l h k M : ℕ} [NeZero M] (f : Str k → Str M → F2) (key : TreeKey N l h (k + M)) (x : Str N) : F2 :=
  root (allPairs f) h (fun v => key.2 v fun i => x ⬝ᵥ key.1 v i) 0 0

/-- The tables have an index of about `lg N` bits. -/
def indexLength (N : ℕ) : ℕ := N.log2 + 1

/-- The trees have the heights `j + 1 = 1, …, √(lg N)`. -/
abbrev Heights (N : ℕ) : Type := Fin (indexLength N).sqrt

/-- Taller trees have smaller nodes. The tree of height `h` uses the weak function in a dimension of about `N ^ (1 / h)`. -/
abbrev dimension (N h : ℕ) : ℕ := 2 ^ (indexLength N / h)

/-- The key of the full function consists of independent keys for the trees of all heights. -/
abbrev ForestKey (k : ℕ → ℕ) (N : ℕ) : Type :=
  ∀ j : Heights N, TreeKey N (indexLength N) (j + 1) (k (dimension N (j + 1)) + dimension N (j + 1))

/-- **The full function** is the XOR of one tree of each height. -/
def forest {k : ℕ → ℕ} (f : ∀ M, Str (k M) → Str M → F2) (N : ℕ) (key : ForestKey k N) (x : Str N) : F2 :=
  ∑ j : Heights N, oneTree (f (dimension N (j + 1))) (key j) x

end WeightedVote
