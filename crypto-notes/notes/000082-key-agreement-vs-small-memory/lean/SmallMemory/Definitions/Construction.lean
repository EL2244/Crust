import SmallMemory.Definitions.Eavesdroppers
import Shared.Cryptography.Definitions.Attackers
import Shared.Complexity.Bits.Binary

/-!
# The tree of shuffled tables (Construction 4.2)

There are `n` trees of height `h`, and a table has about `N = 2 ^ n` rows. A vertex is given by its level `t` and its number `v`
within the level. Inside the trees, the children of `(t + 1, v)` are `(t, 4 v + ℓ)` for `ℓ < 4`. One extra vertex `(h + 1, 0)`, the
*root*, has the tops of the trees as its children. It has a single row, whose hash is the key.

`Str k` is the type of strings of `k` bits, on which `+` and `-` are XOR. `bin k x` writes the number `x` in `k` bits, and `num`
reads it back.
-/

noncomputable section
namespace SmallMemory
open Complexity Cryptography

/-! ## Parameters (4.1) -/

/-- `Δ`, the number of spare names at each vertex. -/
def spare (n h : ℕ) : ℕ := 2 ^ n / (n * 4 ^ h * (h + 1))

/-- `N_t`. A table of level `t` has `N_t` rows, and its tokens have `N_(t+1)` names. -/
def size (n h t : ℕ) : ℕ := 2 ^ n + t * spare n h

instance (n h t : ℕ) : NeZero (size n h t) := ⟨(Nat.add_pos_left (Nat.two_pow_pos n) _).ne'⟩

/-- The number of vertices of level `t`. -/
def width (n h t : ℕ) : ℕ := n * 4 ^ (h - t)

/-! ## The hash -/

/-- A string of `w = n²` bits: a token, a seed or a number. -/
abbrev Word (n : ℕ) := Str (n ^ 2)

/-- An input of the hash has `O(n³)` bits. -/
abbrev Input (n : ℕ) := Fin (n + 8) → Word n

/-- An output of the hash has `n + 1 + w` bits, room for a name and a token. -/
abbrev Output (n : ℕ) := Str (n + 1) × Word n

abbrev Hash (n : ℕ) := Input n → Output n

variable {n h : ℕ}

/-- Some words, padded with zeros. -/
def tuple (words : List (Word n)) : Input n := fun i => words.getD i 0

/-- The inputs `(0, z, …)`, from which Bob derives his secrets. -/
def seedInput (z : Word n) (numbers : List ℕ) : Input n := tuple (bin _ 0 :: z :: numbers.map (bin _))

/-- The inputs `(1, vertex, row, tokens)`, whose hashes mask the rows and give the key. -/
def rowInput (t v i : ℕ) (tokens : List (Word n)) : Input n := tuple ([1, t, v, i].map (bin _) ++ tokens)

/-! ## The sometimes-recurse shuffle of Morris and Rogaway -/

/-- One round of swap-or-not pairs `x` with `key - x`, and `swaps` says whether the pair changes places. -/
def swapOrNot {M : ℕ} (key : ZMod M) (swaps : ZMod M → Bool) (x : ZMod M) : ZMod M :=
  if swaps (max x.val (key - x).val : ℕ) then key - x else x

/-- For each stage, known by its number `M` of points, and each round: a round key and a function with one bit of output. -/
abbrev ShuffleCoins := (M round : ℕ) → ZMod M × (ZMod M → Bool)

/-- Some rounds of swap-or-not on `M` points. -/
def stage (coins : ShuffleCoins) (M : ℕ) : (rounds : ℕ) → ZMod M → ZMod M
  | 0, x => x
  | r + 1, x => swapOrNot (coins M r).1 (coins M r).2 (stage coins M r x)

/-- Where card `x` out of `M` ends up. The cards that land in the first half go on to the next stage. -/
def shuffle (coins : ShuffleCoins) (rounds M x : ℕ) : ℕ :=
  let y := (stage coins M rounds x).val
  if y < M / 2 then shuffle coins rounds (M / 2) y else y
termination_by M
decreasing_by omega

/-! ## Bob -/

/-- Bob's two functions for each vertex: `π`, the name in a row, and `Y`, the token with a given name. -/
structure Secrets (n h : ℕ) where
  name : (t v : ℕ) → ZMod (size n h t) → ZMod (size n h (t + 1))
  token : (t v : ℕ) → ZMod (size n h (t + 1)) → Word n

/-- The coins for the shuffle of the vertex `(t, v)`. A round key is a number of `2 w` bits, reduced modulo `M`. -/
def shuffleCoins (H : Hash n) (z : Word n) (t v : ℕ) : ShuffleCoins := fun M r =>
  let half (k : ℕ) : ℕ := num (H (seedInput z [1, t, v, M, r, k])).2
  ((half 0 + 2 ^ n ^ 2 * half 1 : ℕ), fun x => (H (seedInput z [2, t, v, M, r, x.val])).1 0 = 1)

/-- Bob derives all his secrets from the seed `z`. The names come from the shuffle, with `8 w` rounds in each stage, and so are
distinct. A token is `w` bits of a hash. -/
def Secrets.ofSeed (H : Hash n) (z : Word n) : Secrets n h where
  name t v i := shuffle (shuffleCoins H z t v) (8 * n ^ 2) (size n h (t + 1)) i.val
  token t v a := (H (seedInput z [0, t, v, a.val])).2

namespace Secrets

/-- The content of a row: a name and its token. -/
def content (S : Secrets n h) (t v : ℕ) (i : ZMod (size n h t)) : Output n :=
  (bin _ (S.name t v i).val, S.token t v (S.name t v i))

/-- `x_(v,i)`. Above the leaves it contains the tokens named `i + d ℓ` of the four children, where `d` are the offsets. -/
def validInput (S : Secrets n h) : (t v : ℕ) → (d : Fin 4 → ZMod (size n h t)) → ZMod (size n h t) → Input n
  | 0, v, _, i => rowInput 0 v i.val []
  | t + 1, v, d, i => rowInput (t + 1) v i.val (List.ofFn fun ℓ : Fin 4 => S.token t (4 * v + ℓ) (i + d ℓ))

/-- The table that Bob sends for a vertex when he has received its offsets. -/
def table (S : Secrets n h) (H : Hash n) (t v : ℕ) (d : Fin 4 → ZMod (size n h t)) (i : ZMod (size n h t)) : Output n :=
  H (S.validInput t v d i) + S.content t v i

/-- `x_root`, as Bob computes it from the names that Alice announces. -/
def rootInput (S : Secrets n h) (names : Fin n → ZMod (size n h (h + 1))) : Input n :=
  rowInput (h + 1) 0 0 (List.ofFn fun v : Fin n => S.token h v (names v))

end Secrets

/-! ## Alice -/

/-- Alice's coins: one row of each leaf. -/
abbrev Choices (n h : ℕ) := Fin (width n h 0) → ZMod (size n h 0)

/-- Decrypts row `i` of a table with the given tokens, and reads the result as a name and a token. -/
def decrypt (H : Hash n) (t v : ℕ) (table : ZMod (size n h t) → Output n) (i : ZMod (size n h t))
    (tokens : List (Word n)) : ZMod (size n h (t + 1)) × Word n :=
  let content := table i - H (rowInput t v i.val tokens)
  (num content.1, content.2)

section
variable (H : Hash n) (S : Secrets n h) (choices : Choices n h)

/-- The name and the token that Alice holds after the vertex `(t, v)`. She meets Bob's secrets only in his tables. -/
def held : (t v : ℕ) → ZMod (size n h (t + 1)) × Word n
  | 0, v => decrypt H 0 v (S.table H 0 v 0) (if hv : v < width n h 0 then choices ⟨v, hv⟩ else 0) []
  | t + 1, v =>
    let a (ℓ : Fin 4) := (held t (4 * v + ℓ)).1
    let tokens := List.ofFn fun ℓ : Fin 4 => (held t (4 * v + ℓ)).2
    decrypt H (t + 1) v (S.table H (t + 1) v fun ℓ => a ℓ - a 0) (a 0) tokens

/-- The offsets that Alice sends for a vertex. The first is always zero, and a leaf has none. -/
def offsets : (t v : ℕ) → Fin 4 → ZMod (size n h t)
  | 0, _, _ => 0
  | t + 1, v, ℓ => (held H S choices t (4 * v + ℓ)).1 - (held H S choices t (4 * v)).1

/-! ## The protocol -/

/-- Everything that the parties say. -/
structure Transcript (n h : ℕ) where
  /-- Alice's offsets, for the vertices of the levels `1, …, h`. -/
  offsets : (t : Fin h) → Fin (width n h (t + 1)) → Fin 4 → ZMod (size n h (t + 1))
  /-- Bob's tables, for the vertices of the levels `0, …, h`. -/
  tables : (t : Fin (h + 1)) → Fin (width n h t) → ZMod (size n h t) → Output n
  /-- Alice's names at the tops of the trees. -/
  names : Fin n → ZMod (size n h (h + 1))

/-- The run in which Bob has the secrets `S` and Alice makes the given choices. -/
def outcome : Outcome (Transcript n h) (Output n) where
  transcript :=
    { offsets := fun t v => offsets H S choices (t + 1) v
      tables := fun t v => S.table H t v (offsets H S choices t v)
      names := fun v => (held H S choices h v).1 }
  aliceKey := H (rowInput (h + 1) 0 0 (List.ofFn fun v : Fin n => (held H S choices h v).2))
  bobKey := H (S.rootInput fun v => (held H S choices h v).1)

end

/-- **Construction 4.2.** Bob draws a seed, and Alice draws one row of each leaf. -/
def construction (n h : ℕ) : KeyAgreement (Input n) (Output n) (Transcript n h) := fun H => do
  let z ← unif (Word n)
  let choices ← unif (Choices n h)
  pure (outcome H (.ofSeed H z) choices)

end SmallMemory
