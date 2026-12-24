import QuantumSponge.Definitions.Model

/-! # The sponge, the functions of SHA-3, and Merkle–Damgård -/

noncomputable section
namespace QuantumSponge
open Shared.Quantum
variable {Φ Msg Block Ω : Type} {r c b : ℕ}

/-- Bit `i` of a string that is continued by zeros. -/
def Word.bit (s : Word b) (i : ℕ) : Bit := if h : i < b then s ⟨i, h⟩ else 0

/-! ## The sponge -/

/-- Adds the block `m` to the first `r` bits of the state, its outer part. -/
def addBlock (s : Word b) (m : Word r) : Word b := fun i => s i + m.bit i

/-- The state to which a path, a sequence of blocks, leads from the initial value. -/
def absorb (φ : Word b → Word b) (iv : Word b) (p : List (Word r)) : Word b := p.foldl (fun s m => φ (addBlock s m)) iv

/-- The sponge with the rate `r`, a state of `b` bits and `d` output bits, over the function `f φ`. Squeezing one more block is
the same as absorbing a block of zeros. -/
def sponge (f : Φ → Word b → Word b) (iv : Word b) (pad : Msg → List (Word r)) (d : ℕ∞) : Mode Φ Msg where
  hash φ := fun (M, i) => (absorb (f φ) iv (pad M ++ List.replicate (i / r) 0)).bit (i % r)
  length _ := d
  evaluations := fun (M, n) => (pad M).length + (n - 1) / r

/-- The sponge over a permutation. -/
abbrev permutationSponge (iv : Word b) (pad : Msg → List (Word r)) (d : ℕ∞) : Mode (Equiv.Perm (Word b)) Msg :=
  sponge (fun φ => ⇑φ) iv pad d

/-! ## Queries along a path -/

/-- A kind of construction query (Definition 7.1). The basis state `u` names a path of the tree `paths`, and the answer is any function
`γ u` of the values, of `b` bits each, at the nonempty prefixes of that path. -/
structure ConstructionQuery (paths : Finset (List Block)) (b : ℕ) : Type where
  (size width : ℕ)
  path : Fin size → paths
  γ : Fin size → List (Word b) → Word width

namespace ConstructionQuery
variable {paths : Finset (List Block)} (κ : ConstructionQuery paths b)

abbrev Register : Type := Fin κ.size × Word κ.width

/-- The query to `f`. In a tree, all the prefixes are in `paths`. -/
def op [DecidableEq Block] (f : paths → Word b) : Op κ.Register :=
  standardOracle fun u => κ.γ u ((κ.path u).val.inits.tail.map fun p => if h : p ∈ paths then f ⟨p, h⟩ else 0)

def cost : ℕ := Finset.univ.sup fun u => (κ.path u).val.length

end ConstructionQuery

/-! ## Padding -/

/-- No padded message is empty, or is another padded message followed by blocks of zeros. -/
structure SpongeCompliant (pad : Msg → List (Word r)) : Prop where
  ne_nil : ∀ M, pad M ≠ []
  eq_of_append : ∀ M M' j, pad M = pad M' ++ List.replicate j 0 → M = M'

/-- Cuts a string into blocks of `r` bits, and fills the last with zeros. -/
def blocks (r : ℕ) (s : List Bit) : List (Word r) :=
  (List.range ((s.length + r - 1) / r)).map fun j i => s.getD (j * r + i) 0

/-- The rule 10*. -/
def pad10 (r : ℕ) (M : List Bit) : List (Word r) := blocks r (M ++ [1])

/-- The rule 10*1, which SHA-3 uses. -/
def pad101 (r : ℕ) (M : List Bit) : List (Word r) :=
  blocks r (M ++ [1] ++ List.replicate ((r - (M.length + 2) % r) % r) 0 ++ [1])

/-- Some fixed blocks, the message, a fixed suffix of at most 8 bits, and then 10* or 10*1. SHA-3, SHAKE and Ascon pad in this
way, and so do their customized forms for each fixed customization. -/
def UsualPadding (pad : List Bit → List (Word r)) : Prop :=
  ∃ (start : List (Word r)) (suffix : List Bit), suffix.length ≤ 8 ∧
    ∃ rule ∈ [pad10 r, pad101 r], pad = fun M => start ++ rule (M ++ suffix)

/-! ## Several functions over one primitive -/

/-- The hash functions `C i` as one function of `(i, M)`. Its ideal counterpart is a family of independent random oracles. -/
def Mode.family {ι : Type} (C : ι → Mode Φ Msg) : Mode Φ (ι × Msg) where
  hash φ := fun ((i, M), j) => (C i).hash φ (M, j)
  length := fun (i, M) => (C i).length M
  evaluations := fun ((i, M), n) => (C i).evaluations (M, n)

/-- The six functions of FIPS 202. -/
inductive SHA3 : Type
  | sha3_224 | sha3_256 | sha3_384 | sha3_512 | shake128 | shake256
  deriving DecidableEq

namespace SHA3

def capacity : SHA3 → ℕ
  | sha3_224 => 448 | sha3_256 => 512 | sha3_384 => 768 | sha3_512 => 1024 | shake128 => 256 | shake256 => 512

def length : SHA3 → ℕ∞
  | sha3_224 => 224 | sha3_256 => 256 | sha3_384 => 384 | sha3_512 => 512 | shake128 | shake256 => ⊤

def suffix : SHA3 → List Bit
  | shake128 | shake256 => [1, 1, 1, 1] | _ => [0, 1]

/-- The function `f`, with any permutation in the place of Keccak-p. -/
def mode (f : SHA3) : Mode (Equiv.Perm (Word 1600)) (List Bit) :=
  permutationSponge 0 (fun M => pad101 (1600 - f.capacity) (M ++ f.suffix)) f.length

end SHA3

/-! ## Merkle–Damgård -/

/-- Iterates a compression function over the padded message, and returns the first `d` bits of the last chaining value. -/
def merkleDamgard (iv : Word b) (pad : Msg → List Block) (d : ℕ) : Mode (Block × Word b → Word b) Msg where
  hash φ := fun (M, i) => ((pad M).foldl (fun s m => φ (m, s)) iv).bit i
  length _ := d
  evaluations := fun (M, _) => (pad M).length

/-- An iterated construction over a function from `Ω` to states of `r + c` bits (Definition 11.1). An input of the function shows the
inner part of the state from which it was made. The whole state is output at the paths in `whole`, which are not extended. -/
structure Iterated (Block Ω : Type) (r c : ℕ) : Type where
  innerOf : Ω → Word c
  input : Word (r + c) → Block → Ω
  iv : Word (r + c)
  (paths whole : Finset (List Block))
  input_injective : ∀ s, (input s).Injective
  innerOf_input : ∀ s m i, innerOf (input s m) i = s.bit (r + i)
  nil_notMem : [] ∉ paths
  parent_mem : ∀ p m, p ++ [m] ∈ paths → (p = [] ∨ p ∈ paths) ∧ p ∉ whole
  whole_subset : whole ⊆ paths

namespace Iterated
variable (C : Iterated Block Ω r c)

def state (φ : Ω → Word (r + c)) (p : C.paths) : Word (r + c) := p.val.foldl (fun s m => φ (C.input s m)) C.iv

/-- What is output of the states `s`, continued by zeros. -/
def output [DecidableEq Block] (s : C.paths → Word (r + c)) (p : C.paths) : Word (r + c) :=
  fun i => if i < r ∨ p.val ∈ C.whole then s p i else 0

/-- The input does not depend on the outer part of the state. -/
def IgnoresOuter : Prop := ∀ s s' : Word (r + c), (∀ i : Fin (r + c), r ≤ i → s i = s' i) → C.input s = C.input s'

end Iterated

end QuantumSponge
