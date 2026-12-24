import Homomorphic.Definitions
import Homomorphic.Paths.Rule
import Shared.Cryptography.Approximate.Permutations
import Shared.Cryptography.Noise.Sampling

/-!
# Tables (Section 7)

A table is everything that is published under one key: encryptions of the bits of a message `z`, and encryptions of zero for
reducing the weight. From a table and a sparse vector `u`, anyone can compute a light ciphertext whose value is probably `⟨u, z⟩`.
-/

noncomputable section
namespace Homomorphic
open Complexity Cryptography Finset
open Matrix (of)
open scoped Matrix

/-- The parameters of a table. -/
structure Shape where
  /-- The number of variables in a sample. -/
  k : ℕ
  /-- The number of blocks. -/
  M : ℕ
  /-- The dimension of a block. -/
  n : ℕ
  /-- The number of zero entries of a block. -/
  m : ℕ
  /-- The bound on the weight of a block. -/
  ℓ : ℕ
  /-- The noise rate is `1 / 2 ^ τ`. -/
  τ : ℕ

/-- The noise rate. -/
def Shape.η (D : Shape) : ℝ := 1 / 2 ^ D.τ

/-- A sample has at least three variables, the dimension is large enough, the noise rate is at most `1/16`, and the path rule is
less likely to fail on some vector than a sample is to be noisy. -/
structure Shape.Valid (D : Shape) : Prop where
  three_le : 3 ≤ D.k
  wide : 5 * D.k ≤ D.n
  ℓ_pos : 0 < D.ℓ
  quiet : D.η ≤ 1 / 16
  paths : (((fixedWeight D.n D.k).iid (Fin D.m)).pr fun rows => ¬AlwaysSucceeds D.k D.ℓ rows) ≤ D.η

theorem Shape.η_pos (D : Shape) : 0 < D.η := by unfold Shape.η; positivity

/-! ## Linear ciphertexts (Definition 7.1) -/

/-- A variable of a key: a block, and a position in it. -/
abbrev Variable (D : Shape) : Type := Fin D.M × Fin D.n

abbrev Key (D : Shape) : Type := Variable D → F2

/-- A linear ciphertext with at most `w` variables from each block: its vector, block by block, and its label. -/
abbrev Linear (D : Shape) (w : ℕ) : Type := (Fin D.M → Sparse D.n w) × F2

/-- A light linear ciphertext. -/
abbrev Light (D : Shape) : Type := Linear D D.ℓ

variable {D : Shape} {w : ℕ} {ι : Type}

def vector (c : Linear D w) : Variable D → F2 := fun p => dense (c.1 p.1) p.2

/-- The bit that `c` encrypts under the key `s`. -/
def value (s : Key D) (c : Linear D w) : F2 := c.2 + vector c ⬝ᵥ s

/-! ## Tables (Construction 7.2) -/

/-- The zero entries of each block, and a message entry for each element of `ι`. -/
abbrev Table (D : Shape) (ι : Type) : Type := (Fin D.M → Fin D.m → Sparse D.n D.k × F2) × (ι → Linear D D.k)

/-- The samples that go into a table, block by block. -/
abbrev Samples (D : Shape) (ι : Type) : Type := Fin D.M → Fin D.m ⊕ ι → Str D.n × F2

/-- A zero entry is a sample. A message entry is the sum of a bit of the message and one sample from every block. -/
def assemble (z : ι → F2) (x : Samples D ι) : Table D ι :=
  (fun j i => (sparse D.k (x j (.inl i)).1, (x j (.inl i)).2),
    fun p => (fun j => sparse D.k (x j (.inr p)).1, z p + ∑ j, (x j (.inr p)).2))

variable [Fintype ι]

/-- `Table(s, z)`, for the key `s` and the message `z`. -/
def table (s : Key D) (z : ι → F2) : Law (Table D ι) :=
  (Law.pi fun j => (sample D.k D.η fun q => s (j, q)).iid (Fin D.m ⊕ ι)).map (assemble z)

/-- **Construction 7.3.** Add the message entries that `u` selects to the bit `β`, and reduce the weight of each block with its
zero entries. If the path rule fails, the vector is cut short, and the output is light but meaningless. -/
def combine (T : Table D ι) (u : ι → F2) (β : F2) : Light D :=
  let v (j) := u ᵥ* of fun p => dense ((T.2 p).1 j)
  let rows (j i) := dense (T.1 j i).1
  let added (j) := reduce D.k D.ℓ (rows j) (v j)
  (fun j => sparse D.ℓ (v j + added j ᵥ* of (rows j)),
    β + (u ⬝ᵥ fun p => (T.2 p).2) + ∑ j, added j ⬝ᵥ fun i => (T.1 j i).2)

/-- The sender's copy of the bit `x`: a random set of the entries is added to `x`. -/
def encrypt {L : ℕ} (T : Table D (Fin L)) (x : F2) : Law (Light D) := law fun u : Str L => combine T u x

/-- The number `L` of encryptions of zero that the sender chooses from. It exceeds the length of a light ciphertext by `2 M + 1`. -/
def Shape.L (D : Shape) : ℕ := D.M * D.ℓ * (Nat.clog 2 D.n + 1) + 2 * D.M + 2

/-! ## Polynomial time

`PApprox` says that a law can be drawn from fair coins to any precision (Remark 7.5). -/

instance : Coded Shape := .comap (fun D => (D.k, D.M, D.n, D.m, D.ℓ, D.τ)) fun ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h => by
  cases h; rfl

section
variable {α : Type} {e : α → Tree} {D : α → Shape} {w : α → ℕ} {ι : α → Type} [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)]

@[ptime] theorem ptime_k (h : PTime e D) : PTime e fun a => (D a).k := PTree.fst h
@[ptime] theorem ptime_M (h : PTime e D) : PTime e fun a => (D a).M := (PTree.snd h).fst
@[ptime] theorem ptime_n (h : PTime e D) : PTime e fun a => (D a).n := (PTree.snd h).snd.fst
@[ptime] theorem ptime_m (h : PTime e D) : PTime e fun a => (D a).m := (PTree.snd h).snd.snd.fst
@[ptime] theorem ptime_ℓ (h : PTime e D) : PTime e fun a => (D a).ℓ := (PTree.snd h).snd.snd.snd.fst
@[ptime] theorem ptime_τ (h : PTime e D) : PTime e fun a => (D a).τ := (PTree.snd h).snd.snd.snd.snd
@[ptime] theorem ptime_L (h : PTime e D) : PTime e fun a => (D a).L := by unfold Shape.L; ptime

@[ptime] theorem ptime_vector {c : ∀ a, Linear (D a) (w a)} (hD : PTime e D) (hc : PTime e c) : PTime e fun a => vector (c a) := by
  unfold vector
  ptime

@[ptime] theorem ptime_value {s : ∀ a, Key (D a)} {c : ∀ a, Linear (D a) (w a)} (hD : PTime e D) (hs : PTime e s)
    (hc : PTime e c) : PTime e fun a => value (s a) (c a) := by
  unfold value
  ptime

@[ptime] theorem papprox_table {s : ∀ a, Key (D a)} {z : ∀ a, ι a → F2} (hD : PTime e D) (hs : PTime e s) (hz : PTime e z) :
    PApprox e fun a => table (s a) (z a) := by
  have := hz.listed
  have noise : PApprox e fun a => bernoulliBit (D a).η := (psample_inv_two_pow (t := fun a => (D a).τ) (by ptime)).approx
  unfold table sample assemble
  ptime

@[ptime] theorem ptime_combine {T : ∀ a, Table (D a) (ι a)} {u : ∀ a, ι a → F2} {β : α → F2} (hD : PTime e D) (hT : PTime e T)
    (hu : PTime e u) (hβ : PTime e β) : PTime e fun a => combine (T a) (u a) (β a) := by
  have := hu.listed
  dsimp only [combine]
  ptime

end

end Homomorphic
