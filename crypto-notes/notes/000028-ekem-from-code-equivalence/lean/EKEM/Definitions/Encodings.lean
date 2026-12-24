import EKEM.Definitions.Scheme
import EKEM.Definitions.Strings

/-! # Public keys and ciphertexts as strings (Section 7.4)

A byte is eight bits, the least significant first. -/

noncomputable section
namespace EKEM
open Module Finset
variable {N : ℕ}

/-! ## Lists -/

/-- Appends zeros, up to the next multiple of `m` bits. -/
def padTo (m : ℕ) (x : List Bool) : List Bool := first (x.length ⌈/⌉ m * m) (padded x)

/-- Three symbols go in two bytes. -/
def encodeSymbols (s : List F) : List Bool :=
  (List.range (s.length ⌈/⌉ 3)).flatMap fun i => binary 16 (∑ j ∈ range 3, 37 ^ j * (s.getD (3 * i + j) 0).val)

/-- The indicator vector of a set on the first `length` indices, in whole bytes. -/
def encodeSet (length : ℕ) (S : Finset (Fin N)) : List Bool := padTo 8 (first length fun i => ∃ j ∈ S, j.val = i)

/-- The entries of `v` at the indices in `S`. -/
def entries (v : Fin N → F) (S : Finset (Fin N)) : List F := S.sort.map v

def encodeMessage (K : Message) : List Bool := encodeSymbols (.ofFn K)

/-! ## Public keys -/

/-- The byte that identifies the parameters. -/
def setByte : List Bool := binary 8 56

/-- The symbols are those of `M` above the diagonal, of `(B A)` and of the pad. -/
def PublicKey.encode (pk : PublicKey) : List Bool :=
  binary 8 1 ++ setByte ++ pk.seed ++ encodeSet (half + w) pk.P ++ encodeSymbols
    (pk.P.sort.flatMap (fun i => entries (pk.T i) {j ∈ pk.P | i < j}) ++
      pk.P.sort.flatMap (fun i => entries (pk.T i) pk.Pᶜ) ++ entries pk.t pk.P ++ entries pk.t pk.Pᶜ)

def decodeKey (x : List Bool) : Option PublicKey := solution fun pk => pk.Valid ∧ pk.encode = x

/-! ## Ciphertexts -/

/-- The form on pairs of blocks. -/
def pairDot (u v : Block × Block) : F := blockDot u.1 v.1 - blockDot u.2 v.2

/-- Each space has dimension `G`, with a number that is a function of the two blocks. Moreover `Vperp` is the orthogonal
complement of `V`, and that of `Γ` is `Γ` with the two blocks exchanged. -/
structure Spaces.Valid (S : Spaces) : Prop where
  isGraph : ∀ X ∈ [S.V, S.Vperp, S.Γ], finrank F X = G ∧ ∀ τ, (0, τ) ∈ X → τ = 0
  orthogonal : ∀ u ∈ S.V, ∀ v ∈ S.Vperp, pairDot u.1 v.1 = 0
  lagrangian : ∀ u ∈ S.Γ, ∀ v ∈ S.Γ, pairDot u.1 v.1.swap = 0

/-- A pair of blocks `(x, z)` and `(x', z')`, written as `(x, x', z, -z')`. -/
def pairRow (u : Block × Block) : Fin (G + G) → F := Fin.append (Fin.append u.1.1 u.2.1) (Fin.append u.1.2 (-u.2.2))

/-- The first object of a ciphertext: the reduced echelon basis of `V`, and then the vector `θ` that vanishes at its
pivots and gives the numbers on `Vperp`. -/
def encodeV (V Vperp : Relation) : List Bool :=
  let P := pivots (image (fun u => pairRow u.1) V)
  let basis i := Classical.epsilon fun u => u ∈ V ∧ ∀ j ∈ P, pairRow u.1 j = if j = i then 1 else 0
  let θ := Classical.epsilon fun θ => (∀ j ∈ P, pairRow θ j = 0) ∧ ∀ u ∈ Vperp, pairDot u.1 θ = u.2
  encodeSet (G + G) P ++ encodeSymbols
    (P.sort.flatMap (fun i => entries (pairRow (basis i).1) Pᶜ ++ [(basis i).2]) ++ entries (pairRow θ) Pᶜ)

/-- The second object: after `(Xᵢ, Zᵢ)` is replaced by `(Zᵢ, -Xᵢ)` wherever `Xᵢ` is not a pivot, `Γ` has a basis
`(1 Σ)` with `Σ` symmetric. -/
def encodeΓ (Γ : Relation) : List Bool :=
  let X (u : (Block × Block) × F) : Fin G → F := Fin.append u.1.1.1 u.1.2.1
  let Z (u : (Block × Block) × F) : Fin G → F := Fin.append u.1.2.2 (-u.1.1.2)
  let P := pivots (image X Γ)
  let basis i := Classical.epsilon fun u => u ∈ Γ ∧ ∀ j, (if j ∈ P then X u j else Z u j) = if j = i then 1 else 0
  encodeSet G Pᶜ ++ encodeSymbols
    ((List.finRange G).flatMap (fun i =>
        entries (fun j => if j ∈ P then Z (basis i) j else -X (basis i) j) {j | i ≤ j}) ++
      .ofFn fun i => (basis i).2)

def Spaces.encode (S : Spaces) : List Bool := encodeV S.V S.Vperp ++ encodeΓ S.Γ

/-- A ciphertext consists of the spaces and a tag of 272 bytes. -/
def decodeCiphertext (x : List Bool) : Option (Spaces × List Bool) :=
  solution fun (S, tag) => S.Valid ∧ tag.length = 8 * 272 ∧ S.encode ++ tag = x

end EKEM
