import LinearLength.Definitions

/-!
# Multipliers, the rank test and the scheme

The further notions that the numbered statements of Sections 3 to 5 mention. The results of the introduction can be read
without this file. A `LinearCode F E` is a subspace of `E → F`, and `bit t z` is the bit of `z` at the position `t`.
-/

noncomputable section

namespace LinearLength
open Complexity Cryptography Finset

variable {E F K : Type} [Field F] {k : ℕ}

/-! ## Multipliers (Section 3) -/

/-- The code `T|_S`, obtained by setting all coordinates outside `S` to zero. -/
def restricted (T : LinearCode F E) (S : Finset E) : LinearCode F E := T.map (LinearMap.mulLeft F (Set.indicator S 1))

/-- **Definition 3.1.** A space of `(γ, σ)`-multipliers is large everywhere, but small around each unknown. -/
structure Hypergraph.HasMultipliers (H : Hypergraph k) (T : LinearCode F H.Edge) (γ σ : ℝ) : Prop where
  large : ∀ S : Finset H.Edge, γ * #S ≤ (restricted T S).dim
  small : ∑ v, ((restricted T (H.edgesAt v)).dim : ℝ) ≤ σ * H.M

/-- The span of all products of a multiplier and one of the bits of the word `z`. -/
def products [Bits K] (T : LinearCode F E) (z : E → K) : LinearCode F E :=
  Submodule.span F {w | ∃ β ∈ T, ∃ t : Idx K, w = fun e => β e * (bit t (z e)).val}

/-- The codimension of that span on the positions in `C`. -/
def corank [Bits K] (T : LinearCode F E) (C : Finset E) (z : E → K) : ℕ := #C - (restricted (products T z) C).dim

/-- The unknowns are divided into `k` parts, one for each place in an edge. -/
def Hypergraph.IsPartite (H : Hypergraph k) : Prop := ∀ e e' i j, H.unknown e i = H.unknown e' j → i = j

/-- Any `a ≤ R` blocks contain at least `13.995 a` unknowns. -/
def Hypergraph.IsSparse (H : Hypergraph 15) (R : ℝ) : Prop := H.Expands 13.995 R

/-- A machine receives a field element as the table of its coordinates. -/
instance (n : ℕ) : Coded (GF n) := .comap _ (Module.finBasis F2 (GF n)).equivFun.injective

/-- The hypergraphs and bases of the codes can be computed in time polynomial in `M`. Given `m`, one machine goes
through the edges in some order, and prints the names of their unknowns and the entries of the basis vectors. -/
def AreExplicit [Coded F] (H : ℕ → Hypergraph k) (T : ∀ m, LinearCode F (H m).Edge) : Prop :=
  ∃ (edge : ∀ m, Fin (H m).M ≃ (H m).Edge) (name : ∀ m, (H m).Unknown ↪ ℕ)
    (basis : ∀ m, Module.Basis (Fin (T m).dim) F (T m)),
    PolyTimeIn (fun m => (H m).M) fun m e =>
      (fun i => name m ((H m).unknown (edge m e) i), fun j => (basis m j).val (edge m e))

/-! ## Encrypting a bit (Construction 4.2)

In the next few definitions, `A` and `x` are the values of the two secrets at the fifteen places of one block. -/

/-- The public key has an entry `(r, r', b)` for each corner of each block. -/
abbrev KeyEntry (K : Type) := K × K × K

abbrev KeyEntry.r (entry : KeyEntry K) : K := entry.1
abbrev KeyEntry.r' (entry : KeyEntry K) : K := entry.2.1
abbrev KeyEntry.b (entry : KeyEntry K) : K := entry.2.2

section
variable [Field K]

/-- The entry of corner `i`, and whether it is corrupted. -/
def drawEntry [Finite K] (η : ℝ) (A : Fin 15 → K) (i : Fin 6) : Law (KeyEntry K × Bool) := do
  let r ← nonzero K
  let r' ← nonzero K
  let corrupted ← coin η
  let u ← unif K
  let b := if corrupted then u else A (corner i) + r * A (side i) + r' * A (side (i - 1))
  return ((r, r', b), corrupted)

/-- A block is usable if none of its `b` is zero. -/
def Usable (key : Fin 6 → KeyEntry K) : Prop := ∀ i, (key i).b ≠ 0

/-- The nine values that the sender computes for a block. -/
def lineValue (key : Fin 6 → KeyEntry K) (x : Fin 15 → K) : Line → K
  | .inl i => x (side i) + (key i).r * x (corner i) + (key (i + 1)).r' * x (corner (i + 1))
  | .inr k =>
    x (diagonal k) + (key (nearEnd k)).b * x (corner (nearEnd k)) + (key (farEnd k)).b * x (corner (farEnd k))

open Classical in
/-- The part of a ciphertext that belongs to one block. If nothing is sent for the block, it is filled with zeros. -/
def encryptBlock [Finite K] (η : ℝ) (message : F2) (x : Fin 15 → K) (key : Fin 6 → KeyEntry K) : Law (Line → K) :=
  if Usable key then
    if message = 0 then Law.pi fun l => corrupt η (lineValue key x l) else unif (Line → K)
  else .pure 0

/-- The receiver's weighted sum of the nine values of a block. -/
def weightedSum (A : Fin 15 → K) (y : Line → K) : K := ∑ i, A (side i) * y (.inl i) + ∑ k, y (.inr k)

open Classical in
variable (K) in
/-- **Construction 4.2.** The secret key consists of `A`, whose values on the diagonals are not used, and the set of
usable blocks with no corrupted entry. Only decryption uses the multipliers `T`. -/
def scheme [Finite K] [Bits K] (η : ℝ) (H : Hypergraph 15) (T : LinearCode F H.Edge) :
    Encryption (H.Edge → Fin 6 → KeyEntry K) ((H.Unknown → K) × Finset H.Edge) F2 (H.Edge → Line → K) where
  gen := do
    let A ← unif (H.Unknown → K)
    let drawn ← Law.pi fun e => Law.pi (drawEntry η fun p => A (H.unknown e p))
    let key e i := (drawn e i).1
    return (key, A, ({e | Usable (key e) ∧ ∀ i, (drawn e i).2 = false} : Finset _))
  enc key message := do
    let x ← unif (H.Unknown → K)
    Law.pi fun e => encryptBlock η message (fun p => x (H.unknown e p)) (key e)
  dec := fun (A, C) y =>
    let z e := weightedSum (fun p => A (H.unknown e p)) (y e)
    some (if ψ η * H.M / 4 ≤ corank T C z then 0 else 1)

end

/-! ## What the test at low noise is given (Theorem 5.1) -/

/-- On the positions `U`, the code `L` has **uniform rate** `ρ`. -/
def HasUniformRate (L : LinearCode F E) (U : Finset E) (ρ : ℝ) : Prop :=
  L.dim = ρ * #U ∧ ∀ S ⊆ U, ρ * #S ≤ (restricted L S).dim

/-- The code `T` has rate at least `γ`, and around each unknown `v` it lies in the code `L v`, of uniform rate `ρ`. -/
structure Hypergraph.HasLocalCodes (H : Hypergraph k) (T : LinearCode F H.Edge) (L : H.Unknown → LinearCode F H.Edge)
    (γ ρ : ℝ) : Prop where
  large : γ * H.M ≤ T.dim
  contained : ∀ v, restricted T (H.edgesAt v) ≤ L v
  uniform : ∀ v, HasUniformRate (L v) (H.edgesAt v) ρ

/-- The input of the test: `M` triples of unknowns with numbers below `N`, matrices whose rows span `T` and each `L v`,
and the equations. -/
abbrev TestInput (F K : Type) := Σ M N : ℕ,
  (Fin M → Fin 3 → Fin N) × Matrix (Fin M) (Fin M) F × (Fin N → Matrix (Fin M) (Fin M) F) × (Fin M → Equation K)

end LinearLength
