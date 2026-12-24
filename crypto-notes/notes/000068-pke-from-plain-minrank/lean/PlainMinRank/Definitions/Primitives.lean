import PlainMinRank.Definitions

/-!
# The designed distributions

The proof passes through three primitives, which are also the way into MinRank for reductions from other problems. Each
asks only that some distribution exists. It need not be samplable. The theorems of the introduction do not mention them.

Throughout, `N` is the logarithm of the paper's size parameter `t`, rounded down.
-/

noncomputable section
namespace PlainMinRank
open Complexity Cryptography

/-! ## Families of matrices (Section 6.3) -/

/-- The compression families with inner dimensions `(a, w)`: all members share one left factor and one right factor. -/
def compression {J p m : Type} (a w : ℕ) : Set (J → Matrix p m F2) :=
  {E | ∃ (L : Matrix p (Fin a) F2) (R : J → Matrix (Fin a) m F2) (Y : J → Matrix p (Fin w) F2)
    (X : Matrix (Fin w) m F2), ∀ j, E j = L * R j + Y j * X}

/-- **Two-sided stationary MinRank** (Definition 6.4(b)): MinRank on families of `b` matrices of size `p × m`, whose noise
is a uniform compression family. -/
def twoSidedMinRank (p m b K a w : ℕ) : Law ((Fin K → Fin b → Mat p m) × (Fin b → Mat p m)) := do
  let A ← unif (Fin K → Fin b → Mat p m)
  let s ← unif (Str K)
  let L ← unif (Mat p a)
  let R ← unif (Fin b → Mat a m)
  let Y ← unif (Fin b → Mat p w)
  let X ← unif (Mat w m)
  return (A, codeword A s + fun j => L * R j + Y j * X)

/-! ## Circuits of XOR and AND gates -/

/-- An affine form in `M` inputs and `g` gates: its constant term, and its two lists of coefficients. -/
abbrev Form (M g : ℕ) : Type := F2 × Str M × Str g

def Form.eval {M g : ℕ} (φ : Form M g) (inputs : Str M) (gates : Str g) : F2 := φ.1 + φ.2.1 ⬝ᵥ inputs + φ.2.2 ⬝ᵥ gates

/-- A circuit with `M` inputs and `g` gates, each the product of two affine forms in the inputs and the earlier gates. It
outputs one bit and `M` strings of `k` bits. -/
structure XorAndCircuit (M g k : ℕ) where
  gate : ∀ v : Fin g, Form M v × Form M v
  hidden : Form M g
  label : Fin M → Fin k → Form M g

namespace XorAndCircuit
variable {M g k : ℕ}

/-- An attacker is given the coefficients of all the forms. -/
instance : Bits (XorAndCircuit M g k) :=
  ⟨Idx ((∀ v : Fin g, Form M v × Form M v) × Form M g × (Fin M → Fin k → Form M g)),
    fun i C => bit i (C.gate, C.hidden, C.label)⟩

/-- The value of the gate `v` on the input `u`. -/
def value (C : XorAndCircuit M g k) (u : Str M) (v : Fin g) : F2 :=
  let earlier (w : Fin v) := C.value u ⟨w, w.2.trans v.2⟩
  (C.gate v).1.eval u earlier * (C.gate v).2.eval u earlier
termination_by v.1

/-- The circuit with a table of labels. The labels that `u` selects are the outputs on `u`, and the others are uniform. -/
def withLabels (C : XorAndCircuit M g k) (u : Str M) : Law (XorAndCircuit M g k × (Fin M → F2 → Str k)) :=
  law fun inactive : Fin M → Str k =>
    (C, fun i β e => if β = u i then (C.label i e).eval u (C.value u) else inactive i e)

end XorAndCircuit

/-! ## The three primitives (Definitions 6.3, 6.5 and 6.6) -/

/-- The constants that the primitives are stated with. -/
structure Constants where
  (ρ lam c : ℕ)
  (μ γ : ℝ)
  valid : 1 ≤ ρ ∧ 1 ≤ lam ∧ 2 ≤ c ∧ 1 < μ ∧ μ < 2 ∧ 0 < γ

namespace Circuits
variable (𝒞 : Circuits)

/-- There is a **pad distribution**: public elements, a secret and noise, with any joint law, such that the noisy codeword
looks uniform given the public elements. -/
def HasPad {V : Type} [AddCommGroup V] [Module F2 V] [Bits V] [Finite V] (K : ℕ) (noise : Set V) (S : ℕ) (ε : ℝ) : Prop :=
  ∃ P : Law ((Fin K → V) × Str K × V), (∀ x ∈ P.support, x.2.2 ∈ noise) ∧
    𝒞.Indist (P.map fun (A, s, E) => (A, codeword A s + E)) ((P.map fun (A, _, _) => A).prod (unif V)) S ε

/-- **Common-support pads** with parameters `(ρ, lam)` exist in the range `(dmin, lmax)`. -/
def HasCommonSupportPads (ρ lam N dmin lmax S : ℕ) (ε : ℝ) : Prop :=
  ∀ l d g, Even g → dmin ≤ 2 * ρ * g → 2 * ρ * g ≤ d → 4 * lam * d ≤ N → 6 * lam * d ≤ l → l ≤ lmax →
    𝒞.HasPad (V := Fin (2 ^ d) → Mat (2 ^ l) (2 ^ l)) (2 ^ (2 * ρ * g)) (compression (2 ^ (l - g)) (2 ^ (l - g))) S ε

/-- There is a **planted low-rank system**: equations that look uniform, and have a solution of low rank. -/
def HasPlantedSystem (μ γ : ℝ) (l S : ℕ) (ε : ℝ) : Prop :=
  ∃ P : Law (Fin (power (2 ^ l) μ) → Mat (2 ^ (l - 1)) (2 ^ (l - 1))), 𝒞.LooksUniform P S ε ∧
    ∀ H ∈ P.support, ∃ W, (∀ i, innerProduct (H i) W = 0) ∧ W 0 0 = 1 ∧ W.rank ≤ (2 : ℝ) ^ ((μ - 1 - 2 * γ) * l)

/-- There is a **hinting circuit**: a random key and circuit such that the first output, `τ`, stays hidden from someone who
sees the circuit and all the labels. -/
def HasHintingCircuit (c M k S : ℕ) (ε : ℝ) : Prop :=
  ∃ P : F2 → Law (Str M × XorAndCircuit M ((M * k) ^ c / 2) k),
    (∀ τ u C, (u, C) ∈ (P τ).support → C.hidden.eval u (C.value u) = τ) ∧
    𝒞.Indist ((P 0).bind fun (u, C) => C.withLabels u) ((P 1).bind fun (u, C) => C.withLabels u) S ε

/-- Hinting circuits with `M` inputs exist. -/
def HasHintingCircuits (c M N S : ℕ) (ε : ℝ) : Prop :=
  2 ≤ M ∧ ∀ k, 2 ≤ k → k ≤ 2 ^ N → 𝒞.HasHintingCircuit c M k S ε

/-- All three primitives exist, at sizes down to `2 ^ (N / B)`. The paper writes `η` for `1 / B`. -/
structure HasPrimitives (κ : Constants) (B N S : ℕ) (ε : ℝ) : Prop where
  pads : 𝒞.HasCommonSupportPads κ.ρ κ.lam N (N / B) (B * N) S ε
  planted : ∀ l, N / B ≤ l → l ≤ N → 𝒞.HasPlantedSystem κ.μ κ.γ l S ε
  hints : ∃ M ≤ 2 ^ (N / B), 𝒞.HasHintingCircuits κ.c M N S ε

/-! ## What the primitives give (Theorem 7.3) -/

/-- Uniform instances are hard in every shape that has enough public matrices, with a margin `t ^ e`, and sizes up to
`t ^ C`. -/
structure AllShapesAreHard (C : ℕ) (e : ℝ) (t S : ℕ) (ε : ℝ) : Prop where
  support : ∀ m b K r v : ℕ, m ≤ t ^ C → b ≤ t ^ C → K ≤ t ^ C → v ≤ t ^ C → (t : ℝ) ^ e ≤ r → 2 * r ≤ m →
    (t : ℝ) ^ e * m * max (v : ℝ) (b / r) ≤ K * r → 𝒞.LooksUniform (supportLearning m b K r v) S ε
  twoSided : ∀ p m b K r : ℕ, p ≤ t ^ C → m ≤ t ^ C → b ≤ t ^ C → K ≤ t ^ C → (t : ℝ) ^ e ≤ r → 2 * r ≤ m →
    (t : ℝ) ^ e * max 1 (b / r : ℝ) ≤ p → (t : ℝ) ^ e * m ≤ K * r → 𝒞.LooksUniform (twoSidedMinRank p m b K (p / 32) r) S ε

/-! ## The simpler primitives of Part IV -/

/-- **MinRank pads** with parameters `(ξ, c)` exist from `dmin` on (Definition 21.1). They are pads on single matrices. -/
def HasMatrixPads (ξ c N dmin S : ℕ) (ε : ℝ) : Prop :=
  ∀ l a, dmin ≤ l → l ≤ N → l ≤ 2 ^ 38 * c ^ 4 * ξ ^ 8 * a → a ≤ l →
    𝒞.HasPad (min (2 ^ (ξ * a)) (4 ^ l)) {E : Mat (2 ^ l) (2 ^ l) | E.rank ≤ 2 ^ (l - a)} S ε

/-- The hypothesis (Pads-and-hints) of Section 21.2, where `ρ = 48cξ²`. -/
structure HasPadsAndHints (ξ c N dmin M S : ℕ) (ε : ℝ) : Prop where
  divisible : 4 * (48 * c * ξ ^ 2) ∣ dmin
  large : (20 * (48 * c * ξ ^ 2)) ^ 2 * N ≤ dmin ^ 2
  fewInputs : 2 * M ≤ 2 ^ (dmin / (48 * c * ξ ^ 2))
  pads : 𝒞.HasMatrixPads ξ c N dmin S ε
  hints : 𝒞.HasHintingCircuits c M N S ε

/-- There is a **branching-program generator** (Definition 23.1). A public program `W` of length `Q` and width `2 ^ d` reads
a seed `x` of `m` symbols in the order `read`. The first `2 ^ dmin` entries of the first row of its value look uniform, given
the program. -/
def HasProgramGenerator (dmin L d S : ℕ) (ε : ℝ) : Prop :=
  ∃ (fits : 2 ^ dmin ≤ 2 ^ d) (m Q : ℕ) (read : Fin Q → Fin m)
    (P : Law ((Fin Q → Str d → Mat (2 ^ d) (2 ^ d)) × (Fin m → Str d))),
    m < 2 ^ (L - 1) ∧ 1 ≤ Q ∧ Q ≤ 2 ^ d ∧
    𝒞.Indist
      (P.map fun (W, x) => (W, fun n => (List.ofFn fun i => W i (x (read i))).reverse.prod 0 (Fin.castLE fits n)))
      ((P.map fun (W, _) => W).prod (unif (Str (2 ^ dmin)))) S ε

end Circuits

/-- Statement (d) of Theorem 7.1: for some constants, the three primitives exist at all polynomially related sizes. -/
def PrimitivesExist (𝒞 : Circuits) (level : Growth) : Prop :=
  ∃ κ, ∀ B, 0 < B → level.holds fun t => 𝒞.HasPrimitives κ B (Nat.log 2 t)

/-- The same, with pads on single matrices in place of pads on families. -/
def SingleMatrixPrimitivesExist (𝒞 : Circuits) (level : Growth) : Prop :=
  ∃ (ξ : ℕ) (κ : Constants), 2 ≤ ξ ∧ ∀ B, 0 < B → level.holds fun t S ε =>
    let N := Nat.log 2 t
    𝒞.HasMatrixPads ξ κ.c N (N / B) S ε ∧ (∀ l, N / B ≤ l → l ≤ N → 𝒞.HasPlantedSystem κ.μ κ.γ l S ε) ∧
      ∃ M ≤ 2 ^ (N / B), 𝒞.HasHintingCircuits κ.c M N S ε

/-- The region Ω for rectangular matrices: MinRank is hard whenever `Kr²` exceeds `mb` by a power of `n` (Theorem 14.2(i)). -/
def RectangularRegionIsHard (𝒞 : Circuits) (level : Growth) : Prop :=
  ∀ (C : ℕ) (e : ℝ), 0 < e → level.holds fun n S ε => ∀ m b K r : ℕ, m ≤ n ^ C → b ≤ n ^ C → K ≤ n ^ C →
    (n : ℝ) ^ e ≤ r → 2 * r ≤ min m b → (n : ℝ) ^ e * m * b ≤ K * r ^ 2 → 𝒞.LooksUniform (minRank m b K r) S ε

end PlainMinRank
