import Shared.Cryptography.Definitions.Encryption
import Shared.LinearAlgebra.Definitions.Matrices
import Shared.Quantum.Definitions.Efficient

/-!
# MinRank, support learning, and the encryption scheme

These are the notions that the theorems of the introduction speak of. Everything is over the field with two elements.
-/

noncomputable section
namespace PlainMinRank
open Complexity Cryptography Shared.Quantum

/-! ## What "hard" means (Sections 6.2 and 18) -/

/-- The attackers: Boolean circuits, or quantum circuits over a finite gate set, with or without an advice state. -/
inductive Circuits
  | classical
  | quantum (G : Set QGate) (isGateSet : IsGateSet G) (advice : Advice)

/-- No circuit of this kind and of size `S` tells `μ` from `ν` with advantage above `ε`. -/
def Circuits.Indist {X : Type} [Bits X] (𝒞 : Circuits) (μ ν : Law X) (S : ℕ) (ε : ℝ) : Prop :=
  match 𝒞 with
  | .classical => μ ≈[S, ε] ν
  | .quantum G _ advice => QIndist G advice S ε μ ν

/-- No circuit of this kind and of size `S` tells `μ` from the uniform law with advantage above `ε`. -/
def Circuits.LooksUniform {X : Type} [Bits X] [Finite X] [Nonempty X] (𝒞 : Circuits) (μ : Law X) : ℕ → ℝ → Prop :=
  𝒞.Indist μ (unif X)

/-- The paper's three levels of hardness. -/
inductive Growth
  | polynomial
  | quasiPolynomial
  | subexponential

/-- The claim `P n S (1 / S)` holds for all large `n`: for every `S = n ^ j`, or for every `S = 2 ^ (log n) ^ j`, or for
some `S = 2 ^ n ^ θ`. -/
def Growth.holds : Growth → Level
  | .polynomial => Polynomially
  | .quasiPolynomial => fun P => ∀ j : ℕ, AtSize (fun n => 2 ^ Nat.log 2 n ^ j) P
  | .subexponential => Subexponentially

/-- A sequence of problems is hard if the instances `μ n` cannot be told from uniform strings. -/
def Hard (𝒞 : Circuits) (level : Growth) {X : ℕ → Type} [∀ n, Bits (X n)] [∀ n, Finite (X n)] [∀ n, Nonempty (X n)]
    (μ : ∀ n, Law (X n)) : Prop :=
  level.holds fun n => 𝒞.LooksUniform (μ n)

/-- The same, asked only of the sizes that are powers of two: each `n` is rounded down to one. -/
def HardAtPowersOfTwo (𝒞 : Circuits) (level : Growth) {X : ℕ → Type} [∀ n, Bits (X n)] [∀ n, Finite (X n)]
    [∀ n, Nonempty (X n)] (μ : ∀ n, Law (X n)) : Prop :=
  Hard 𝒞 level fun n => μ (2 ^ Nat.log 2 n)

/-! ## The problems (Definitions 1.1 and 6.4) -/

/-- Binary matrices with `m` rows and `b` columns. -/
abbrev Mat (m b : ℕ) : Type := Matrix (Fin m) (Fin b) F2

/-- The codeword `A(s)`: the combination of the public elements `A k` with the secret coefficients `s k`. -/
def codeword {K V : Type} [Fintype K] [AddCommGroup V] [Module F2 V] (A : K → V) (s : K → F2) : V := ∑ k, s k • A k

/-- **MinRank:** `K` uniform `m × b` matrices, and a codeword with noise of rank at most `r`. -/
def minRank (m b K r : ℕ) : Law ((Fin K → Mat m b) × Mat m b) := do
  let A ← unif (Fin K → Mat m b)
  let s ← unif (Str K)
  let L ← unif (Mat m r)
  let R ← unif (Mat r b)
  return (A, codeword A s + L * R)

/-- **Support learning:** `v` noisy codewords whose noise matrices have one left factor, and so one column space. -/
def supportLearning (m b K r v : ℕ) : Law ((Fin K → Mat m b) × (Fin v → Mat m b)) := do
  let A ← unif (Fin K → Mat m b)
  let s ← unif (Fin v → Str K)
  let L ← unif (Mat m r)
  let R ← unif (Fin v → Mat r b)
  return (A, fun i => codeword A (s i) + L * R i)

/-- `⌈n ^ x⌉`. -/
def power (n : ℕ) (x : ℝ) : ℕ := ⌈(n : ℝ) ^ x⌉₊

/-- MinRank at the point `(x, y)`: it has `n ^ x` matrices of side `n`, and noise of rank `n ^ y`. -/
abbrev minRankAt (x y : ℝ) (n : ℕ) := minRank n n (power n x) (power n y)

/-- Support learning at the point `(x, y)`, with `n ^ z` noisy codewords. -/
abbrev supportLearningAt (x y z : ℝ) (n : ℕ) := supportLearning n n (power n x) (power n y) (power n z)

/-- The search problem: an instance of MinRank, together with the secret that is to be found. -/
def searchMinRank (m b K r : ℕ) : Law (((Fin K → Mat m b) × Mat m b) × Str K) := do
  let A ← unif (Fin K → Mat m b)
  let s ← unif (Str K)
  let L ← unif (Mat m r)
  let R ← unif (Mat r b)
  return ((A, codeword A s + L * R), s)

/-- At the point `(x, y)`, classical circuits cannot find the secret. -/
def SecretIsHardToFind (level : Growth) (x y : ℝ) : Prop :=
  level.holds fun n => Unpredictable (searchMinRank n n (power n x) (power n y))

/-- The region Ω, above the line `K = (n / r)²`. -/
def InRegion (x y : ℝ) : Prop := 0 < x ∧ 0 < y ∧ y < 1 ∧ 2 < x + 2 * y

/-- The points with few matrices: fewer than `n`, and fewer than `(n / r)²`. -/
def FewMatrices (x y : ℝ) : Prop := 0 < x ∧ 0 < y ∧ x < 1 ∧ x + 2 * y < 2

/-- MinRank is hard at every point of Ω. -/
def RegionIsHard (𝒞 : Circuits) (level : Growth) : Prop := ∀ x y, InRegion x y → Hard 𝒞 level (minRankAt x y)

/-! ## The scheme (Construction 2.1) -/

/-- The inner product of two matrices, entry by entry. -/
def innerProduct {m b : Type} [Fintype m] [Fintype b] (A B : Matrix m b F2) : F2 := ∑ i, ∑ j, A i j * B i j

/-- The table of the inner products of the `A i` with the `F j`. -/
def table {m b k v : ℕ} (A : Fin k → Mat m b) (F : Fin v → Mat m b) : Mat k v := .of fun i j => innerProduct (A i) (F j)

/-- The scheme of Debris-Alazard, Gaborit, Neveu and Ruatta, with `K` public matrices and `v` noisy codewords. -/
def schemeWith (n r K v : ℕ) :
    Encryption ((Fin K → Mat n n) × (Fin v → Mat n n)) (Mat v K) F2 (Mat K v × Mat v v) where
  gen := do
    let A ← unif (Fin K → Mat n n)
    let S ← unif (Mat v K)
    let L ← unif (Mat n r)
    let R ← unif (Fin v → Mat r n)
    return ((A, fun i => codeword A (S i) + L * R i), S)
  enc := fun (A, B) message => do
    let L' ← unif (Fin v → Mat n r)
    let R' ← unif (Mat r n)
    let U ← unif (Mat v v)
    let F j := L' j * R'
    return (table A F, if message = 0 then table B F else U)
  dec := fun S (Z, Y) => some (if (Y + S * Z).rank ≤ r ^ 2 then 0 else 1)

/-- The scheme with the paper's parameters, `v = 8r²` and `K = (n² - v) / 2`. -/
abbrev scheme (n r : ℕ) := schemeWith n r ((n ^ 2 - 8 * r ^ 2) / 2) (8 * r ^ 2)

/-- Security of a one-bit scheme against chosen plaintexts: given the public key, the encryptions of 0 and 1 cannot be
told apart. -/
def Circuits.Secure {PK SK C : Type} [Bits PK] [Bits C] (𝒞 : Circuits) (E : Encryption PK SK F2 C) : ℕ → ℝ → Prop :=
  𝒞.Indist (E.view fun _ => 0) (E.view fun _ => 1)

end PlainMinRank
