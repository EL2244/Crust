import Mathlib
import Shared.Probability.Fourier.Definitions
import Shared.Algebra.MvPolynomial.Defs
import Shared.Complexity.Definitions.Circuit
import Shared.Complexity.Definitions.DecisionTree
import Shared.Complexity.Definitions.PolyTime
import Shared.Quantum.Definitions.Efficient
/-!
# Definitions

A point of the cube is a function `ι → Bool`. Fields, polynomials and ranks are Mathlib's. These notions come from the
shared library:

* `bitSign b` is (-1)^b, `Cube.chi S` is the parity of the bits in `S` as a sign, `Cube.coeff f S` is the Fourier
  coefficient, and `Cube.levelL1 f k` is L_{1,k}(f).
* `Law α` is a probability distribution of finite support, with `μ.pr` and `μ.ex`; `unif α` is the uniform one.
* `HasCubeDegreeLE g d` says that a polynomial of total degree at most `d` agrees with `g` on {0,1}^ι.
* A `Restriction` fixes some of the variables, and `fixed.fill x` takes the others from `x`.
* `InSizeDepth (.andOrMod p) f s h` says that an AC⁰[p] circuit of size `s` and depth `h` computes `f`.
* `PolyTime` is polynomial time on a Turing machine, with numbers in unary.
* A `QProgram` writes a quantum circuit, runs it on |0…0⟩, measures every qubit and computes its answer from the
  outcome. `IsPolyTime` says that Turing machines write the circuit and compute the answer in polynomial time.
-/
noncomputable section
namespace FourierGrowth
open Complexity Shared.Quantum

variable {ι : Type}

/-! ## The noisy norm -/

/-- The function (-1)^f. -/
def plusMinus (f : (ι → Bool) → Bool) (x : ι → Bool) : ℝ := bitSign (f x)

/-- The function `f` with the real values 0 and 1. -/
def zeroOne (f : (ι → Bool) → Bool) (x : ι → Bool) : ℝ := if f x then 1 else 0

/-- The noisy norm ‖F‖_ρ of equation (1.1). -/
def noisyNorm [Fintype ι] (ρ : ℝ) (F : (ι → Bool) → ℝ) : ℝ := ∑ S : Finset ι, ρ ^ S.card * |Cube.coeff F S|

/-- ρ_d, the fraction of the bits that the noise keeps for degree `d`. -/
def rho (d : ℕ) : ℝ := 1 / (11 * (d : ℝ) ^ 2)

/-! ## Polynomials -/

/-- A polynomial of degree at most `d` over `K` is 1 where `f` is true and 0 where `f` is false. -/
def HasDegree (K : Type) [CommRing K] (f : (ι → Bool) → Bool) (d : ℕ) : Prop :=
  HasCubeDegreeLE (fun x => if f x then (1 : K) else 0) d

/-- The value P(x) of a matrix of polynomials at a point of the cube. -/
def valueAt {K : Type} [Field K] {R : ℕ} (P : Matrix (Fin R) (Fin R) (MvPolynomial ι K)) (x : ι → Bool) :
    Matrix (Fin R) (Fin R) K :=
  P.map (MvPolynomial.eval (cubePoint x))

/-- F_P(x) = rank P(x) / R. -/
def normalizedRank {K : Type} [Field K] {R : ℕ} (P : Matrix (Fin R) (Fin R) (MvPolynomial ι K)) (x : ι → Bool) : ℝ :=
  (valueAt P x).rank / R

/-- The Boolean radius ρ*_d: the largest ρ at which all polynomials of degree `d` over F₂, in any number of
variables, have noisy norm at most 1. -/
def booleanRadius (d : ℕ) : ℝ :=
  sSup {ρ | 0 ≤ ρ ∧ ∀ (n : ℕ) (f : (Fin n → Bool) → Bool), HasDegree (ZMod 2) f d → noisyNorm ρ (plusMinus f) ≤ 1}

/-! ## Noise, parities and restrictions -/

/-- Each bit of `x` is kept with probability `ρ`, and otherwise replaced with a random bit. -/
def addNoise [Fintype ι] (ρ : ℝ) (x : ι → Bool) : Law (ι → Bool) :=
  Law.pi fun i => (coin ρ).bind fun keep => if keep then Law.pure (x i) else unif Bool

/-- The XOR of the bits in `S`. -/
def parity (S : Finset ι) (x : ι → Bool) : Bool := Odd (S.filter fun i => x i).card

/-- The random string `X` is ε-biased. -/
def IsBiased (ε : ℝ) (X : Law (ι → Bool)) : Prop := ∀ S : Finset ι, S.Nonempty → |X.ex (Cube.chi S)| ≤ ε

/-- The function `f` with some of its variables fixed. -/
def restrict (f : (ι → Bool) → Bool) (fixed : Restriction ι) (x : ι → Bool) : Bool := f (fixed.fill x)

/-! ## Pseudorandom generators -/

/-- An explicit generator. It is given the length `n` of its output, a bound `r` on the complexity of the tests (such
as their degree), and the number `m` = log(1/ε). Its time is polynomial in the three of them. -/
structure Generator where
  seedLength : (n r m : ℕ) → ℕ
  output : (n r m : ℕ) → (seed : List Bool) → Fin n → Bool
  seedLength_polyTime : PolyTime fun a : ℕ × ℕ × ℕ => seedLength a.1 a.2.1 a.2.2
  output_polyTime : PolyTime fun a : ℕ × ℕ × ℕ × List Bool => output a.1 a.2.1 a.2.2.1 a.2.2.2

/-- The output of the generator on a uniform seed. -/
def Generator.outputLaw (G : Generator) (n r m : ℕ) : Law (Fin n → Bool) :=
  (unif (Fin (G.seedLength n r m) → Bool)).map fun seed => G.output n r m (List.ofFn seed)

/-- The random string `X` fools `f` with error ε. -/
def Fools [Fintype ι] (X : Law (ι → Bool)) (f : (ι → Bool) → Bool) (ε : ℝ) : Prop :=
  |X.ex (zeroOne f) - (unif (ι → Bool)).ex (zeroOne f)| ≤ ε

/-! ## Forrelation -/

/-- The Fourier transform of a string of 2^m numbers, normalized to be orthogonal. -/
def hadamard {m : ℕ} (v : (Fin m → Bool) → ℝ) (a : Fin m → Bool) : ℝ :=
  (∑ b : Fin m → Bool, (∏ i, bitSign (a i && b i)) * v b) / √(2 ^ m)

/-- Start from the first string, alternately take the Fourier transform and multiply by the next string, and
average the entries of the result. -/
def forrelationOf {m : ℕ} : List ((Fin m → Bool) → ℝ) → ℝ
  | [] => 0
  | first :: rest => (unif (Fin m → Bool)).ex (rest.foldl (fun v next a => hadamard v a * next a) first)

/-- The positions in `ℓ` strings of length 2^m. -/
abbrev Position (ℓ m : ℕ) := Fin ℓ × (Fin m → Bool)

/-- The ℓ-fold forrelation of `ℓ` strings of bits, which are read as signs. -/
def forrelation {ℓ m : ℕ} (x : Position ℓ m → Bool) : ℝ := forrelationOf (List.ofFn fun j a => bitSign (x (j, a)))

/-- `f` accepts when the forrelation is at least `yes`, and rejects when it is at most `no` in absolute value. -/
def SolvesForrelation {ℓ m : ℕ} (yes no : ℝ) (f : (Position ℓ m → Bool) → Bool) : Prop :=
  ∀ x, (yes ≤ forrelation x → f x = true) ∧ (|forrelation x| ≤ no → f x = false)

/-! ## Quantum algorithms -/

/-- A quantum algorithm for `ℓ` strings of length 2^m. Its input is the number `m`, and it sees the strings only
through its circuit. A gate `.inl _` is NOT, CNOT, Toffoli, Hadamard or a power of T, and `.inr j` queries string `j`. -/
abbrev QuantumAlgorithm (ℓ : ℕ) := QProgram (Fin ℓ) ℕ fun _ => Bool

/-- The number of queries in the circuit. -/
def queries {ℓ : ℕ} (A : QuantumAlgorithm ℓ) (m : ℕ) : ℕ := (A.code m).countP (·.1.isRight)

/-- A query to string `j` is a gate on `m` qubits, which multiplies |a⟩ by the sign at position `a`. -/
def queryGate {ℓ m : ℕ} (x : Position ℓ m → Bool) (j : Fin ℓ) : QGate :=
  ⟨m, Matrix.diagonal fun a => if x (j, a) then -1 else 1⟩

/-- `A` solves the problem at every length, with error at most 1/3. -/
def QuantumSolvesForrelation {ℓ : ℕ} (yes no : ℝ) (A : QuantumAlgorithm ℓ) : Prop :=
  ∀ (m : ℕ) (x : Position ℓ m → Bool), (yes ≤ forrelation x → 2 / 3 ≤ A.prob (queryGate x) m (· = true)) ∧
    (|forrelation x| ≤ no → A.prob (queryGate x) m (· = true) ≤ 1 / 3)

end FourierGrowth
