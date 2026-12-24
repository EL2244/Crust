import ThreeXors.Statements.InFull
import ThreeXors.Statements.PostQuantum

/-! # The theorems in full, against quantum attackers

These are the three theorems of `Statements/InFull`, with quantum circuits for the attackers. A definition with the same name as
there is its quantum version. As in the paper, the probability of inverting is a constant below 1/2, and a public index has at most
n^c bits. This is the form in which they are proved. The form to read is in `Paper/QuantumStatements`. -/
noncomputable section
namespace ThreeXors.PostQuantum
open Complexity Cryptography Shared.Quantum
open InFull (ShortInputObfuscatorsExist PerfectObfuscatorsExist LocalMaps goldreich PolynomialStretch hintInstance BothGive)
variable (G : Set QGate) (advice : Advice)

/-! ## The conclusions -/

/-- `Obfuscator.Hides`, against quantum circuits. -/
def Hides {l t : ℕ} (O : CircuitObfuscation.Obfuscator l t) (S : ℕ) : Prop :=
  ∀ c c' : CircuitObfuscation.Code l t, CircuitObfuscation.run c = CircuitObfuscation.run c' →
    QIndist (X := Str O.len) G advice S (1 / S) (law fun ρ : Str O.coins => O.obf (append c ρ))
      (law fun ρ : Str O.coins => O.obf (append c' ρ))

/-- `ObfuscatorWithSetupExists`, against quantum circuits. -/
def SetupObfuscatorExists : Prop := ∃ (U : (t : ℕ) → ObfuscatorWithSetup t) (N : ℕ),
  ThreeXors.PolyTime _ _ (fun t => (U t).obf) ∧ ThreeXors.PolyTime _ _ (fun t => (U t).eval) ∧ ∀ t ≥ N,
    ((unif (Str (U t).pub)).pr fun w => ¬(((U t).fix w).Keeps ∧ Hides G advice ((U t).fix w) (2 ^ t))) ≤ 1 / 2 ^ t

/-- `ObfuscatorExists`, against quantum circuits. -/
def PlainObfuscatorExists : Prop := ∃ (O : (t : ℕ) → CircuitObfuscation.Obfuscator t t) (N : ℕ),
  ThreeXors.PolyTime _ _ (fun t => (O t).obf) ∧ ThreeXors.PolyTime _ _ (fun t => (O t).eval) ∧
    ∀ t ≥ N, AlmostAlwaysCorrect (O t) (2 ^ t) ∧ Hides G advice (O t) (2 ^ t)

/-- Parts (a) and (b) of the theorem "Encryption". -/
def PolynomialConclusions : Prop :=
  PostQuantumCCAEncryptionExists G advice Polynomially ∧ ShortInputObfuscatorsExist (Hides G advice)

/-- Parts (a) to (d) of the theorem "Obfuscation". -/
def SubexponentialConclusions : Prop :=
  PostQuantumCCAEncryptionExists G advice (AtSize (2 ^ ·)) ∧ PerfectObfuscatorsExist (Hides G advice) ∧
    SetupObfuscatorExists G advice ∧ PlainObfuscatorExists G advice

/-! ## The assumptions -/

/-- For all large n = 2^u, quantum circuits of a size that L allows invert Goldreich's function with m u outputs with probability at
most η. -/
def OneWay {k : ℕ} (P : Str k → F2) (m : ℕ → ℕ) (η : ℝ) (L : ℕ → ℕ → Prop) : Prop := ∃ N, ∀ u ≥ N, ∀ j, L u j →
  QOneWayFamily G advice (unif (Tuples (2 ^ u) (m u) k)) (localFunction P) (2 ^ j) η

/-- Quantum circuits of size S that see the public index tell the output from a uniform string with advantage at most 1/e. -/
def IsPseudorandom {p n m : ℕ} (F : Str p → Str n → Str m) (S e : ℕ) : Prop :=
  QIndist G advice S (1 / e) (law fun x : Str p × Str n => (x.1, F x.1 x.2)) (unif (Str p × Str m))

/-- The circuit for the index map is still a classical one. -/
def LocalGeneratorsExist (k d c e : ℕ) (L : ℕ → ℕ → Prop) : Prop :=
  ∃ N, ∀ u ≥ N, ∃ p ≤ 2 ^ (c * u), ∃ F : LocalMaps k p (2 ^ u) (2 ^ (u + u / d)),
    HasCircuit F.indexMap (2 ^ (c * u)) ∧ ∀ j, L u j → IsPseudorandom G advice F.run (2 ^ j) e

def GoldreichIsPseudorandom {k : ℕ} (P : Str k → F2) (d e : ℕ) (L : ℕ → ℕ → Prop) : Prop :=
  ∃ N, ∀ u ≥ N, ∀ j, L u j → IsPseudorandom G advice (goldreich P u (2 ^ (u + u / d))) (2 ^ j) e

/-- One quantum circuit of size Z finds the first hidden bit with probability at least 1/2 + 1/Z, for every g and x. -/
def HintHasSolver (n s Z : ℕ) : Prop :=
  ∃ A : (Fin (4 * (n + s + n * n) ^ 2) ⊕ Fin n × Fin 2 × Fin n → F2) → Law F2, HasQCirc G advice A Z ∧ ∀ g x,
    1 / 2 + 1 / (Z : ℝ) ≤ (unif (Fin n → Fin 2 → Str n)).ex fun z => (A (hintInstance g x z)).pr (· = nth x 0)

def HintProblemIsHard (L : ℕ → ℕ → Prop) : Prop :=
  ∃ N, ∀ u ≥ N, ∀ j, L u j → ¬HintHasSolver G advice (2 ^ u) ((2 ^ u) ^ 3) (2 ^ j)

/-! ## The theorems -/

/-- **Case (i).** All the conclusions follow from one-wayness, for every balanced predicate and every polynomial stretch. -/
def FromOneWayness : Prop :=
  ∀ G advice, IsUniversal G → ∀ k (P : Str k → F2) m, IsBalanced P → PolynomialStretch m → ∀ η : ℝ, η < 1 / 2 →
    InBothCases (PolynomialConclusions G advice) (SubexponentialConclusions G advice) (OneWay G advice P m η)

/-- **Case (ii).** They follow if Goldreich's function is pseudorandom, for any predicate. -/
def FromPseudorandomness : Prop := ∀ G advice, IsUniversal G → ∀ k d, 0 < d → ∃ e, 0 < e ∧ ∀ P : Str k → F2,
  InBothCases (PolynomialConclusions G advice) (SubexponentialConclusions G advice) (GoldreichIsPseudorandom G advice P d e)

/-- **Case (iii).** They follow from a local generator and a hard hint problem. -/
def FromLocalGenerators : Prop := ∀ G advice, IsUniversal G → ∀ k d, 0 < d → ∃ e, 0 < e ∧ ∀ c,
  BothGive (PolynomialConclusions G advice) (SubexponentialConclusions G advice)
    (LocalGeneratorsExist G advice k d c e) (HintProblemIsHard G advice)

end ThreeXors.PostQuantum
