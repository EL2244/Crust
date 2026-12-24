import Shared.Cryptography.Definitions.LocalFunctions
import Shared.Quantum.Definitions.PublicKey
import ThreeXors.Paper.StatementsInFull

/-! # Definitions for the exact statements (Section 5)

Theorem 1.1, in `Statements`, does not depend on this file. From Three XORs we take only `Description` and
`Description.run`, the descriptions of circuits that occur in the hint problem. -/

noncomputable section
namespace NoisyXor
open Complexity Cryptography Shared.Quantum Filter
open ThreeXors.Paper (Description)

/-! ## Attackers and conclusions (Section 5.1) -/

/-- The two strengths in which an assumption is made. -/
inductive Hardness
  | polynomial
  | subexponential

/-- A claim `Q u S` about keys of `n = 2 ^ u` bits and attackers of size `S` holds, for all large `n`, against every size
`n ^ i`, or against some size `2 ^ Θ(n ^ (1 / r))`. -/
def Hardness.Holds : Hardness → (ℕ → ℕ → Prop) → Prop
  | polynomial, Q => ∀ i, ∀ᶠ u in atTop, Q u (2 ^ (i * u))
  | subexponential, Q => ∃ r > 0, ∀ᶠ u in atTop, Q u (2 ^ 2 ^ (u / r))

/-- Classical circuits, or quantum circuits over a finite set of gates with one of the two kinds of advice. -/
inductive Attackers
  | classical
  | quantum (gates : Set QGate) (finite : IsGateSet gates) (advice : Advice)

namespace Attackers
variable {X Y : Type} [Bits X] [Bits Y]

/-- An attacker of size `S` answers every input `x` with a sample of `A x`. A classical attacker is a random circuit. -/
def Computes : Attackers → (X → Law Y) → ℕ → Prop
  | classical, A, S => ∃ C : Law (X → Y), (∀ f ∈ C.support, HasCirc f S) ∧ ∀ x, A x = C.map (· x)
  | quantum gates _ advice, A, S => HasQCirc gates advice A S

/-- No attacker of size `S` tells the two laws apart with advantage above `ε`. -/
def Indist (V : Attackers) (S : ℕ) (ε : ℝ) (μ ν : Law X) : Prop :=
  ∀ D : X → Law F2, V.Computes D S → advantage D μ ν ≤ ε

/-- The main conclusions of all the theorems. Polynomial hardness gives encryption secure against chosen ciphertexts.
Subexponential hardness also gives obfuscation, and both resist attackers of exponential size. -/
def PublicKeysExist : Attackers → Hardness → Prop
  | classical, .polynomial => CCAEncryptionExists Polynomially
  | classical, .subexponential => CCAEncryptionExists (AtSize (2 ^ ·)) ∧ ObfuscationExists (AtSize (2 ^ ·))
  | quantum gates _ advice, .polynomial => PostQuantumCCAEncryptionExists gates advice Polynomially
  | quantum gates _ advice, .subexponential =>
    PostQuantumCCAEncryptionExists gates advice (AtSize (2 ^ ·)) ∧ QObfuscationExists gates advice (AtSize (2 ^ ·))

end Attackers

/-! ## Any predicate (Section 5.2) -/

variable {k : ℕ}

/-- The paper's `m_d(u)`: for `n = 2 ^ u`, the number `n ^ (1 + 1 / d)` rounded down to a power of two. -/
def stretch (d u : ℕ) : ℕ := 2 ^ (u + u / d)

/-- The paper's `η_d(u)`, which is `2 ^ -Θ(n ^ γ)` for `γ = 1 / (20 d (k + 1))`. -/
def tiny (k d u : ℕ) : ℝ := 1 / 2 ^ 2 ^ (u / (20 * d * (k + 1)))

/-- The two models: the positions of a tuple may repeat, or they are distinct. -/
inductive Positions
  | any
  | distinct

/-- `m` independent tuples of `k` positions below `n`. -/
def Positions.tuples (n m k : ℕ) [NeZero n] : Positions → Law (Tuples n m k)
  | any => unif _
  | distinct => distinctTuples n m k

/-- A randomized predicate gives the law of an output for each value of its `k` arguments. -/
abbrev Predicate (k : ℕ) : Type := Str k → Law F2

/-- The ordinary predicate `P`, flipped with probability `μ`. -/
def withNoise (μ : ℝ) (P : Str k → F2) : Predicate k := fun z => (bernoulliBit μ).map (P z + ·)

/-- `x'` is the key `x`, or its complement if `P` cannot tell a string from its complement. -/
def SameKey {X : Type} (P : Predicate k) (x' x : X → F2) : Prop := x' = x ∨ (∀ z, P (z + 1) = P z) ∧ x' = x + 1

namespace Attackers
variable (V : Attackers) (model : Positions)

/-- From `m` samples, attackers of size `S` recover a key of `n` bits with probability at most `p`. -/
def KeyHidden (P : Predicate k) (n m S : ℕ) [NeZero n] (p : ℝ) : Prop :=
  ∀ A : Tuples n m k × Str m → Law (Str n), V.Computes A S →
    ((plantedLocal (model.tuples n m k) P).ex fun (seen, x) => (A seen).pr (SameKey P · x)) ≤ p

/-- Attackers of size `S` find some key with the given outputs with probability at most `p`. -/
def OneWay (P : Str k → F2) (n m S : ℕ) [NeZero n] (p : ℝ) : Prop :=
  ∀ A : Tuples n m k × Str m → Law (Str n), V.Computes A S →
    ((plantedLocal (model.tuples n m k) fun z => .pure (P z)).ex fun ((a, y), _) =>
      (A (a, y)).pr (localFunction P a · = y)) ≤ p

/-- Given the tuples, attackers of size `S` tell the outputs from independent bits of the law `ν` with advantage at most
`ε`. -/
def LooksIndependent (P : Predicate k) (ν : Law F2) (n m S : ℕ) [NeZero n] (ε : ℝ) : Prop :=
  V.Indist S ε ((plantedLocal (model.tuples n m k) P).map Prod.fst) ((model.tuples n m k).prod (ν.iid (Fin m)))

end Attackers

/-! ## Parities with one position in each block (Definition 9.2) -/

/-- The key `x` has a block of `2 ^ u` bits for each `h`. A parity sample is a uniform position in each block, and the sum of
the key bits there with noise of rate `μ`. -/
def paritySample {H : Type} [Fintype H] {u : ℕ} (μ : ℝ) (x : H → Str u → F2) : Law ((H → Str u) × F2) :=
  (unif (H → Str u)).bind fun a => (bernoulliBit μ).map fun e => (a, ∑ h, x h (a h) + e)

/-- `m` parity samples under one uniform key. -/
def paritySamples (H : Type) [Fintype H] (μ : ℝ) (u m : ℕ) : Law (Fin m → (H → Str u) × F2) :=
  (unif (H → Str u → F2)).bind fun x => (paritySample μ x).iid (Fin m)

/-! ## Noisy local generators and the hint problem (Section 5.3) -/

/-- A `k`-local map with key positions `X` and outputs `I`. Each output has `k` positions and the truth table of a
predicate. -/
abbrev LocalMap (k : ℕ) (X I : Type) : Type := I → (Fin k → X) × (Str k → F2)

/-- The outputs of `f` under a uniform key, each flipped with probability `μ`. -/
def noisyOutputs {X I : Type} [Finite X] [Finite I] (μ : ℝ) (f : LocalMap k X I) : Law (I → F2) :=
  (unif (X → F2)).bind fun x => Law.pi fun i => withNoise μ (f i).2 (x ∘ (f i).1)

/-- Some random `k`-local map from `n` to `m` bits has noisy outputs that look uniform to attackers who see the map. -/
def Attackers.HasNoisyGenerator (V : Attackers) (k : ℕ) (μ : ℝ) (n m S : ℕ) (ε : ℝ) : Prop :=
  ∃ F : Law (LocalMap k (Fin n) (Fin m)),
    V.Indist S ε (F.bind fun f => (noisyOutputs μ f).map (f, ·)) (F.prod (unif (Str m)))

/-- Two strings for each hidden bit `x v`. The circuit `g` has `n` inputs, `s` inner wires and `n` blocks of `n` outputs. The
string that the bit selects is block `v` of its output on `x`, and the other is uniform. -/
def hints {n s : ℕ} (g : Description n s (n * n)) (x : Str n) : Law (Fin n → F2 → Str n) :=
  law fun (other : Fin n → F2 → Str n) v b j => if b = x v then g.run x (finProdFinEquiv (v, j)) else other v b j

/-- The hint problem is solved in size `S` (Definition 5.6): one attacker finds the first hidden bit with advantage `1 / S`,
for every circuit and all hidden bits. -/
def Attackers.SolveHints (V : Attackers) (n s S : ℕ) [NeZero n] : Prop :=
  ∃ A : Description n s (n * n) × (Fin n → F2 → Str n) → Law F2, V.Computes A S ∧
    ∀ g x, 1 / 2 + 1 / (S : ℝ) ≤ (hints g x).ex fun Y => (A (g, Y)).pr (· = x 0)

end NoisyXor
