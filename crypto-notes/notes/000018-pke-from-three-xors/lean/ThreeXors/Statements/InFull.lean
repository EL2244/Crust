import ThreeXors.Definitions

/-! # The theorems in full, in the working definitions

These are the three theorems of the paper's section of that name, in the form in which the proof reaches them. The form for the
reader is in the folder `Paper`. They add two conclusions to the main theorem, and allow two other assumptions.

As in `ThreeXors.Definitions`, keys and seeds have n = 2^u bits, n^(1 + 1/d) is rounded down to 2^(u + ⌊u/d⌋), and L allows the
size 2^j if `L u j` holds. -/
namespace ThreeXors.InFull
open CircuitObfuscation

/-! ## Obfuscators that are families of circuits -/

/-- f has at most T inputs, T outputs and T gates. -/
def HasSize {a b : Nat} (f : Bits (Fin a) → Bits (Fin b)) (T : Nat) : Prop := a ≤ T ∧ b ≤ T ∧ HasCircuit f T
def ComputedByCircuits {l t : Nat} (O : Obfuscator l t) (T : Nat) : Prop := HasSize O.obf T ∧ HasSize O.eval T

section
/-! `Secure O S` says that O is S-secure. In this file it is `O.Hides S`. -/
variable (Secure : ∀ {l t : Nat}, Obfuscator l t → Nat → Prop)

/-- There are perfectly correct obfuscators for A log t inputs that are t^j-secure for every j. Their size t^a does not depend on
A, so it is below that of the truth table by any desired power of t. -/
def ShortInputObfuscatorsExist : Prop := ∃ a, ∀ A, ∃ O : (t : Nat) → Obfuscator (A * t.log2) t,
  (∀ t, (O t).Keeps) ∧ ∀ j, ∃ N, ∀ t ≥ N, ComputedByCircuits (O t) (t ^ a) ∧ Secure (O t) (t ^ j)
/-- There are perfectly correct obfuscators of polynomial size for t inputs that are 2^t-secure. -/
def PerfectObfuscatorsExist : Prop := ∃ (O : (t : Nat) → Obfuscator t t) (a N : Nat),
  (∀ t, ComputedByCircuits (O t) (t ^ a + a)) ∧ (∀ t, (O t).Keeps) ∧ ∀ t ≥ N, Secure (O t) (2 ^ t)
end

/-- Parts (a) and (b) of the theorem "Encryption". -/
def PolynomialConclusions : Prop := (EncryptionExists fun j t => t ^ j) ∧ ShortInputObfuscatorsExist Obfuscator.Hides
/-- Parts (a) to (d) of the theorem "Obfuscation". -/
def SubexponentialConclusions : Prop := (EncryptionExists fun _ t => 2 ^ t) ∧ PerfectObfuscatorsExist Obfuscator.Hides ∧
  ObfuscatorWithSetupExists ∧ ObfuscatorExists

/-! ## Local generators -/

/-- For a uniform public index w and a uniform seed s, circuits of size S that see w tell F w s from a uniform string with
advantage at most 1/e. -/
def IsPseudorandom {p n m : Nat} (F : Bits (Fin p) → Bits (Fin n) → Bits (Fin m)) (S e : Nat) : Prop :=
  ∀ A : Bits (Fin p ⊕ Fin m) → Bits Unit, HasCircuit A S →
    Close (prob (pairs (bits p) (bits n)) fun (w, s) => A (Sum.elim w (F w s)) () = 1)
      (prob (pairs (bits p) (bits m)) fun (w, y) => A (Sum.elim w y) () = 1) e

/-- A collection of k-local maps from n bits to m bits. For each output, the public index of p bits selects k positions and a
predicate. With p = 0 this is a single map. -/
structure LocalMaps (k p n m : Nat) : Type where
  position : Bits (Fin p) → Fin m → Fin k → Fin n
  predicate : Bits (Fin p) → Fin m → Bits (Fin k) → Fin 2
def LocalMaps.run {k p n m : Nat} (F : LocalMaps k p n m) (w : Bits (Fin p)) (s : Bits (Fin n)) : Bits (Fin m) :=
  fun i => F.predicate w i fun a => s (F.position w i a)
/-- The index map writes out the positions, as indicator vectors, and the truth tables of the predicates. -/
def LocalMaps.indexMap {k p n m : Nat} (F : LocalMaps k p n m) (w : Bits (Fin p)) :
    Bits (Fin m × (Fin k × Fin n ⊕ Bits (Fin k)))
  | (i, .inl (a, x)) => if F.position w i a = x then 1 else 0
  | (i, .inr z) => F.predicate w i z

/-- For all large n, some collection of k-local maps with an index map of size n^c is pseudorandom with advantage 1/e. -/
def LocalGeneratorsExist (k d c e : Nat) (L : Nat → Nat → Prop) : Prop :=
  ∃ N, ∀ u ≥ N, ∃ (p : Nat) (F : LocalMaps k p (2 ^ u) (2 ^ (u + u / d))),
    HasCircuit F.indexMap (2 ^ (c * u)) ∧ ∀ j, L u j → IsPseudorandom F.run (2 ^ j) e

/-! ## Goldreich's function -/

/-- Goldreich's function with the predicate P, M outputs, the hypergraph z and the key K. -/
def goldreich {k : Nat} (P : Bits (Fin k) → Fin 2) (u M : Nat) (z : Bits (Fin (M * (k * (2 ^ u).log2))))
    (K : Bits (Fin (2 ^ u))) : Bits (Fin M) :=
  listOutputs (outputBit P u) M (Sum.elim z K)
/-- For all large n = 2^u, the number m u of outputs lies between n^(1 + 1/d) and n^c. -/
def PolynomialStretch (m : Nat → Nat) : Prop := ∃ d c N, 0 < d ∧ ∀ u ≥ N, 2 ^ (u + u / d) ≤ m u ∧ m u ≤ 2 ^ (c * u)
/-- `GoldreichOneWay`, with m u outputs. -/
def GoldreichIsOneWay {k : Nat} (P : Bits (Fin k) → Fin 2) (m : Nat → Nat) (L : Nat → Nat → Prop) : Prop :=
  ∃ N, ∀ u ≥ N, ∀ j, L u j → ∀ A : _ → Bits (Fin (2 ^ u)), HasCircuit A (2 ^ j) →
    prob (pairs (bits _) (bits (2 ^ u))) (fun (z, K) =>
      goldreich P u (m u) z (A (Sum.elim z (goldreich P u (m u) z K))) = goldreich P u (m u) z K) ≤ 1 / 2
/-- The first n^(1 + 1/d) outputs are pseudorandom with advantage 1/e, given the hypergraph. -/
def GoldreichIsPseudorandom {k : Nat} (P : Bits (Fin k) → Fin 2) (d e : Nat) (L : Nat → Nat → Prop) : Prop :=
  ∃ N, ∀ u ≥ N, ∀ j, L u j → IsPseudorandom (goldreich P u (2 ^ (u + u / d))) (2 ^ j) e

/-! ## The hint problem -/

/-- An instance consists of the description of a circuit and of two labels of n bits for each of the n hidden bits. The circuit
has n inputs, s inner wires and n output strings of n bits. -/
abbrev HintInstance (n s : Nat) : Type := Bits (Fin (4 * (n + s + n * n) ^ 2) ⊕ Fin n × Fin 2 × Fin n)
/-- The instance for the circuit g and the hidden bits x. The label that bit a selects is output a of g on x, and the other label
is taken from the coins z. -/
def hintInstance {n s : Nat} (g : Bits (Fin (4 * (n + s + n * n) ^ 2))) (x : Bits (Fin n)) (z : Fin n → Fin 2 → Bits (Fin n)) :
    HintInstance n s :=
  Sum.elim g fun (a, b, j) => if b = x a then wire (n + s + n * n) g x (n + s + (a * n + j)) else z a b j
/-- A random circuit of size Z finds the first hidden bit with probability at least 1/2 + 1/Z, for every g and x. -/
def HintHasSolver (n s Z : Nat) : Prop :=
  ∃ (r : Nat) (A : Fin (r + 1) → HintInstance n s → Bits Unit), (∀ ω, HasCircuit (A ω) Z) ∧ ∀ g x,
    1 / 2 + 1 / (Z : Rat) ≤ prob (pairs (List.finRange (r + 1)) (tuples (tuples (bits n) 2) n)) fun (ω, z) =>
      A ω (hintInstance g x z) () = nth x 0
/-- For all large n, the hint problem with n hidden bits and n^3 inner wires has no solver of a size that L allows. -/
def HintProblemIsHard (L : Nat → Nat → Prop) : Prop := ∃ N, ∀ u ≥ N, ∀ j, L u j → ¬HintHasSolver (2 ^ u) ((2 ^ u) ^ 3) (2 ^ j)

/-- Like `InBothCases`, for two assumptions T and H. Their subexponential sizes may differ. -/
def BothGive (P X : Prop) (T H : (Nat → Nat → Prop) → Prop) : Prop :=
  ((∀ j, T (polynomialSize j)) → (∀ j, H (polynomialSize j)) → P) ∧
    ∀ r r', 0 < r → 0 < r' → T (subexponentialSize r) → H (subexponentialSize r') → X

/-! ## The theorems -/

/-- **Encryption and Obfuscation.** All the conclusions follow from one-wayness, for every balanced predicate and every
polynomial stretch. -/
def FromOneWayness : Prop := ∀ k (P : Bits (Fin k) → Fin 2) m, IsBalanced P → PolynomialStretch m →
  InBothCases PolynomialConclusions SubexponentialConclusions (GoldreichIsOneWay P m)

/-- **Local generators (a).** They follow from any local generator with n^(1 + 1/d) outputs and a small constant advantage, if
the hint problem is hard. -/
def FromLocalGenerators : Prop := ∀ k d, 0 < d → ∃ e, 0 < e ∧ ∀ c,
  BothGive PolynomialConclusions SubexponentialConclusions (LocalGeneratorsExist k d c e) HintProblemIsHard

/-- **Local generators (b).** They follow if Goldreich's function is pseudorandom, for any predicate. -/
def FromPseudorandomness : Prop := ∀ k d, 0 < d → ∃ e, 0 < e ∧ ∀ P : Bits (Fin k) → Fin 2,
  InBothCases PolynomialConclusions SubexponentialConclusions (GoldreichIsPseudorandom P d e)

end ThreeXors.InFull
