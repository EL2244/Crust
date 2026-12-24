import ThreeXors.Definitions.AnyPredicate
import ThreeXors.Statements.LocalGenerators

/-! # Noisy parities, randomized predicates and distinct positions, in the working definitions

This file states that encryption and obfuscation follow from assumptions on noisy parities (sparse LPN), on noisy local
generators, on arbitrary randomized predicates, or on tuples with distinct positions. For noisy local generators, the
hint problem is also assumed to be hard. The file also states that the assumptions on randomized predicates imply the
assumption on noisy parities. Noise rates are rational constants a/b < 1/2. -/

namespace NoisyParity
open ThreeXors Local

/-! ## Noisy parities and noisy local generators

The key has n = 2^u bits, and there are 2^(u + ⌊u/d⌋) samples. Each sample has an independent noise bit of rate a/b. -/

/-- Noisy parities are pseudorandom. Each sample is the XOR of the key bits at k positions, plus a noise bit. The
positions are public, uniform and independent, so they may repeat. For all large n, circuits of a size that L allows
tell the positions and the samples together from uniform with advantage at most 1/4. -/
def ParitiesPseudorandom (k d a b : Nat) (L : Nat → Nat → Prop) : Prop :=
  ∃ N, ∀ u ≥ N, ∀ j, L u j →
    Fools (κ := Fin (2 ^ (u + u / d)) × Fin k × Fin u ⊕ Fin (2 ^ (u + u / d)))
      (pairs (tuples (tuples (bits u) k) (2 ^ (u + u / d)))
        (pairs (bits (2 ^ u)) (tuples (List.finRange b) (2 ^ (u + u / d)))))
      (fun (A, x, coin) =>
        Sum.elim (fun (i, l, t) => A i l t) fun i => (sum k fun l => nth x (binaryValue (A i l))) + flip a (coin i))
      (pairs (tuples (tuples (bits u) k) (2 ^ (u + u / d))) (bits _))
      (fun (A, y) => Sum.elim (fun (i, l, t) => A i l t) y) (2 ^ j) 4

/-- For all large n, there is a noisy local generator with the predicate P. Each sample applies P to the key bits at k
positions, which may repeat, and adds a noise bit. A circuit of size at most n^c computes the positions, as indicator
vectors, from a uniform public string w of p bits. The case p = 0 is that of a fixed hypergraph. Circuits of a size
that L allows tell the string and the samples together from uniform with advantage at most 1/(e · u). -/
def NoisyGenerator {k : Nat} (P : Bits (Fin k) → Fin 2) (d a b c e : Nat) (L : Nat → Nat → Prop) : Prop :=
  ∃ N, ∀ u ≥ N, ∃ (p : Nat) (place : Bits (Fin p) → Fin (2 ^ (u + u / d)) → Fin k → Fin (2 ^ u)),
    HasCircuit (κ := Fin (2 ^ (u + u / d)) × Fin k × Fin (2 ^ u))
      (fun w (i, l, x) => if place w i l = x then 1 else 0) (2 ^ (c * u)) ∧
    ∀ j, L u j →
      Fools (pairs (bits p) (pairs (bits (2 ^ u)) (tuples (List.finRange b) (2 ^ (u + u / d)))))
        (fun (w, x, coin) => Sum.elim w fun i => (P fun l => x (place w i l)) + flip a (coin i))
        (pairs (bits p) (bits (2 ^ (u + u / d))))
        (fun (w, y) => Sum.elim w y) (2 ^ j) (e * u)

/-! ## Conclusions from noisy parities and noisy local generators -/

/-- Each of two assumptions gives A in the polynomial case and X in the subexponential case.
(a) The first is `ParitiesPseudorandom` alone.
(b) The second is `NoisyGenerator` together with hardness of the hint problem. The constant e depends only on k, d and
b, and the hypergraph may depend on the size bound L. -/
def FromNoisyGenerators (A X : Prop) : Prop :=
  (∀ k d a b, 0 < d → 2 * a < b → InBothCases A X (ParitiesPseudorandom k d a b)) ∧
  ∀ k d b, 0 < d → ∃ e, 0 < e ∧
    ∀ (P : Bits (Fin k) → Fin 2) a c, 2 * a < b → InBothCasesWithHint A X (NoisyGenerator P d a b c e)

/-- **Schemes from noisy generators.** Each assumption in `FromNoisyGenerators` gives polynomial-time schemes. In the
polynomial case, there is an encryption scheme that is t^j-secure against adaptive chosen-ciphertext attacks for every
j. In the subexponential case, there are obfuscators with and without a common random string, and an encryption
scheme, all of them 2^t-secure. -/
def GivesSchemes : Prop :=
  FromNoisyGenerators (EncryptionExists fun j t => t ^ j)
    (ObfuscatorWithSetupExists ∧ ObfuscatorExists ∧ EncryptionExists fun _ t => 2 ^ t)

/-- **Circuit families from noisy generators.** Each assumption in `FromNoisyGenerators` gives obfuscators that are
families of circuits, for short inputs in the polynomial case and for all circuits in the subexponential case. -/
def GivesCircuitFamilies : Prop :=
  FromNoisyGenerators CircuitObfuscation.ShortObfuscation CircuitObfuscation.Obfuscation

end NoisyParity

namespace NoisyPredicate
open ThreeXors

/-! ## From randomized predicates to noisy parities

The assumption on a randomized predicate has a search form, `KeyHidden`, and a decision form, `LooksUniform`. The
condition `Varies P` says that the output distribution of P is not the same for all inputs. -/

/-- The assumption T implies that noisy parities of 60 d r key bits, with 2^(u + ⌊u/(4d)⌋) samples, are pseudorandom
at some noise rate a/b < 1/2. If T holds against every polynomial size, then they are pseudorandom against every
polynomial size. If T holds against `subexponentialSize s` with s > 0, then they are pseudorandom against
`subexponentialSize (2 * s)`. -/
def Gives (r d : Nat) (T : (Nat → Nat → Prop) → Prop) : Prop :=
  ∃ a b, 2 * a < b ∧
    ((∀ j, T (polynomialSize j)) →
      ∀ j, NoisyParity.ParitiesPseudorandom (60 * d * r) (4 * d) a b (polynomialSize j)) ∧
    ∀ s, 0 < s → T (subexponentialSize s) →
      NoisyParity.ParitiesPseudorandom (60 * d * r) (4 * d) a b (subexponentialSize (2 * s))

/-- **Noisy parities from any predicate.** Let P be a randomized predicate on k bits whose output distribution is not
constant. For some r with 1 ≤ r ≤ k, each form of the assumption on P implies that noisy parities of 60 d r key bits
are pseudorandom, in the sense of `Gives`. -/
def PredicateGivesParities : Prop :=
  ∀ k b d (P : Bits (Fin k) → Fin b → Fin 2), 0 < d → Varies P →
    ∃ r, 0 < r ∧ r ≤ k ∧ Gives r d (KeyHidden P d (rare k d)) ∧ Gives r d (LooksUniform P d)

/-- **From search to decision.** The search form for noisy parities of k key bits implies the decision form for noisy
parities of 60 d k key bits, with fewer samples and at some noise rate below 1/2, in the sense of `Gives`. -/
def SearchGivesDecision : Prop :=
  ∀ k d a b, 0 < k → 0 < d → 2 * a < b → Gives k d (KeyHidden (noisy (sum k) a b) d (rare k d))

/-! ## Conclusions from any predicate -/

/-- Each of three assumptions alone gives A in the polynomial case and X in the subexponential case.
(a) The first is the search form or the decision form for a randomized predicate P whose output distribution is not
constant. The search form bounds the adversary's success probability by 1 - 1/`rare`, and the decision form bounds
its advantage by 3/4.
(b) The second is the search form for a non-constant predicate Q with noise of rate a/b < 1/2, where a = 0 is allowed.
It bounds the success probability by 1/2.
(c) The third is one-wayness of Goldreich's function for any predicate Q, which need not be balanced. -/
def FromAnyPredicate (A X : Prop) : Prop :=
  (∀ k b d (P : Bits (Fin k) → Fin b → Fin 2), 0 < d → Varies P →
    InBothCases A X (KeyHidden P d (rare k d)) ∧ InBothCases A X (LooksUniform P d)) ∧
  (∀ k d a b (Q : Bits (Fin k) → Fin 2), 0 < d → 2 * a < b → (∃ z z', Q z ≠ Q z') →
    InBothCases A X (KeyHidden (noisy Q a b) d fun _ => 2)) ∧
  ∀ k d (Q : Bits (Fin k) → Fin 2), 0 < d → InBothCases A X (GoldreichOneWay Q d)

/-- **Noisy parities suffice for any predicate.** Suppose that pseudorandomness of noisy parities gives A in the
polynomial case and X in the subexponential case, for every k, every d > 0 and every noise rate a/b < 1/2. Then so
does each assumption in `FromAnyPredicate`. -/
def ParitiesSuffice : Prop :=
  ∀ A X, (∀ k d a b, 0 < d → 2 * a < b → InBothCases A X (NoisyParity.ParitiesPseudorandom k d a b)) →
    FromAnyPredicate A X

/-- **Schemes from any predicate.** Each assumption in `FromAnyPredicate` gives polynomial-time schemes. In the
polynomial case, there is an encryption scheme that is t^j-secure for every j. In the subexponential case, there are
obfuscators with and without a common random string, and an encryption scheme, all of them 2^t-secure. -/
def GivesSchemes : Prop :=
  FromAnyPredicate (EncryptionExists fun j t => t ^ j)
    (ObfuscatorWithSetupExists ∧ ObfuscatorExists ∧ EncryptionExists fun _ t => 2 ^ t)

/-- **Circuit families from any predicate.** Each assumption in `FromAnyPredicate` gives obfuscators that are families
of circuits, for short inputs in the polynomial case and for all circuits in the subexponential case. -/
def GivesCircuitFamilies : Prop :=
  FromAnyPredicate CircuitObfuscation.ShortObfuscation CircuitObfuscation.Obfuscation

end NoisyPredicate

namespace DistinctPositions
open ThreeXors

/-! ## Conclusions from tuples with distinct positions

The key has n bits, there are m(n) outputs, and the positions within each tuple are distinct. -/

/-- For every m that satisfies `Long`, each of two assumptions alone gives A and X in the sense of `From`.
(a) The first is weak one-wayness for any predicate Q.
(b) The second is the search form or the decision form for a randomized predicate P whose output distribution is not
constant. -/
def FromDistinctPositions (A X : Prop) : Prop :=
  ∀ m, Long m →
    (∀ k c (Q : Bits (Fin k) → Fin 2), From A X (OneWay Q m c)) ∧
    ∀ k b (P : Bits (Fin k) → Fin b → Fin 2), NoisyPredicate.Varies P →
      (∀ c, From A X (KeyHidden P m c)) ∧ From A X (LooksUniform P m)

/-- **Noisy parities suffice for distinct positions.** Suppose that pseudorandomness of noisy parities gives A in the
polynomial case and X in the subexponential case, for every k, every d > 0 and every noise rate a/b < 1/2. Then so
does each assumption in `FromDistinctPositions`. -/
def ParitiesSuffice : Prop :=
  ∀ A X, (∀ k d a b, 0 < d → 2 * a < b → InBothCases A X (NoisyParity.ParitiesPseudorandom k d a b)) →
    FromDistinctPositions A X

/-- **Schemes from distinct positions.** Each assumption in `FromDistinctPositions` gives polynomial-time schemes. In
the polynomial case, there is an encryption scheme that is t^j-secure for every j. In the subexponential case, there
are obfuscators with and without a common random string, and an encryption scheme, all of them 2^t-secure. -/
def GivesSchemes : Prop :=
  FromDistinctPositions (EncryptionExists fun j t => t ^ j)
    (ObfuscatorWithSetupExists ∧ ObfuscatorExists ∧ EncryptionExists fun _ t => 2 ^ t)

/-- **Circuit families from distinct positions.** Each assumption in `FromDistinctPositions` gives obfuscators that
are families of circuits, for short inputs in the polynomial case and for all circuits in the subexponential case. -/
def GivesCircuitFamilies : Prop :=
  FromDistinctPositions CircuitObfuscation.ShortObfuscation CircuitObfuscation.Obfuscation

end DistinctPositions
