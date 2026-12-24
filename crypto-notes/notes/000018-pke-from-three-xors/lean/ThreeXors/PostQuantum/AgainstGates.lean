import ThreeXors.Statements.InFull
import ThreeXors.PostQuantum.PuncturedKeys

/-! # The theorems against circuits with extra gates

This is the point at which the classical proof hands over to the quantum one. Every attacker, in the assumptions and in
the conclusions, may use the extra gates G. The schemes use none. The conclusions have some security to spare, and they
bound the size of the honest circuits, since both are needed to pass to quantum attackers.

These definitions do not occur in any final statement. -/
namespace ThreeXors.AgainstGates
open CircuitObfuscation InFull
variable (G : ExtraGates.Gates)

/-! ## The assumptions -/

/-- Goldreich's function with 2^u inputs and m u outputs is inverted with probability at most 1/2 at every cost 2^j that
`L u j` allows, for all large u. -/
def OneWay {k : Nat} (P : Bits (Fin k) → Fin 2) (m : Nat → Nat) (L : Nat → Nat → Prop) : Prop :=
  ∃ N, ∀ u ≥ N, ∀ j, L u j → ∀ A : _ → Bits (Fin (2 ^ u)), ExtraGates.HasCircuit G A (2 ^ j) →
    prob (pairs (bits _) (bits (2 ^ u))) (fun (z, K) =>
      goldreich P u (m u) z (A (Sum.elim z (goldreich P u (m u) z K))) = goldreich P u (m u) z K) ≤ 1 / 2

/-- The output of F on a uniform seed looks uniform next to the public index, to cost S and with advantage 1/e. -/
def Pseudorandom {p n m : Nat} (F : Bits (Fin p) → Bits (Fin n) → Bits (Fin m)) (S e : Nat) : Prop :=
  Fools G (pairs (bits p) (bits n)) (fun (w, s) => Sum.elim w (F w s))
    (pairs (bits p) (bits m)) (fun (w, y) => Sum.elim w y) S e

/-- There are k-local generators from 2^u to 2^(u + u/d) bits, with index maps of size 2^(c u), that have advantage at
most 1/e at the costs that L allows. -/
def Generators (k d c e : Nat) (L : Nat → Nat → Prop) : Prop :=
  ∃ N, ∀ u ≥ N, ∃ (p : Nat) (F : LocalMaps k p (2 ^ u) (2 ^ (u + u / d))),
    HasCircuit F.indexMap (2 ^ (c * u)) ∧ ∀ j, L u j → Pseudorandom G F.run (2 ^ j) e

/-- Goldreich's function with 2^(u + u/d) outputs is pseudorandom with advantage 1/e, at the costs that L allows. -/
def GoldreichPseudorandom {k : Nat} (P : Bits (Fin k) → Fin 2) (d e : Nat) (L : Nat → Nat → Prop) : Prop :=
  ∃ N, ∀ u ≥ N, ∀ j, L u j → Pseudorandom G (goldreich P u (2 ^ (u + u / d))) (2 ^ j) e

/-- The hint problem with n = 2^u hidden bits and n³ gates has no solver at the costs that L allows. -/
def HardHints (L : Nat → Nat → Prop) : Prop :=
  ∃ N, ∀ u ≥ N, ∀ j, L u j → ¬ExtraGates.HintSolved G (2 ^ u) ((2 ^ u) ^ 3) (2 ^ j)

/-! ## The conclusions -/

/-- There is one polynomial-time scheme that, for every j and all large t, is correct and has punctured keys at the
bound `S j t`. -/
def PuncturedEncryption (S : Nat → Nat → Nat) : Prop := ∃ E : Nat → Scheme,
  PolyTime _ _ (fun t => (E t).key) ∧ PolyTime _ _ (fun t => (E t).enc) ∧ PolyTime _ _ (fun t => (E t).dec) ∧
    ∀ j, ∃ N, ∀ t ≥ N, Correct (E t) (S j t) ∧ Punctured G (E t) (S j t)

/-- Circuits of cost S tell apart the obfuscations of two equivalent descriptions with advantage at most 1/S. -/
def Hides {l t : Nat} (O : Obfuscator l t) (S : Nat) : Prop := ∀ c c' : Code l t, run c = run c' →
  Fools G (bits O.coins) (fun ρ => O.obf (append c ρ)) (bits O.coins) (fun ρ => O.obf (append c' ρ)) S S

/-- There is a polynomial-time obfuscator without setup that is correct for almost all coins and has security 2^(4t). -/
def PlainObfuscator : Prop := ∃ (O : (t : Nat) → Obfuscator t t) (a N : Nat),
  PolyTime _ _ (fun t => (O t).obf) ∧ PolyTime _ _ (fun t => (O t).eval) ∧
    ∀ t ≥ N, ComputedByCircuits (O t) (t ^ a) ∧ AlmostAlwaysCorrect (O t) (2 ^ t) ∧ Hides G (O t) (2 ^ (4 * t))

/-- There is a polynomial-time obfuscator that, for almost all common random strings, is perfectly correct and has
security 2^(4t). -/
def SetupObfuscator : Prop := ∃ (U : (t : Nat) → ObfuscatorWithSetup t) (a N : Nat),
  PolyTime _ _ (fun t => (U t).obf) ∧ PolyTime _ _ (fun t => (U t).eval) ∧
    ∀ t ≥ N, (∀ w, ComputedByCircuits ((U t).fix w) (t ^ a)) ∧
      prob (bits (U t).pub) (fun w => ¬(((U t).fix w).Keeps ∧ Hides G ((U t).fix w) (2 ^ (4 * t)))) ≤
        1 / ((2 ^ t : Nat) : Rat)

/-- The conclusions of Theorem 11.1 against G, with punctured keys in place of security against chosen ciphertexts. -/
def Polynomial : Prop := (PuncturedEncryption G fun j t => t ^ j) ∧ ShortInputObfuscatorsExist (Hides G)

/-- The conclusions of Theorem 11.2 against G, with punctured keys, and with security 2^(4t) in place of 2^t. -/
def Subexponential : Prop := (PuncturedEncryption G fun _ t => 2 ^ (4 * t)) ∧
  (PerfectObfuscatorsExist fun O S => Hides G O (S ^ 4)) ∧ SetupObfuscator G ∧ PlainObfuscator G

/-- Theorems 11.1 to 11.3 against G. This is a form of Proposition 30.6. -/
structure Theorems : Prop where
  /-- Theorems 11.1 and 11.2, for any polynomial number of outputs. -/
  oneWayness : ∀ k (P : Bits (Fin k) → Fin 2) m, IsBalanced P → PolynomialStretch m →
    InBothCases (Polynomial G) (Subexponential G) (OneWay G P m)
  /-- Theorem 11.3(a). -/
  localGenerators : ∀ k d, 0 < d → ∃ e, 0 < e ∧ ∀ c,
    BothGive (Polynomial G) (Subexponential G) (Generators G k d c e) (HardHints G)
  /-- Theorem 11.3(b). -/
  pseudorandomness : ∀ k d, 0 < d → ∃ e, 0 < e ∧ ∀ P : Bits (Fin k) → Fin 2,
    InBothCases (Polynomial G) (Subexponential G) (GoldreichPseudorandom G P d e)

end ThreeXors.AgainstGates
