import LpnObfuscation.Definitions

/-! # The exact statements (Section 7)

These statements use LPN only at dimensions that are powers of two, and they have further conclusions. Most are made for
classical and quantum attackers at once. A reader of `Statements` does not need this file.

A claim holds *at level* `L` if it holds for size `2 ^ L` and advantage `2 ^ -L`. -/

noncomputable section
namespace LpnObfuscation
open Complexity Cryptography Shared.Quantum Filter

/-! ## Running times -/

section
variable {α : Type} [Coded α] (T : α → ℕ)

/-- The three algorithms of a scheme take time polynomial in `T`. -/
structure EncryptionRunsIn {p s c : α → ℕ} (E : ∀ a, Encryption (Str (p a)) (Str (s a)) F2 (Str (c a))) : Prop where
  gen : RandomizedIn T fun a (_ : Unit) => (E a).gen
  enc : RandomizedIn T fun a => Function.uncurry (E a).enc
  dec : EfficientIn T fun a => Function.uncurry (E a).dec

/-- An obfuscator with a common random string, for circuits with `l` inputs, `t` gates and `t` outputs. -/
structure SetupObfuscator (l t : ℕ) where
  (stringLength programLength : ℕ)
  given : Str stringLength → Obfuscator l t t (Str programLength)

/-- The obfuscator without a common random string that draws the string itself and makes it part of the program. -/
def SetupObfuscator.plain {l t : ℕ} (O : SetupObfuscator l t) : Obfuscator l t t (Str (O.stringLength + O.programLength)) where
  obf C := (unif _).bind fun w => ((O.given w).obf C).map (Fin.append w)
  eval p := (O.given fun i => p (i.castAdd _)).eval fun i => p (i.natAdd _)

/-- The string has length polynomial in `T`. Given the string, obfuscation and evaluation take time polynomial in `T`. -/
structure SetupRunsIn {l t : α → ℕ} (O : ∀ a, SetupObfuscator (l a) (t a)) : Prop where
  string : PolyTimeIn T fun a => (O a).stringLength
  given : ObfuscatorRunsIn (fun a : Σ a, Str (O a).stringLength => T a.1) fun a => (O a.1).given a.2

end

/-! ## Classical or quantum attackers -/

/-- Boolean circuits, or quantum circuits with a fixed set of gates and a fixed kind of advice. -/
inductive Attackers
  | classical
  | quantum (gates : Set QGate) (isGateSet : IsGateSet gates) (advice : Advice)

namespace Attackers

/-- No attacker of size `S` tells the two laws apart with advantage above `ε`. -/
def Indist {X : Type} [Bits X] : Attackers → (S : ℕ) → (ε : ℝ) → Law X → Law X → Prop
  | classical => Cryptography.Indist
  | quantum gates _ advice => QIndist gates advice

/-- Security against chosen ciphertexts. A quantum attacker keeps its state, and its queries are classical. -/
def CCA {p s c : ℕ} : Attackers → Encryption (Str p) (Str s) F2 (Str c) → (S : ℕ) → (ε : ℝ) → Prop
  | classical => fun E => E.CCA
  | quantum gates _ advice => PostQuantumCCA gates advice

variable (V : Attackers)

/-- LPN with a secret of `D` bits, `Q` samples and the noise rate `μ` is hard at level `L` (Definition 7.2). -/
def LpnHard (D Q : ℕ) (μ : ℝ) (L : ℕ) : Prop := V.Indist (2 ^ L) (1 / 2 ^ L) (lpn D Q μ).sample (unif _)

/-- The obfuscations of two circuits with the same function are indistinguishable. -/
def Hides {l t p : ℕ} (O : Obfuscator l t t (Str p)) (S : ℕ) (ε : ℝ) : Prop :=
  ∀ C C' : Gates (Fin l) (Fin t) t, C.run = C'.run → V.Indist S ε (O.obf C) (O.obf C')

/-- All strings but a fraction `ε` give an obfuscator that never errs and is secure. The circuits and the attacker may depend
on the string. -/
def GoodSetup {l t : ℕ} (O : SetupObfuscator l t) (S : ℕ) (ε : ℝ) : Prop :=
  ((unif _).pr fun w => ¬((O.given w).Correct 0 ∧ V.Hides (O.given w) S ε)) ≤ ε

/-! ## The conclusions (Definition 7.1)

The paper's conclusions (b) are error-free obfuscators that are computed by circuits. They arise by fixing a good string, and
we state only the form with the string. Circuits are lists of gates, and have at least one input. -/

/-- There is a polynomial-time scheme for one bit that is secure against chosen ciphertexts. -/
def Encryption (L : Level) : Prop :=
  ∃ (p s c : ℕ → ℕ) (E : ∀ n, Cryptography.Encryption (Str (p n)) (Str (s n)) F2 (Str (c n))),
    Cryptography.Encryption.IsEfficient E ∧ L fun n S ε => (E n).CorrectForMostKeys ε ∧ V.CCA (E n) S ε

structure PolynomialConclusions : Prop where
  encryption : V.Encryption Polynomially
  /-- One polynomial-time obfuscator is secure for circuits of size `n` with `k log n` inputs, whatever the constant `k`. -/
  shortInputs : ∃ O : ∀ a : ℕ × ℕ, SetupObfuscator a.1 a.2, SetupRunsIn (fun _ => 1) O ∧
    ∀ k > 0, Polynomially fun n => V.GoodSetup (O (k * n.log2, n))

/-- There are `2 ^ n`-secure obfuscators with and without a common random string, whose time is polynomial in `T n`. -/
structure Obfuscation (T : ℕ → ℕ) : Prop where
  withSetup : ∃ O : ∀ n, SetupObfuscator n n, SetupRunsIn T O ∧ AtSize (2 ^ ·) fun n => V.GoodSetup (O n)
  /-- The obfuscator draws a string among its coins. All strings but a fraction `2 ^ -n` make it correct on all circuits. -/
  withoutSetup : ∃ O : ∀ n, SetupObfuscator n n, SetupRunsIn T O ∧ ObfuscatorRunsIn T (fun n => (O n).plain) ∧
    AtSize (2 ^ ·) fun n S ε => ((unif _).pr fun w => ¬((O n).given w).Correct 0) ≤ ε ∧ V.Hides (O n).plain S ε

structure SubexponentialConclusions : Prop where
  encryption : V.Encryption (AtSize (2 ^ ·))
  obfuscation : V.Obfuscation fun _ => 1

end Attackers

/-! ## The results -/

/-- **Theorems 7.3 and 7.6.** LPN at the rate `D ^ (-1 / q)` or below. Every large `C` will do. So once a set of quantum gates is
fixed, one `C` serves for classical and quantum attackers. -/
def LowRate : Prop := ∀ V : Attackers, ∀ q ≥ 1, ∀ᶠ C in atTop, ∀ μ : ℕ → ℝ, (∀ ζ ≥ 2, 0 ≤ μ ζ ∧ μ ζ ≤ 1 / 2 ^ ζ) →
  let Hard ζ := V.LpnHard (2 ^ (q * ζ)) (2 ^ (C * ζ)) (μ ζ)
  ((∀ i, ∀ᶠ ζ in atTop, Hard ζ (i * ζ)) → V.PolynomialConclusions) ∧
  ∀ r ≥ 1, (∀ᶠ ζ in atTop, Hard ζ (2 ^ (ζ / r))) → V.SubexponentialConclusions

/-- What Theorem 7.4 assumes of the dimension `2 ^ x`, for security at the level `β`. -/
def AssumptionAt (A x β : ℕ) : Prop := β ≤ 2 ^ x ∧
  ∃ μ ≥ 0, (x : ℝ) ^ (-1 / 4 : ℝ) ≤ 1 - 2 * μ ∧ Attackers.classical.LpnHard (2 ^ x) (2 ^ x ^ A) μ (A * β + x ^ A)

/-- Theorem 7.4. Each large dimension `2 ^ x` has a scheme, and obfuscators for circuits of size up to `2 ^ x`. They are correct
without any assumption, and their security against classical attackers rests on LPN in that one dimension. -/
structure OneDimension (A : ℕ) : Prop where
  encryption : ∃ (p s c : ℕ → ℕ) (E : ∀ x, Encryption (Str (p x)) (Str (s x)) F2 (Str (c x))),
    EncryptionRunsIn (fun x => 2 ^ x ^ A) E ∧ ∀ᶠ x in atTop,
      (E x).CorrectForMostKeys (1 / 2 ^ 2 ^ x) ∧ ∀ β, AssumptionAt A x β → (E x).CCA (2 ^ β) (1 / 2 ^ β)
  obfuscation : ∃ O : ∀ a : ℕ × ℕ × ℕ, SetupObfuscator a.2.1 a.2.2,
    SetupRunsIn (fun a => 2 ^ a.1 ^ A) O ∧ ∀ᶠ x in atTop, ∀ l > 0, ∀ t, l ≤ 2 ^ x → t ≤ 2 ^ x →
      let Good w := ((O (x, l, t)).given w).Correct 0 ∧
        ∀ β, AssumptionAt A x β → ((O (x, l, t)).given w).Hides (2 ^ β) (2 ^ l / 2 ^ β)
      ((unif _).pr fun w => ¬Good w) ≤ 1 / 2 ^ 2 ^ x

/-- Corollary 7.5, at the constant rate `μ`. -/
structure AllDimensions (A : ℕ) (μ : ℝ) : Prop where
  /-- Quasi-polynomial hardness gives polynomial-time encryption with quasi-polynomial security. -/
  encryption (V : Attackers) (A' : ℕ) : A < A' → (∀ᶠ x in atTop, V.LpnHard (2 ^ x) (2 ^ x ^ A) μ (x ^ A')) →
    ∀ β < (A' / A : ℝ), V.Encryption (AtSize fun n => 2 ^ ⌊(n.log2 : ℝ) ^ β⌋₊)
  /-- Subexponential hardness gives the assumption of Theorem 7.4 at a subexponential level, -/
  level (r : ℕ) : 1 ≤ r → (∀ᶠ x in atTop, Attackers.classical.LpnHard (2 ^ x) (2 ^ x ^ A) μ (2 ^ (x / r))) →
    ∀ᶠ x in atTop, AssumptionAt A x (2 ^ (x / (2 * r)))
  /-- and it gives obfuscation in quasi-polynomial time. -/
  obfuscation (V : Attackers) (r : ℕ) : 1 ≤ r → (∀ᶠ x in atTop, V.LpnHard (2 ^ x) (2 ^ x ^ A) μ (2 ^ (x / r))) →
    V.Obfuscation (quasiPolynomial A)

/-- **Theorem 7.4, Corollary 7.5 and Theorem 7.6.** LPN at a constant rate. One constant `A` serves throughout. -/
def ConstantRate : Prop := ∃ A : ℕ, 0 < A ∧ OneDimension A ∧ ∀ μ : ℝ, 0 ≤ μ → μ < 1 / 2 → AllDimensions A μ

end LpnObfuscation
