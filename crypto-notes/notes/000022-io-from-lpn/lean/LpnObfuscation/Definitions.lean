import Shared.Cryptography.Definitions.NoisyEquations
import Shared.Quantum.Definitions.PublicKey

/-! # Definitions

LPN, obfuscation, encryption, and classical and quantum attackers are those of the shared library. This file adds the
quantum form of the LPN assumption, and obfuscators that may take more than polynomial time. -/

noncomputable section
namespace LpnObfuscation
open Complexity Cryptography Shared.Quantum

/-- No quantum circuit of size `S` tells the samples of `P` from a uniform string with advantage above `ε`. -/
def QuantumHard (gates : Set QGate) (advice : Advice) {D Q : ℕ} (P : NoisyEquations F2 (Fin Q) (Fin D)) (S : ℕ) (ε : ℝ) :
    Prop :=
  QIndist gates advice S ε P.sample (unif _)

/-! ## More than polynomial time -/

/-- `2 ^ (log n) ^ A`. The logarithm has base 2 and is rounded down. -/
def quasiPolynomial (A n : ℕ) : ℕ := 2 ^ n.log2 ^ A

variable {α : Type} [Coded α] {X Y : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)]

/-- One machine computes `f a x` in time polynomial in `T a` and in the lengths of `a` and `x`. -/
def EfficientIn (T : α → ℕ) (f : ∀ a, X a → Y a) : Prop := PolyTimeIn (fun p : Σ a, X a => T p.1) fun p => f p.1 p.2

/-- `f a x` is the distribution of the output of such a machine, which also reads fair coins. Their number, in unary, is
computed within the same time. -/
def RandomizedIn (T : α → ℕ) (f : ∀ a, X a → Law (Y a)) : Prop :=
  ∃ (coins : α → ℕ) (g : ∀ a, X a × Str (coins a) → Y a),
    PolyTimeIn T coins ∧ EfficientIn T g ∧ ∀ a x, f a x = law fun ρ => g a (x, ρ)

/-- Obfuscation and evaluation take time polynomial in `T`. -/
structure ObfuscatorRunsIn (T : α → ℕ) {l s m p : α → ℕ} (O : ∀ a, Obfuscator (l a) (s a) (m a) (Str (p a))) : Prop where
  obf : RandomizedIn T fun a => (O a).obf
  eval : EfficientIn T fun a => Function.uncurry (O a).eval

/-- `ObfuscationExists`, with time polynomial in `T n` in place of polynomial time. -/
def ObfuscationExistsIn (T : ℕ → ℕ) (L : Level) : Prop :=
  ∃ (p : ℕ → ℕ) (O : ∀ n, Obfuscator n n n (Str (p n))),
    ObfuscatorRunsIn T O ∧ L fun n S ε => (O n).Correct ε ∧ (O n).Hides S ε

/-- The same against quantum attackers. -/
def QObfuscationExistsIn (gates : Set QGate) (advice : Advice) (T : ℕ → ℕ) (L : Level) : Prop :=
  ∃ (p : ℕ → ℕ) (O : ∀ n, Obfuscator n n n (Str (p n))),
    ObfuscatorRunsIn T O ∧ L fun n S ε => (O n).Correct ε ∧ QHides gates advice (O n) S ε

end LpnObfuscation
