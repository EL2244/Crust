import Mathlib
import Shared.Complexity.Definitions.Netlist
import Shared.Cryptography.Definitions.Encryption
import Shared.Cryptography.Definitions.NoisyEquations

/-!
# Sparse LPN and leveled fully homomorphic encryption (Section 5)

`Str n` is the space of strings of `n` bits, and `hammingNorm` is the weight. An attacker is a Boolean circuit: `HasCirc A S`
says that `S` gates compute `A`. The algorithms of a scheme are Turing machines with fair coins, and they receive numbers in unary.
-/

noncomputable section
namespace Homomorphic
open Complexity Cryptography Filter

/-! ## Sparse LPN (Definition 5.1) -/

/-- A sample with the secret `s`: a uniform row `a` of weight `k`, and the label `⟨a, s⟩`, flipped with probability `η`. -/
def sample {n : ℕ} (k : ℕ) (η : ℝ) (s : Str n) : Law (Str n × F2) :=
  (fixedWeight n k).bind fun a => (bernoulliBit η).map fun e => (a, a ⬝ᵥ s + e)

/-- The guess is the secret or, if `k` is even, its complement, which has the same samples. -/
def Recovers {n : ℕ} (k : ℕ) (guess s : Str n) : Prop := guess = s ∨ Even k ∧ guess = s + 1

/-- No circuit of size `S` recovers a uniform secret of `n` bits from `q` samples with probability above `σ`. -/
def HardToRecover (k n q : ℕ) (η : ℝ) (S : ℕ) (σ : ℝ) : Prop :=
  ∀ A : (Fin q → Str n × F2) → Str n, HasCirc A S →
    ((unif (Str n)).ex fun s => ((sample k η s).iid (Fin q)).pr fun samples => Recovers k (A samples) s) ≤ σ

/-- `∀ᶠ n in powersOfTwo` means "for all large powers of two `n`". -/
def powersOfTwo : Filter ℕ := atTop.map (2 ^ ·)

/-- **`k`-sparse LPN with `q n` samples and the noise rate `η n` is hard:** the success probability of circuits of polynomial size
stays below a constant that is less than 1. -/
def SparseLPN (k : ℕ) (q : ℕ → ℕ) (η : ℕ → ℝ) : Prop :=
  ∃ σ < 1, ∀ c : ℕ, ∀ᶠ n in powersOfTwo, HardToRecover k n (q n) (η n) (n ^ c) σ

/-- The same against circuits of size `2 ^ n ^ ζ`, for some `ζ > 0`. -/
def SubexponentialSparseLPN (k : ℕ) (q : ℕ → ℕ) (η : ℕ → ℝ) : Prop :=
  ∃ σ < 1, ∃ ζ > (0 : ℝ), ∀ᶠ n in powersOfTwo, HardToRecover k n (q n) (η n) (2 ^ ⌊(n : ℝ) ^ ζ⌋₊) σ

/-- The decision problem is hard: circuits of polynomial size tell the samples from rows with uniform labels with at most a
constant advantage that is less than 1. -/
def DecisionSparseLPN (k : ℕ) (q : ℕ → ℕ) (η : ℕ → ℝ) : Prop :=
  ∃ ε < 1, ∀ c : ℕ, ∀ᶠ n in powersOfTwo,
    ((unif (Str n)).bind fun s => (sample k (η n) s).iid (Fin (q n))) ≈[n ^ c, ε]
      ((fixedWeight n k).prod (unif F2)).iid (Fin (q n))

/-! ## Leveled fully homomorphic encryption (Definition 5.3) -/

/-- The description of a circuit with `m` inputs and one output. A gate is any function of two bits, and it reads inputs,
constants or earlier gates. -/
abbrev Program (m : ℕ) : Type := Netlist (Fin m) Unit

/-- The number of inputs and gates. -/
def Program.size {m : ℕ} (C : Program m) : ℕ := m + C.1

/-- The gates can be put on `d` levels, each higher than the gates that it reads. -/
def Program.DepthAtMost {m : ℕ} (C : Program m) (d : ℕ) : Prop :=
  ∃ level : Fin C.1 → Fin d,
    ∀ g, ∀ g' < g, C.2.left g = .inr (.inr g') ∨ C.2.right g = .inr (.inr g') → level g' < level g

/-- Public-key encryption of a bit (`gen`, `enc` and `dec`), with a fourth algorithm that applies a circuit to ciphertexts. -/
structure Scheme (PK SK Ct : Type) extends Encryption PK SK F2 Ct where
  eval : PK → ∀ m, Program m → (Fin m → Ct) → Ct

/-- For every circuit `C` of depth at most `d` and size at most `S` and every input `x`, encrypting the bits of `x`, evaluating `C`
and decrypting gives `C(x)`, except with probability `ε` over the keys and the encryptions. -/
def Scheme.Evaluates {PK SK Ct : Type} (E : Scheme PK SK Ct) (d S : ℕ) (ε : ℝ) : Prop :=
  ∀ m (C : Program m), C.DepthAtMost d → C.size ≤ S → ∀ x : Str m,
    (E.gen.ex fun (pk, sk) => (Law.pi fun i => E.enc pk (x i)).pr fun c =>
      E.dec sk (E.eval pk m C c) ≠ some (C.run x ())) ≤ ε

/-- Four polynomial-time algorithms on bit strings, for every security parameter `n` and depth `d`. The scheme is compact: the
lengths of the secret key and of all ciphertexts, and the decryption algorithm, do not depend on the depth or on the circuit. -/
structure LeveledScheme where
  publicLength : (n d : ℕ) → ℕ
  secretLength : (n : ℕ) → ℕ
  cipherLength : (n : ℕ) → ℕ
  scheme : ∀ n d, Scheme (Str (publicLength n d)) (Str (secretLength n)) (Str (cipherLength n))
  gen_efficient : Samplable fun p : ℕ × ℕ => (scheme p.1 p.2).gen
  enc_efficient : PPT fun p : ℕ × ℕ => Function.uncurry (scheme p.1 p.2).enc
  eval_efficient : Efficient fun (p : ℕ × ℕ)
    (x : Str (publicLength p.1 p.2) × Σ m, Program m × (Fin m → Str (cipherLength p.1))) =>
      (scheme p.1 p.2).eval x.1 x.2.1 x.2.2.1 x.2.2.2
  dec_efficient : Efficient fun n => Function.uncurry (scheme n 0).dec
  dec_same : ∀ n d, (scheme n d).dec = (scheme n 0).dec

/-- For all depths and circuits up to the size `S`, fresh and evaluated ciphertexts decrypt correctly except with probability `ε`. -/
def LeveledScheme.Correct (E : LeveledScheme) (n S : ℕ) (ε : ℝ) : Prop :=
  ∀ d ≤ S, (E.scheme n d).Correct ε ∧ (E.scheme n d).Evaluates d S ε

/-- For all depths and attackers up to the size `S`, the advantage in telling `(pk, Enc(pk, 0))` from `(pk, Enc(pk, 1))` is at
most `ε`. -/
def LeveledScheme.Secure (E : LeveledScheme) (n S : ℕ) (ε : ℝ) : Prop := ∀ d ≤ S, (E.scheme n d).Hides S ε

/-- `Polynomially E.CorrectAndSecure` asks for both with `S = n ^ c` and `ε = 1 / n ^ c`, for every `c` and all large `n`. It says
that **`E` is a leveled fully homomorphic public-key encryption scheme.** -/
def LeveledScheme.CorrectAndSecure (E : LeveledScheme) (n S : ℕ) (ε : ℝ) : Prop := E.Correct n S ε ∧ E.Secure n S ε

end Homomorphic
