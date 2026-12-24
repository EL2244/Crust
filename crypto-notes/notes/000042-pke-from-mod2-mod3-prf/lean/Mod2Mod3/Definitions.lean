import Mathlib
import BlockCiphers.Standard.Encryption
import BlockCiphers.Standard.Learning
import Shared.Cryptography.Definitions.Pseudorandomness
import Shared.Probability.Entropy.Definitions

/-! # Definitions

The mod-2/mod-3 function, and what it means for a function to be hard to predict.

The shared library supplies the following notions.
* `F2` is `ZMod 2`, and `Str n` is the type `Fin n → F2` of strings of n bits.
* `Law X` is a finite probability distribution on X, and `unif X` is the uniform one.
* `HasCirc f Z` says that a circuit with at most Z gates of fan-in two computes f. `Bits X` says how a circuit sees the
  elements of X: residues are written in binary, and pairs and tuples by concatenation.
* `WeakPRF F q Z ε` says that no circuit of size Z, given q uniform inputs with their values, distinguishes F with a uniform key
  from a uniformly random function with advantage above ε.

`BlockCiphers.Standard` has learning from examples, `CanLearn`, and the conclusion `PKE β`. This is Definition 1.1: some
polynomial-time public-key scheme resists adaptive chosen-ciphertext attacks by circuits of size 2^((log t)^β), where t is the
security parameter. -/

noncomputable section
namespace Mod2Mod3
open Complexity Cryptography BlockCiphers.Standard Filter
open scoped Matrix

/-! ## The function -/

abbrev F3 : Type := ZMod 3

/-- The mod-2/mod-3 function. The key k is a matrix of bits. The value at x is the number of ones in the product kx, modulo 3. -/
def darkMatter (m n : ℕ) (k : Matrix (Fin m) (Fin n) F2) (x : Str n) : F3 := hammingNorm (k *ᵥ x)

/-! ## Prediction -/

/-- The bound 2^(n^s) on the size of an attacker and on its number of examples, with the exponent rounded down. -/
def sizeBound (s : ℝ) (n : ℕ) : ℕ := 2 ^ ⌊(n : ℝ) ^ s⌋₊

/-- One probabilistic circuit of size Z, given Z examples and one more input, predicts the value of F there with error at most δ.
It does so for every key, and for every distribution of the inputs in the set 𝒟. -/
def Predictable {K X Y : Type} [Bits X] [Bits Y] (F : K → X → Y) (𝒟 : Set (Law X)) (Z : ℕ) (δ : ℝ) : Prop :=
  CanLearn (fun f D => f ∈ Set.range F ∧ D ∈ 𝒟) Z δ

/-- Definitions 7.1 and 12.1. The family F is hard to predict at the exponent s: for some q and all large n, each probabilistic
circuit of size 2^(n^s) has error above n^-q for some key and some distribution in `𝒟 n`. -/
def HardToPredict {K X : ℕ → Type} {Y : Type} [∀ n, Bits (X n)] [Bits Y] (F : ∀ n, K n → X n → Y)
    (𝒟 : ∀ n, Set (Law (X n))) (s : ℝ) : Prop :=
  ∃ q : ℕ, ∀ᶠ n : ℕ in atTop, ¬Predictable (F n) (𝒟 n) (sizeBound s n) (1 / n ^ q)

/-- A set of lengths meets the interval [y, 2y] for all large y, as the powers of two do. -/
def HasNoLongGaps (L : Set ℕ) : Prop := ∀ᶠ y : ℕ in atTop, ∃ l ∈ L, y ≤ l ∧ l ≤ 2 * y

/-! ## Low depth and secret-key encryption

The rest of this file is needed only for the theorems on short keys. -/

section
variable {α : Type} [Bits α]

/-- f is computed by a binary tree of gates of depth at most d, whose leaves are input bits or constants. -/
inductive HasDepth : (f : α → F2) → (d : ℕ) → Prop
  | input (i : Idx α) (d : ℕ) : HasDepth (bit i) d
  | const (c : F2) (d : ℕ) : HasDepth (fun _ => c) d
  | gate (op : F2 → F2 → F2) {f g : α → F2} {d : ℕ} :
      HasDepth f d → HasDepth g d → HasDepth (fun x => op (f x) (g x)) (d + 1)

/-- W consists of the input bits, the constants, and the gates in r layers of B gates each. A gate is an arbitrary function of K
arguments, and an argument is any XOR of wires from below its layer. -/
inductive LayeredWires (B K : ℕ) : (r : ℕ) → (W : Set (α → F2)) → Prop
  | start : LayeredWires B K 0 (inputs α)
  | layer {r : ℕ} {W : Set (α → F2)} (gate : Fin B → Str K → F2) (arg : Fin B → Fin K → α → F2) :
      LayeredWires B K r W → (∀ i j, arg i j ∈ Submodule.span F2 W) →
      LayeredWires B K (r + 1) (W ∪ Set.range fun i x => gate i fun j => arg i j x)

/-- Definition 11.8. The function f is (r, B, K)-layered if it is an XOR of such wires. -/
def Layered (f : α → F2) (r B K : ℕ) : Prop := ∃ W, LayeredWires B K r W ∧ f ∈ Submodule.span F2 W

end

/-- A perfectly correct secret-key encryption scheme for one-bit messages, with keys of n bits and ciphertexts of c bits. Nothing
is assumed about the cost of drawing a key or of encrypting. -/
structure SecretKeyScheme (n c : ℕ) where
  key : Law (Str n)
  enc : Str n → F2 → Law (Str c)
  dec : Str n → Str c → F2
  correct : ∀ k ∈ key.support, ∀ μ, ∀ y ∈ (enc k μ).support, dec k y = μ

/-- An encryption of a uniform bit under the key k, together with that bit. -/
def SecretKeyScheme.sample {n c : ℕ} (S : SecretKeyScheme n c) (k : Str n) : Law (Str c × F2) :=
  (unif F2).bind fun μ => (S.enc k μ).map fun y => (y, μ)

/-- No circuit of size Z, given Z such samples, decrypts the ciphertext of one more with probability 3/4. -/
def SecretKeyScheme.Secure {n c : ℕ} (S : SecretKeyScheme n c) (Z : ℕ) : Prop :=
  ∀ A : (Fin Z → Str c × F2) × Str c → F2, HasCirc A Z →
    (S.key.ex fun k => (((S.sample k).iid (Fin Z)).prod (S.sample k)).pr fun (known, y, μ) => A (known, y) = μ) < 3 / 4

end Mod2Mod3
