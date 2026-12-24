import Shared.Complexity.Definitions.Circuit
import Shared.Cryptography.Definitions.Encryption

/-!
# Encryption by circuits of constant depth

These are the conventions of Section 5. They rest on four notions of the shared library.

* A `Law` is a probability distribution, and `law g` is the distribution of `g` on a uniform argument.
* A type with `Bits` consists of bit strings. `Str n` is the type of all strings of `n` bits.
* An `Encryption` scheme is given by the laws of its keys and ciphertexts, and by its decryption function. Its `view` is the law
  of a public key together with a ciphertext.
* A `Circuit` has gates of a given kind. The kind `.andOr` is that of AC⁰: AND and OR of any number of inputs. The kind
  `.andOrMod p` is that of AC⁰[p], which can also count modulo `p`. In both, negations and constants are free.
-/

noncomputable section

namespace ConstantDepthEncryption

open Complexity Cryptography

variable {X Y PK SK CT : Type} [Bits X] [Bits Y] [Bits PK] [Bits SK] [Bits CT]

/-- The bits of a value, as a circuit reads or writes them. -/
def toBits (x : X) : Idx X → Bool := fun i => bit i x = 1

/-- The circuit `C` computes the function `f`. -/
def Computes (C : Circuit (Idx X) (Idx Y)) (f : X → Y) : Prop := ∀ x, C.eval (toBits x) = toBits (f x)

/-! ## Alice and Bob, who pay for gates and wires -/

/-- An AC⁰ circuit of depth at most `d`, with at most `s` gates and wires, computes `f`. -/
def InAC0 (f : X → Y) (s d : ℕ) : Prop :=
  ∃ C : Circuit (Idx X) (Idx Y), C.Over .andOr ∧ C.size + C.wires ≤ s ∧ C.DepthAtMost d ∧ Computes C f

/-- Given `x` and at most `s` unbiased coins, such a circuit draws exactly from the law `f x`. -/
def RandomInAC0 (f : X → Law Y) (s d : ℕ) : Prop :=
  ∃ r ≤ s, ∃ g : X × Str r → Y, InAC0 g s d ∧ ∀ x, f x = law fun coins => g (x, coins)

/-- The scheme `E`, which encrypts one bit, has size `s` and depth `d`. -/
structure SchemeInAC0 (E : Encryption PK SK Bool CT) (s d : ℕ) : Prop where
  gen : RandomInAC0 (fun _ : Unit => E.gen) s d
  enc : RandomInAC0 (Function.uncurry E.enc) s d
  dec : InAC0 (Function.uncurry E.dec) s d
  short : len PK ≤ s ∧ len SK ≤ s ∧ len CT ≤ s

/-! ## Eve, who pays only for gates

Coins would not help her, since the best coins can be wired in. -/

/-- A circuit of depth at most `d`, with at most `s` gates of the kind `B`, computes `f`. -/
def HasCircuit (B : GateSet) (f : X → Y) (s d : ℕ) : Prop :=
  ∃ C : Circuit (Idx X) (Idx Y), C.Over B ∧ C.size ≤ s ∧ C.DepthAtMost d ∧ Computes C f

/-- No such circuit has a distinguishing advantage above `ε` on the laws `μ` and `ν`. -/
def LookAlike (B : GateSet) (s d : ℕ) (ε : ℝ) (μ ν : Law X) : Prop :=
  ∀ eve : X → Bool, HasCircuit B eve s d → |μ.pr (eve · = true) - ν.pr (eve · = true)| ≤ ε

/-- Given the public key, no such circuit tells an encryption of 1 from an encryption of 0 with an advantage above `ε`. -/
def Secure (E : Encryption PK SK Bool CT) (B : GateSet) (s d : ℕ) (ε : ℝ) : Prop :=
  LookAlike B s d ε (E.view fun _ => true) (E.view fun _ => false)

/-- What Eve sees when the bits of the string `m` are encrypted one by one, all under the same key. -/
def viewOfString (E : Encryption PK SK Bool CT) {k : ℕ} (m : Fin k → Bool) : Law (PK × (Fin k → CT)) :=
  E.gen.bind fun keys => (Law.pi fun i => E.enc keys.1 (m i)).map fun c => (keys.1, c)

/-- A circuit of depth at most `d`, with at most `s` AND and OR gates, always computes the secret key from the public key. (It
cannot hide work in its wires, since an AND or an OR gains nothing by reading a literal twice.) -/
def KeyRecovered (E : Encryption PK SK Bool CT) (s d : ℕ) : Prop :=
  ∃ C : Circuit (Idx PK) (Idx SK), C.Over .andOr ∧ C.size ≤ s ∧ C.DepthAtMost d ∧
    ∀ keys ∈ E.gen.support, C.eval (toBits keys.1) = toBits keys.2

end ConstantDepthEncryption
