import Mathlib
import Shared.Complexity.Bits.Basic
import Shared.Cryptography.Definitions.KeyAgreement
import Shared.Cryptography.ExtraGates.Definitions

/-!
# Error, advantage and size (Section 7.1)

From the shared library we use

* `Law X`, a probability distribution, with `unif X`, and `law f` for the distribution of `f` at a uniform point;
* `F2` for bits and `Str n` for strings of `n` bits;
* `Bits X`, a way to write the elements of `X` as strings of `len X` bits, and `Faithful X` if no two are written alike;
* `HasCirc f S`: a Boolean circuit with at most `S` gates computes `f`. Wires and constants are free;
* `μ ≈[S, ε] ν`: no circuit of size `S` tells `μ` from `ν` with advantage above `ε`;
* `HasCircWith O f S` and `μ ≈[O; S, ε] ν`: the same, with the extra gates `O`. Before Section 10, `O` is `noGates`;
* `Protocol`: two parties with independent secrets, who send messages in turn and then output a key each. `P.error` is
  the probability that the keys differ, and `P.Secure S ε` says that the key looks uniform given the messages;
* `Protocol.IsEfficient`: both parties of a family of protocols are polynomial-time Turing machines with fair coins;
* `Polynomially fun n S ε => ...`: the claim holds with `S = n^c` and `ε = n^(-c)`, for every `c` and all large `n`;
* `KeyAgreementIn R Polynomially`: an efficient protocol of `R n` messages is correct and secure in that sense.

The paper measures Eve by her chance of guessing the key. `error_execution` and `Secure.looks_uniform` lead from its
notions, which are defined here, to the library's.
-/

noncomputable section
namespace WalkingOut
open Complexity Cryptography
export Cryptography (GateSet)

/-- What Eve sees of a run or a session, and the bits with which Alice and Bob end it. -/
@[ext] structure Outcome (V : Type) where
  view : V
  alice : Bool
  bob : Bool

variable {V W A B M : Type}

/-- The probability that the two bits differ. -/
def error (P : Law (Outcome V)) : ℝ := P.pr fun o => o.alice ≠ o.bob

/-- No eavesdropper of size `S` guesses Bob's bit with probability above `1/2 + ε`. -/
def Secure [Bits V] (P : Law (Outcome V)) (S : ℕ) (ε : ℝ) : Prop :=
  Unpredictable (P.map fun o => (o.view, o.bob)) S (1 / 2 + ε)

/-- The number of bits in the transcript. -/
def bitsSent [Bits V] (_ : Law (Outcome V)) : ℕ := len V

/-- Up to statistical distance `δ`, the session `Q` is the session `P` with its transcript laid out differently. The
layout takes no gates, and every bit of the transcript has a place in it. This fixes the joint distribution of the
transcript and the keys, but not the order of sending. The error and Eve's advantage grow by at most `δ`
(`Implements.error_le` and `Implements.secure`, in `Runs/Implements`). -/
def Implements [Bits V] [Bits W] (Q : Law (Outcome W)) (P : Law (Outcome V)) (δ : ℝ) : Prop :=
  ∃ layout : V → W, HasCirc layout 0 ∧ (∀ i, ∃ j, ∀ v, bit j (layout v) = bit i v) ∧
    Close δ Q (P.map fun o => ⟨layout o.view, o.alice, o.bob⟩)

/-- All the messages of a protocol, and the two keys. The library calls the party who speaks first A. In this paper,
that party is Bob. -/
def execution (P : Protocol A B M F2) : Law (Outcome (Fin P.messages → M)) :=
  P.secretA.bind fun b => P.secretB.map fun a =>
    { view := P.view b a, bob := P.keyA b (P.transcript b a) = 1, alice := P.keyB a (P.transcript b a) = 1 }

/-- The protocol has size `T`. The secrets are uniform, there are between 1 and `T` messages, each secret and each
message has at most `T` bits, and each message and each key has a circuit of size `T`. -/
structure HasSize [Finite A] [Nonempty A] [Finite B] [Nonempty B] [Bits A] [Bits B] [Bits M] (O : GateSet)
    (P : Protocol A B M F2) (T : ℕ) : Prop where
  uniform : P.secretA = unif A ∧ P.secretB = unif B
  messages : 1 ≤ P.messages ∧ P.messages ≤ T
  short : len A ≤ T ∧ len B ≤ T ∧ len M ≤ T
  sayA : ∀ i < P.messages, Even i → HasCircWith O (fun x : A × (Fin i → M) => P.sayA x.1 (.ofFn x.2)) T
  sayB : ∀ i < P.messages, Odd i → HasCircWith O (fun x : B × (Fin i → M) => P.sayB x.1 (.ofFn x.2)) T
  keyA : HasCircWith O (fun x : A × (Fin P.messages → M) => P.keyA x.1 (.ofFn x.2)) T
  keyB : HasCircWith O (fun x : B × (Fin P.messages → M) => P.keyB x.1 (.ofFn x.2)) T

end WalkingOut
