import ShallowCiphers.Definitions
import Shared.Complexity.Definitions.Oracle
import Shared.Cryptography.Definitions.Protocols
import Shared.Cryptography.ExtraGates.Definitions

/-! # Computation relative to an oracle

The notions of Section 12. Size, depth, shallow ciphers and hardness of prediction are defined as before, with one more
kind of gate. Circuits with extra gates, machines with an oracle and protocols are those of `Shared`. For a protocol P,
`P.error` is the probability that Alice and Bob output different bits, and `P.session` is the distribution of the messages
together with Alice's bit. -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography Filter

/-- An oracle gives one bit for each string of each length. -/
structure Oracle where
  ask : (l : ℕ) → Str l → F2

namespace Oracle
variable (O : Oracle)

/-- The gates that query O. One with l inputs costs l + 1, and an ordinary gate costs 1. -/
def gates : Cryptography.GateSet := fun surcharge l g => surcharge = 1 ∧ g = O.ask l

/-- A circuit of size Z with oracle gates computes f. As at an ordinary gate, their inputs can be negated at no cost. -/
protected abbrev HasCirc {α β : Type} [Bits α] [Bits β] (f : α → β) (Z : ℕ) : Prop := HasCircWith O.gates f Z

/-- A formula of depth at most d with oracle gates computes f. A query of l bits has depth log l + 1. -/
inductive HasDepth {α : Type} [Bits α] : (α → F2) → ℕ → Prop
  | leaf {f : α → F2} {d : ℕ} : f ∈ inputs α → HasDepth f d
  | gate (op : F2 → F2 → F2) {f g : α → F2} {d : ℕ} :
      HasDepth f d → HasDepth g d → HasDepth (fun x => op (f x) (g x)) (d + 1)
  | query {l d : ℕ} {q : Fin l → α → F2} :
      (∀ i, HasDepth (q i) d) → HasDepth (fun x => O.ask l (q · x)) (d + (l.log2 + 1))

/-- `CipherFamily.Shallow`, relative to O. -/
def Shallow (E : CipherFamily) : Prop := ∃ c, ∀ᶠ n in atTop, n ∈ E.lengths →
  ∀ j, O.HasDepth (fun p : Str (E.keyLength n) × Str n => E.encrypt n p.1 p.2 j) (c * n.log2)

/-- `CipherFamily.HardToPredict`, relative to O. The circuit may depend on the oracle. -/
def HardToPredict (E : CipherFamily) (s : ℝ) : Prop := ∀ᶠ n in atTop, n ∈ E.lengths →
  ¬∃ A : (Str n → Str n) × Str n → Str n, O.HasCirc A (expSize s n) ∧
    ∀ k, 99 / 100 ≤ (unif (Str n)).pr fun x => A (E.encrypt n k, x) = E.encrypt n k x

/-- A machine writes its question as a list of bits. -/
def answer (q : List F2) : F2 := O.ask q.length q.get

section
variable {α : Type} [Coded α] {X Y : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)]

/-- The library's `Efficient`, for a machine that may query O. -/
protected def Efficient (f : ∀ a, X a → Y a) : Prop := PolyTimeWith O.answer fun p : Σ a, X a => enc (f p.1 p.2)

/-- The library's `Samplable`, for a machine that may query O. -/
protected def Samplable (μ : ∀ a, Law (Y a)) : Prop :=
  ∃ (coins : α → ℕ) (g : ∀ a, Str (coins a) → Y a), PolyTime coins ∧ O.Efficient g ∧ ∀ a, μ a = law (g a)

/-- The library's `PPT`, for a machine that may query O. -/
protected def PPT (f : ∀ a, X a → Law (Y a)) : Prop := O.Samplable fun p : Σ a, X a => f p.1 p.2

end

/-- The library's `EncryptionExists`, relative to O. The three algorithms are machines and the eavesdroppers are circuits,
and all of them may query O. -/
def SchemeExists (L : Level) : Prop :=
  ∃ (p s c : ℕ → ℕ) (E : ∀ t, Encryption (Str (p t)) (Str (s t)) F2 (Str (c t))),
    O.Samplable (fun t => (E t).gen) ∧ O.PPT (fun t => Function.uncurry (E t).enc) ∧
    O.Efficient (fun t => Function.uncurry (E t).dec) ∧
    L fun t S ε => (E t).Correct ε ∧ ∀ b b', ((E t).view fun _ => b) ≈[O.gates; S, ε] (E t).view fun _ => b'

/-- PKE(β) relative to O, without the decryption oracle and with the error averaged over the keys. Both changes make it
easier to meet. -/
protected def PKE (β : ℝ) : Prop := O.SchemeExists (AtSize fun t => ⌈(2 : ℝ) ^ Real.logb 2 t ^ β⌉₊)

/-- Public-key encryption exists relative to O, in a form that is much weaker than PKE(β) for β > 1. For every j there
are arbitrarily large m and circuits of size m that send a random bit with error at most 1/10, while circuits of size m^j
guess it with probability at most 4/5. The scheme need not be uniform and may depend on j. All strings are padded to
m bits. -/
def EncryptionExists : Prop := ∀ j, ∃ᶠ m in atTop,
  ∃ (publicKey : Str m → Str m) (enc : Str m × F2 × Str m → Str m) (dec : Str m × Str m → F2),
    O.HasCirc publicKey m ∧ O.HasCirc enc m ∧ O.HasCirc dec m ∧
    (9 / 10 : ℝ) ≤ (unif (Str m × F2 × Str m)).pr (fun (k, b, r) => dec (k, enc (publicKey k, b, r)) = b) ∧
    ∀ A : Str m × Str m → F2, O.HasCirc A (m ^ j) →
      (unif (Str m × F2 × Str m)).pr (fun (k, b, r) => A (publicKey k, enc (publicKey k, b, r)) = b) ≤ 4 / 5

/-- A party's step has size m, as a function of its coins and of the first i messages, for each i ≤ m. -/
def ComputesStep {m : ℕ} {β : Type} [Bits β] (step : Str m → List (Str m) → β) : Prop :=
  ∀ i ≤ m, O.HasCirc (fun view : Str m × (Fin i → Str m) => step view.1 (List.ofFn view.2)) m

/-- P is a protocol of size m for agreeing on a bit (Definition 12.2). Coins and messages are padded to m bits. -/
structure Runs {m : ℕ} (P : Protocol (Str m) (Str m) (Str m) F2) : Prop where
  coins : P.secretA = unif _ ∧ P.secretB = unif _
  short : P.messages ≤ m
  say : O.ComputesStep P.sayA ∧ O.ComputesStep P.sayB
  key : O.ComputesStep P.keyA ∧ O.ComputesStep P.keyB

/-- For large m, every protocol of size m has an eavesdropper of polynomial size who finds Alice's bit from the messages
almost as often as Bob does. -/
def BreaksAllProtocols : Prop := ∃ c, ∀ᶠ m : ℕ in atTop, ∀ P : Protocol (Str m) (Str m) (Str m) F2, O.Runs P →
  ∃ eve, O.HasCirc eve (m ^ c) ∧ P.session.pr (fun (messages, key) => eve messages ≠ key) < P.error + 1 / m

end Oracle
end ShallowCiphers
