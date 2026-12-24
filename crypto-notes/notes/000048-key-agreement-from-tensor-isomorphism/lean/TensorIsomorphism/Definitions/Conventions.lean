import Shared.Cryptography.Definitions.KeyAgreement
import Shared.Quantum.Definitions.Efficient

/-!
# Adversaries, key agreement and finite fields (Section 7.1)

These notions come from the shared library.

* A `Law` is a distribution with finite support. `unif X` is the uniform one, `law f` is that of `f g` for a uniform
  `g`, and `Close δ` means statistical distance at most `δ`.
* A circuit is given an element of a type `X` as the `len X` bits that `Bits X` specifies. `HasCirc f S` says that `S`
  gates with two inputs compute `f`.
* A Turing machine is given an element `x` as the string of `codeLength x` symbols that `Coded X` specifies. `PolyTime`,
  `Efficient` and `Samplable` are about polynomial time on such a machine.
* `Polynomially P` says that `P n S ε` holds for every polynomial size `S` and inverse polynomial `ε`, once `n` is
  large.
* In a `Protocol`, the party `A` speaks first, and `P.session` is the law of all the messages together with the key of
  `A`. In the paper that party is Bob.
-/

noncomputable section
namespace TensorIsomorphism
open Complexity Cryptography Shared.Quantum

/-! ## Adversaries -/

/-- The kinds of non-uniform adversary. Each theorem makes its assumption and draws its conclusion for the same kind. -/
inductive Adversaries
  /-- Boolean circuits. -/
  | classical
  /-- Quantum circuits, with classical or quantum advice. The gates may be the library's `standardGates`, or any others
  that include NOT, CNOT, Toffoli and Hadamard. -/
  | quantum (gates : Set QGate) (universal : toffoliHadamard ⊆ gates) (advice : Advice)

/-- No adversary of size `S` tells `μ` from `ν` with advantage above `ε`. -/
def Adversaries.CannotTell {X : Type} [Bits X] (𝒜 : Adversaries) (S : ℕ) (ε : ℝ) (μ ν : Law X) : Prop :=
  match 𝒜 with
  | .classical => Indist S ε μ ν
  | .quantum gates _ advice => QIndist gates advice S ε μ ν

@[inherit_doc] scoped notation:50 μ:51 " ≈[" 𝒜 ", " S ", " ε "] " ν:51 => Adversaries.CannotTell 𝒜 S ε μ ν

/-- A size that suffices for an adversary to run a Boolean circuit with the given numbers of gates and outputs. -/
def Adversaries.cost (𝒜 : Adversaries) (gates outputs : ℕ) : ℕ :=
  match 𝒜 with
  | .classical => gates
  | .quantum .. => 9 * gates + 4 * outputs

/-! ## Key agreement -/

/-- An eavesdropper of size `S`, who sees all the messages, cannot tell the key from a fresh bit with advantage above
`ε`. It follows that a slightly smaller one guesses the key with probability at most `1 / 2 + ε`. -/
def Secure {A B M : Type} [Bits M] (𝒜 : Adversaries) (P : Protocol A B M F2) (S : ℕ) (ε : ℝ) : Prop :=
  P.session ≈[𝒜, S, ε] (P.session.map Prod.fst).prod (unif F2)

/-- Two polynomial-time Turing machines with fair coins agree on a bit by exchanging at most `R n` bit strings. Their
error is negligible, and so is the advantage of every eavesdropper of polynomial size. For classical eavesdroppers this
is the library's `KeyAgreementIn R Polynomially`. -/
def KeyAgreement (𝒜 : Adversaries) (R : ℕ → ℕ) : Prop :=
  ∃ (a b m : ℕ → ℕ) (P : ∀ n, Protocol (Str (a n)) (Str (b n)) (Str (m n)) F2),
    Protocol.IsEfficient P ∧ (∀ n, (P n).messages ≤ R n) ∧
      Polynomially fun n S ε => (P n).error ≤ ε ∧ Secure 𝒜 (P n) S ε

/-! ## Polynomial time in several parameters

The protocols of Part II have several parameters `a`, in which numbers are written in unary. They treat draws from
finite sets as exact, since fair coins approximate these with exponentially small error. -/

section
variable {α : Type} [Coded α] {X A B M : α → Type}
  [∀ a, Coded (X a)] [∀ a, Coded (A a)] [∀ a, Coded (B a)] [∀ a, Coded (M a)]

/-- Given `a` and `k`, a machine with fair coins draws from `μ a` to within `2 ^ (-k)` in polynomial time. -/
def NearlySamplable (μ : ∀ a, Law (X a)) : Prop :=
  ∃ ν : ∀ p : α × ℕ, Law (X p.1), Samplable ν ∧ ∀ a k, Close (1 / 2 ^ k) (ν (a, k)) (μ a)

/-- The elements of `X a` have polynomial length. -/
def Short (X : α → Type) [∀ a, Coded (X a)] : Prop := ∃ c : ℕ, ∀ a (x : X a), codeLength x ≤ (codeLength a + 1) ^ c

/-- Both parties run in polynomial time, and they send polynomially many messages of polynomial length. -/
structure RunsInPolyTime (P : ∀ a, Protocol (A a) (B a) (M a) F2) : Prop where
  secretA : NearlySamplable fun a => (P a).secretA
  secretB : NearlySamplable fun a => (P a).secretB
  messages : PolyTime fun a => (P a).messages
  short : Short M
  sayA : Efficient fun a => Function.uncurry (P a).sayA
  sayB : Efficient fun a => Function.uncurry (P a).sayB
  keyA : Efficient fun a => Function.uncurry (P a).keyA
  keyB : Efficient fun a => Function.uncurry (P a).keyB

end

/-! ## Finite fields -/

/-- A finite field, given by its tables. Its elements are numbered from `0` to `q - 1` in any way. -/
structure GF where
  q : ℕ
  add : Fin q → Fin q → Fin q
  mul : Fin q → Fin q → Fin q
  isField : ∃ K : Field (Fin q), K.add = add ∧ K.mul = mul

/-- A machine is given the tables, so polynomial time includes a polynomial in `q`. -/
instance : Coded GF :=
  .comap (fun F => (⟨F.q, F.add, F.mul⟩ : Σ q, (Fin q → Fin q → Fin q) × (Fin q → Fin q → Fin q)))
    fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by cases h; rfl

/-- The elements of the field. Machines and circuits are given an element by its number. -/
def GF.Element (F : GF) : Type := Fin F.q

instance : CoeSort GF Type := ⟨GF.Element⟩

variable (F : GF)

instance : Field F := F.isField.choose
instance : Inhabited F := ⟨0⟩
instance : Fintype F := inferInstanceAs (Fintype (Fin F.q))
instance : DecidableEq F := inferInstanceAs (DecidableEq (Fin F.q))
instance : Coded F := inferInstanceAs (Coded (Fin F.q))
instance : Bits F := inferInstanceAs (Bits (Fin F.q))

end TensorIsomorphism
