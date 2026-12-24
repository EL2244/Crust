import Mathlib
import Shared.Complexity.Definitions.Circuit
import Shared.Probability.Definitions
import Shared.Algebra.MvPolynomial.Defs

/-!
# Randomized encodings and secure protocols

Circuits are those of the shared library, over all gates with at most two arguments. `law X` is the distribution of
`X r` for uniform `r`.
-/

noncomputable section

namespace RandomizedEncodings

open Complexity

/-- The strings of `n` bits. -/
abbrev Str (n : ℕ) : Type := Fin n → Bool

section Circuits
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- `F` has a circuit with at most `size` inputs, at most `size` outputs and at most `size` gates. -/
def HasSize (F : (ι → Bool) → κ → Bool) (size : ℕ) : Prop :=
  Fintype.card ι ≤ size ∧ Fintype.card κ ≤ size ∧ MapInSize .binary F size

/-- `F` has such a circuit of depth at most `depth`. -/
def HasSizeDepth (F : (ι → Bool) → κ → Bool) (size : ℕ) (depth : ℝ) : Prop :=
  Fintype.card ι ≤ size ∧ Fintype.card κ ≤ size ∧ MapInSizeDepth .binary F size ⌊depth⌋₊

end Circuits

/-- The value of `g` depends on at most `t` of its input bits. -/
def DependsOnAtMost {ι α : Type} (t : ℕ) (g : (ι → Bool) → α) : Prop := ∃ S : Finset ι, S.card ≤ t ∧ DependsOn g S

variable {ℓ k : ℕ}

/-! ## Randomized encodings -/

/-- An encoder, a decoder and a simulator, for a function with `ℓ` inputs and `k` outputs. The encoder reads the input
and some random bits, its coins. The simulator reads the output and coins. -/
structure RandomizedEncoding (ℓ k : ℕ) where
  coins : ℕ
  length : ℕ
  encoder : (Fin ℓ ⊕ Fin coins → Bool) → Str length
  decoder : Str length → Str k
  simulator : (Fin k ⊕ Fin coins → Bool) → Str length

namespace RandomizedEncoding

/-- The encoding of the input `z` with the coins `r`. -/
def encode (E : RandomizedEncoding ℓ k) (z : Str ℓ) (r : Str E.coins) : Str E.length := E.encoder (Sum.elim z r)

/-- `E` is a perfect encoding of `f`: the decoder always recovers `f z`, and from `f z` alone the simulator samples
exactly the distribution of the encoding. As in the paper, "perfect" means just these two properties. -/
structure IsPerfect (E : RandomizedEncoding ℓ k) (f : Str ℓ → Str k) : Prop where
  correct : ∀ z r, E.decoder (E.encode z r) = f z
  hides : ∀ z, law (E.encode z) = law fun r : Str E.coins => E.simulator (Sum.elim (f z) r)

/-- Each bit of the encoding depends on the coins and on at most one bit of the input. Which bit that is does not
depend on the coins. -/
def IsDecomposable (E : RandomizedEncoding ℓ k) : Prop := ∀ j, DependsOnAtMost 1 fun z r => E.encode z r j

/-- Each bit of the encoding depends on at most `t` bits of the input and the coins together. -/
def HasLocality (E : RandomizedEncoding ℓ k) (t : ℕ) : Prop := ∀ j, DependsOnAtMost t fun x => E.encoder x j

/-- Each bit of the encoding is a polynomial over `F₂` of degree at most `d` in the input and the coins. -/
def HasDegree (E : RandomizedEncoding ℓ k) (d : ℕ) : Prop :=
  ∀ j, HasCubeDegreeLE (fun x => if E.encoder x j then (1 : ZMod 2) else 0) d

end RandomizedEncoding

/-! ## Secure protocols, for parties who follow the protocol -/

/-- What the parties in `T` know of the input `z`, if bit `i` belongs to `owner i`: the other bits are blanked out. -/
def inputsOf {Party : Type} [DecidableEq Party] (owner : Fin ℓ → Party) (T : Finset Party) (z : Str ℓ) : Str ℓ :=
  fun i => if owner i ∈ T then z i else false

/-- The two parties to an oblivious transfer. -/
inductive Role
  | sender
  | receiver
  deriving DecidableEq

/-- A protocol that consists of one round of ideal oblivious transfers of bits. In each transfer the sender offers two
bits and learns nothing, and the receiver learns the bit that it chooses. -/
structure TransferProtocol (ℓ k : ℕ) where
  coins : ℕ
  transfers : ℕ
  offer : (Fin ℓ ⊕ Fin coins → Bool) → Fin transfers × Bool → Bool
  choose : Str ℓ → Str transfers
  output : Str transfers → Str k

namespace TransferProtocol

/-- The bits that the receiver learns, when the joint input is `z` and the sender's coins are `r`. -/
def received (P : TransferProtocol ℓ k) (owner : Fin ℓ → Role) (z : Str ℓ) (r : Str P.coins) : Str P.transfers :=
  fun j => P.offer (Sum.elim (inputsOf owner {.sender} z) r) (j, P.choose (inputsOf owner {.receiver} z) j)

/-- The receiver always outputs `f z`, and from `f z` alone a simulator samples exactly what the receiver learns. The
parties and the simulator have circuits of the given size. -/
structure SecurelyComputes (P : TransferProtocol ℓ k) (owner : Fin ℓ → Role) (f : Str ℓ → Str k) (size : ℕ) :
    Prop where
  efficient : HasSize P.offer size ∧ HasSize P.choose size ∧ HasSize P.output size
  correct : ∀ z r, P.output (P.received owner z r) = f z
  hides : ∃ simulator : (Fin k ⊕ Fin P.coins → Bool) → Str P.transfers, HasSize simulator size ∧
    ∀ z, law (P.received owner z) = law fun r : Str P.coins => simulator (Sum.elim (f z) r)

end TransferProtocol

/-- The bits that a party sees: its input, its coins, and the message that it gets in each round from each party. -/
abbrev ViewBit (ℓ coins rounds parties length : ℕ) : Type := Fin ℓ ⊕ Fin coins ⊕ Fin rounds × Fin parties × Fin length

/-- A protocol over private channels. In each round, each party computes from its view a message of `length` bits for
each party. After the last round it computes its output from its view. -/
structure Protocol (ℓ k parties rounds : ℕ) where
  coins : ℕ
  length : ℕ
  send : Fin rounds → Fin parties → (ViewBit ℓ coins rounds parties length → Bool) → Fin parties × Fin length → Bool
  output : Fin parties → (ViewBit ℓ coins rounds parties length → Bool) → Str k

namespace Protocol

variable {parties rounds : ℕ}

/-- The view of the party `p` after `t` rounds, when the joint input is `z` and the parties' coins are `r`. The
messages of later rounds are blanked out. -/
def view (P : Protocol ℓ k parties rounds) (owner : Fin ℓ → Fin parties) (z : Str ℓ)
    (r : Fin parties × Fin P.coins → Bool) (t : ℕ) (p : Fin parties) : ViewBit ℓ P.coins rounds parties P.length → Bool
  | .inl i => inputsOf owner {p} z i
  | .inr (.inl i) => r (p, i)
  | .inr (.inr (round, sender, i)) =>
    if round < t then P.send round sender (P.view owner z r round sender) (p, i) else false
termination_by t

/-- Every party always outputs `f z`. Every minority `T`, chosen in advance, has a simulator that samples exactly the
joint view of its members, given only their inputs and `f z`. The parties and the simulators have circuits of the given
size. -/
structure SecurelyComputes (P : Protocol ℓ k parties rounds) (owner : Fin ℓ → Fin parties) (f : Str ℓ → Str k)
    (size : ℕ) : Prop where
  efficient : ∀ p, (∀ round, HasSize (P.send round p) size) ∧ HasSize (P.output p) size
  correct : ∀ z r p, P.output p (P.view owner z r rounds p) = f z
  hides : ∀ T : Finset (Fin parties), 2 * T.card < parties →
    ∃ simulator : (Fin ℓ ⊕ Fin k ⊕ Fin parties × Fin P.coins → Bool) →
        T × ViewBit ℓ P.coins rounds parties P.length → Bool,
      HasSize simulator size ∧ ∀ z, (law fun r (b : T × _) => P.view owner z r rounds b.1 b.2) =
        law fun r => simulator (Sum.elim (inputsOf owner T z) (Sum.elim (f z) r))

end Protocol

end RandomizedEncodings
