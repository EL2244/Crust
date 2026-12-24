import CircuitMinimization.Sums.Cipher
import Foundations.Prob.Plant

/-! # The objects of the reduction from sums to the hint problem

A solver for the hint problem finds a hidden string x, provided that a small circuit, the decoder, can compute from x the labels that
x selects, while the other labels stay hidden. So the reduction writes ciphertexts that open in exactly this way, and arranges that
the answer it wants is one of the bits of x. It never learns x itself: x exists only in the security proof. -/

noncomputable section
set_option synthInstance.maxSize 2048
namespace CircuitMinimization.Sums
open Pke Finset
open Pke.Kdm (Str)

variable (C : Cipher)

/-! ## Ciphertexts that open with a witness -/

/-- The form of a ciphertext for a message from A. To open it one needs a witness, which consists of bits indexed by X and of points
of G indexed by Q, and the answers of an oracle at these points. Opening gives the message and one label for each bit of the witness. -/
structure Format (G A : Str) : Type 1 where
  Ct : Str
  (X Q : Type)
  [finX : Fintype X] [finQ : Fintype Q]
  dec : Ct × ((X → F2) × (Q → G)) × (Q → F2) → A × (X → C.Key) × (Q → Idx G → C.Key)

attribute [instance] Format.finX Format.finQ

namespace Format
variable {C} {G A : Str} (F : Format C G A)

abbrev Witness : Type := (F.X → F2) × (F.Q → G)

/-- A bit of a point has a label for each of its two values. The other bits have a label only for the value 1. -/
abbrev Labels : Type := (F.X → C.Key) × (F.Q → Idx G → F2 → C.Key)

abbrev Selection : Type := (F.X → C.Key) × (F.Q → Idx G → C.Key)

/-- The labels that a witness selects. -/
def select (Y : F.Labels) (w : F.Witness) : F.Selection :=
  (fun a => when (w.1 a) (Y.1 a), fun q j => Y.2 q j (bit j (w.2 q)))

structure Small (cost queries : ℕ) : Prop where
  short : len F.Ct ≤ cost
  few_bits : Fintype.card F.X ≤ cost
  few_queries : Fintype.card F.Q ≤ queries
  circuit : HasCirc F.dec cost

/-- A simulator draws a witness, and writes a ciphertext knowing only the message and the labels that the witness selects. With the
oracle O, the witness opens this ciphertext. -/
structure Simulator (O : G → F2) : Type 1 where
  Ξ : Coins
  witness : Ξ → F.Witness
  write : Ξ → F.Selection → A → F.Ct
  shift : ∀ ξ Λ, IsShift (write ξ Λ)
  opens : ∀ ξ Y a, F.dec (write ξ (F.select Y (witness ξ)) a, witness ξ, fun q => O ((witness ξ).2 q)) =
    (a, F.select Y (witness ξ))

def Simulator.run {F : Format C G A} {O : G → F2} (I : F.Simulator O) (Y : F.Labels) (a : A) (ξ : I.Ξ) : F.Ct :=
  I.write ξ (F.select Y (I.witness ξ)) a

end Format

/-- Somebody who does not know z can prepare the distribution μ z: there is a random affine map whose value at every z is
indistinguishable from it. -/
def Prepared {Z T : Type} [Bits Z] [Bits T] (error : ℕ) (μ : Z → Law T) : Prop :=
  ∃ (Ω : Coins) (enc : Ω → Z → T), (∀ ω, IsAffine (enc ω)) ∧ ∀ z, C.Near error (law fun ω => enc ω z) (μ z)

/-- A **planting** of f. Without knowing z, the reduction prepares a ciphertext that has f z among the bits of its witness. The decoder
asks the oracle O only a few questions. -/
structure Planting {G Z : Str} (O : G → F2) (f : Z → F2) (cost queries : ℕ) : Type 1 where
  format : Format C G (.of (V 0))
  small : format.Small cost queries
  simulator : Z → format.Simulator O
  out : format.X
  value : ∀ z ξ, ((simulator z).witness ξ).1 out = f z
  prepared : ∀ Y, Prepared C cost fun z => law ((simulator z).run Y 0)

/-- A **lock** for the bits β z j. The reduction chooses an index j and two messages, and without knowing z it prepares a ciphertext that
carries the message number β z j. The ciphertext may reveal z, but it hides j and the other message. -/
structure Lock {G Z : Str} {D : Type} (O : G → F2) (β : Z → D → F2) (A : Str) (cost queries : ℕ) : Type 1 where
  format : Format C G A
  small : format.Small cost queries
  simulator : Z → format.Simulator O
  prepared : ∀ (j : D) (a : F2 → A) Y, Prepared C cost fun z => law ((simulator z).run Y (a (β z j)))

/-! ## Garbling -/

/-- A **garbling** of a secret linear combination of public functions φ of hidden bits x. It is made from both labels of every hidden
bit. Whoever has x and the labels that it selects learns the value at x, and nothing else if the other labels are uniform. -/
structure Garbling {X ι : Type} [Fintype X] [Fintype ι] (φ : (X → F2) → ι → F2) (A : Str) (cost : ℕ) : Type 1 where
  Ct : Str
  (Ω Ξ : Coins)
  garble : Ω → (X → F2 → C.Key) × (ι → A) → Ct
  eval : (X → F2) × (X → C.Key) × Ct → A
  simulate : Ξ → (X → F2) → (X → C.Key) → A → Ct
  garble_shift : ∀ ω, IsShift (garble ω)
  simulate_shift : ∀ ξ x Λ, IsShift (simulate ξ x Λ)
  correct : ∀ ξ x Λ a, eval (x, Λ, simulate ξ x Λ a) = a
  secure : ∀ x Λ c, C.Near cost (law fun p : Ω × (X → F2 → C.Key) => garble p.1 (plant₂ Λ x p.2, c))
    (law fun ξ => simulate ξ x Λ (∑ i, when (φ x i) (c i)))
  short : len Ct ≤ cost
  circuit : HasCirc eval cost

/-! ## Summing many bits by reading few words -/

/-- The random pair μ of a public string o and labels looks like an instance of the hint problem. For some hidden x that satisfies good,
the selected labels are decode o x, and the others are uniform. -/
def IsPlanted {O X : Type} [Bits O] [Fintype X] (error : ℕ) (μ : Law (O × (X → F2 → C.Key)))
    (decode : O → (X → F2) → X → C.Key) (good : (X → F2) → Prop) : Prop :=
  ∃ (Ξ : Coins) (o : Ξ → O) (x : Ξ → X → F2), (∀ ξ, good (x ξ)) ∧
    C.Near error μ (law fun p : Ξ × (X → F2 → C.Key) => (o p.1, plant₂ (decode (o p.1) (x p.1)) (x p.1) p.2))

/-- A **local sum** of bits β indexed by D. The reduction, which does not know the bits, lays out a few long tables in which each word
depends on a single one of them. The tables and the labels then form a planted instance with ∑ β among its hidden bits, whose
decoder reads just one word from each table. -/
structure LocalSum (D : Type) [Fintype D] (cost tables addressLength wordLength : ℕ) : Type 1 where
  (X Q : Type)
  [finX : Fintype X] [finQ : Fintype Q]
  (Pub Address Word : Str)
  Ω : Coins
  pub : Ω → Pub
  /-- The bit on which a word depends. -/
  index : Ω → Q → Address → D
  /-- The word, for each value of that bit. -/
  word : Ω → Q → Address → F2 → Word
  labels : Ω → X → F2 → C.Key
  out : X
  address : (X → F2) → Q → Address
  dec : Pub × (X → F2) × (Q → Word) → X → C.Key
  planted : ∀ β : D → F2, IsPlanted C cost (law fun ω => ((pub ω, fun q p => word ω q p (β (index ω q p))), labels ω))
    (fun o x => dec (o.1, x, fun q => o.2 q (address x q))) fun x => x out = ∑ j, β j
  few_tables : Fintype.card Q ≤ tables
  short_addresses : len Address ≤ addressLength
  short_words : len Word ≤ wordLength
  short : len Pub ≤ cost
  few_bits : Fintype.card X ≤ cost
  address_circuit : HasCirc address cost
  circuit : HasCirc dec cost

attribute [instance] LocalSum.finX LocalSum.finQ

/-! ## Oracles of low degree -/

/-- A question to the oracle of a polynomial over the field K: a weight and a point. -/
abbrev Query {h : ℕ} (K : BinField h) (σ : Type) [Fintype σ] : Str := .of (K × (σ → K))

/-- The answer is one bit of the weighted value. -/
def oracle {h : ℕ} {K : BinField h} {σ : Type} [Fintype σ] (φ : K →+ F2) (P : (σ → K) → K) (z : Query K σ) : F2 :=
  φ (z.1 * P z.2)

end CircuitMinimization.Sums
