import EKEX.Definitions.Run
import EkexMemory.Definitions.Decoding
import EkexMemory.Definitions.StrategyTable

/-! # A run and a batch of the variant

The rounds and the session are those of eKEX, with eight marked coordinates. This file says what the parties do to these
coordinates, and how a run ends: with three more long messages, and then the dialogues. -/

noncomputable section
namespace EkexMemory
open Complexity Matrix EKEX
open scoped Finset

abbrev 𝔽 : Type := ZMod 53

structure Parameters where
  /-- The number of rounds after the first. -/
  last : ℕ
  /-- The sizes of the codes, as in `Schedule`. -/
  n : ℕ → ℕ
  excess : ℕ → ℤ
  /-- A noise vector has `ℓ₁` entries ±1 and `ℓ₂` entries ±2. -/
  (ℓ₁ ℓ₂ : ℕ)
  samples : ℕ
  strategy : Strategy 8
  /-- The number of runs in a batch, and how many of them may be kept. -/
  (runs fewest most : ℕ)
  /-- By how much the number of ones among Alice's bits may differ from `runs / 2`. -/
  imbalance : ℕ
  /-- The degree bound of her polynomials in each round. -/
  degree : ℕ → ℕ

/-! ## Forms and blocks -/

/-- The forms of a vector are the sum and the difference of each pair of its entries. Row `i` is the paper's gᵢ. -/
def forms (K : ℕ) : Matrix (Fin K) (Fin K) 𝔽 :=
  of fun i k => if i.val / 2 = k.val / 2 then sign (i.val.bodd && k.val.bodd) else 0

/-- The vector whose forms take the values `c`. -/
def withForms {K : ℕ} (c : Fin K → 𝔽) : Fin K → 𝔽 := (2⁻¹ : 𝔽) • forms K *ᵥ c

/-- The first four or the last four of eight entries. -/
def block {α : Type} (j : Bool) (v : Fin 8 → α) : Fin 4 → α := fun i => v (if j then i.natAdd 4 else i.castAdd 4)

/-- Twelve entries: `x` in block number `j`, `y` in block number `1 - j`, and `z` in the third. -/
def threeBlocks (j : Bool) (x y z : Fin 4 → 𝔽) : Fin 12 → 𝔽 := Fin.append (if j then Fin.append y x else Fin.append x y) z

/-! ## The parties' secrets -/

/-- Alice's bit, and uniform values of the eight forms: for each round; for her translation in the final phase; and for the coset
that she makes herself. -/
structure AliceSecrets (last : ℕ) : Type where
  bit : Bool
  inRound : Fin (last + 1) → Fin 8 → 𝔽
  shift : Fin 8 → 𝔽
  own : Fin 8 → 𝔽

namespace AliceSecrets
variable {last : ℕ}

def draw (last : ℕ) (a : Bool) : Law (AliceSecrets last) := law fun (c : _ × _ × _) => ⟨a, c.1, c.2.1, c.2.2⟩

variable (s : AliceSecrets last)

/-- She commits when the number of rounds to come has the parity of her bit, and relays otherwise. -/
def script : AliceScript 53 8 where
  relays r := (last - r).bodd != s.bit
  value r := withForms (s.inRound (Fin.ofNat _ r))

/-- A form of block `j` is at the time `t + j` when `t` rounds are to come. At the time 0 it is read in coset number `j`.
Bob's last answer leaves the first block alone, so there her translations in the last round and in the final phase add up. -/
def knows (decoded : Fin 4 → 𝔽) (i : Fin 8) : AliceKnows 𝔽 where
  drew
    | 0 => if (form (last + 1) i).j = s.bit then s.own i else s.shift i + if i < 4 then s.inRound (.last last) i else 0
    | t + 1 => s.inRound (Fin.ofNat _ ((form (last + 1) i).T - (t + 1))) i
  decoded := decoded (Fin.ofNat 4 i)

end AliceSecrets

/-- For each form Bob has a bit, and a uniform translation for each time. -/
abbrev BobSecrets (last : ℕ) : Type := Fin 8 → Bool × (Fin (last + 2) → 𝔽)

namespace BobSecrets
variable {last : ℕ} (s : BobSecrets last)

def knows (i : Fin 8) : BobKnows 𝔽 := ⟨(s i).1, fun t => (s i).2 (Fin.ofNat _ t)⟩

/-- He negates a form unless the time has the parity of its bit, and translates it. He leaves the time 0 to his samples. -/
def script : BobScript 53 8 :=
  let time (r : ℕ) (i : Fin 8) := (form (last + 1) i).T - r
  { turn r := (2⁻¹ : 𝔽) • (forms 8 * diagonal (fun i => sign (time r i ≠ 0 ∧ (time r i).bodd ≠ (s i).1)) * forms 8)
    shift r := withForms fun i => if time r i = 0 then 0 else (s.knows i).o (time r i) }

end BobSecrets

/-! ## The final phase -/

variable {last n : ℕ}

/-- (a) Bob changes the second block once more, and masks. -/
def lastAnswer (bob : BobSecrets last) (B : Commitment 53 (Fin 8 ⊕ Fin n)) : Law (Commitment 53 (Fin 8 ⊕ Fin n)) :=
  law fun g : Mask n => B.map fun z => g.apply (Sum.elim (bob.script.turn last *ᵥ (z ∘ Sum.inl) + bob.script.shift last) (z ∘ Sum.inr))

/-- Two cosets of one code, which has twelve marked coordinates. -/
structure Cosets (n : ℕ) : Type where
  code : Code 53 (Fin 12 ⊕ Fin n)
  member : Bool → Fin 12 ⊕ Fin n → 𝔽

instance : Bits (Cosets n) := writtenAs fun c => (c.code, c.member)

/-- Four new coordinates take the place of block number `a`, which moves to the third place. -/
def arrange (a : Bool) (new : Fin 4 → 𝔽) (z : Fin 8 ⊕ Fin n → 𝔽) : Fin 12 ⊕ Fin n → 𝔽 :=
  Sum.elim (threeBlocks a new (block (!a) (z ∘ Sum.inl)) (block a (z ∘ Sum.inl))) (z ∘ Sum.inr)

/-- (b) Alice derives coset number `1 - a` from Bob's answer `B`. She makes coset number `a` herself, and keeps its short member,
which is the second component of the result. -/
def aliceCosets (alice : AliceSecrets last) (B : Commitment 53 (Fin 8 ⊕ Fin n)) : Law (Cosets n × (Fin 12 ⊕ Fin n → 𝔽)) :=
  (randomFrame B.code.dual 4).bind fun frame =>
  law fun ((g, w) : Mask n × (Fin n → Bool)) =>
    let a := alice.bit
    let X : Code 53 _ := .span 𝔽 {y | ∃ x ∈ B.code.dual, ∃ α, y = g.apply (arrange a α (x + ∑ i, α i • frame i))}
    let derived := g.apply (arrange a 0 (B.syndrome + Sum.elim (withForms alice.shift) 0))
    let own := opening (threeBlocks a (block a (withForms alice.own)) 0 (block (!a) (withForms alice.own))) w
    (⟨X, fun j => representative X (if j = a then own else derived)⟩, own)

/-- The vector μ, the dot products of a short vector with the echelon basis of the code, and a number for each coset. -/
abbrev Sample (n : ℕ) : Type := (Fin 4 → 𝔽) × (Fin 12 ⊕ Fin n → 𝔽) × (Bool → 𝔽)

/-- (c) Under coset number `j`, Bob encrypts the dot product of μ with his answers to the four values that this coset holds. He does
not know these values. -/
def bobSample (ℓ₁ ℓ₂ : ℕ) (bob : BobSecrets last) (c : Cosets n) : Law (Sample n) :=
  (unif (Fin 4 → 𝔽)).bind fun μ =>
  (noise 53 n ℓ₁ ℓ₂).map fun e =>
    let marked (j : Bool) := forms 4 *ᵥ (μ * block j fun i => sign (bob i).1)
    let short := Sum.elim (threeBlocks false (marked false) (marked true) 0) e
    (μ, echelon c.code *ᵥ short, fun j => c.member j ⬝ᵥ short + μ ⬝ᵥ block j fun i => (bob i).2 0)

/-- The noisy equation that a sample gives under coset number `j`, with a short member `z` of that coset. -/
def Sample.decrypt (s : Sample n) (j : Bool) (z : Fin 12 ⊕ Fin n → 𝔽) : (Fin 4 → 𝔽) × 𝔽 := (s.1, s.2.2 j + z ⬝ᵥ s.2.1)

/-- An ending is three messages. Alice says whether the dialogue is open, Bob whether he asked, and she whether the run is discarded. -/
instance : Bits Ending := writtenAs fun
  | .closed => (false, false, false)
  | .opened asked => (true, asked, false)
  | .discard => (true, false, true)

/-- The messages of the dialogues, with each list of numbers filled up with zeros to one length. -/
abbrev Spoken (last : ℕ) : Type := Dialogues 8 (Bool × (Fin (last + 3) → 𝔽))

def inSlots (last : ℕ) (d : Dialogues 8 (Bool × List 𝔽)) : Spoken last :=
  fun i => (d i).map fun m => ((m.1.1, fun k => m.1.2.getD k 0), m.2)

namespace Parameters
variable (P : Parameters)

@[reducible] def schedule : Schedule := ⟨8, P.last, P.n, P.excess⟩

/-- The messages after the rounds. The last says whether Bob keeps the run. -/
abbrev Final : Type := Commitment 53 (P.schedule.Coord P.last) × Cosets (P.n P.last) × (Fin P.samples → Sample (P.n P.last)) ×
  Spoken P.last × Bool

/-- These messages, and Bob's bit, from the last commitment `B`. -/
def finalPhase (alice : AliceSecrets P.last) (bob : BobSecrets P.last) (B : Commitment 53 (P.schedule.Coord P.last)) :
    Law (P.Final × Option Bool) :=
  (lastAnswer bob B).bind fun answer =>
  (aliceCosets alice answer).bind fun (cosets, own) =>
  ((bobSample P.ℓ₁ P.ℓ₂ bob cosets).iid (Fin P.samples)).bind fun sample =>
    let decoded := decode fun i => (sample i).decrypt alice.bit own
    (shortMessages P.strategy (P.last + 1) alice.bit (alice.knows decoded) bob.knows).map fun (dialogues, b) =>
      ((answer, cosets, sample, inSlots P.last dialogues, b.isSome), b)

/-! ## A batch -/

/-- All messages of one run. -/
abbrev View : Type := P.schedule.Past 53 P.last × P.schedule.Offer P.last 53 × P.Final

def AlmostBalanced (a : Fin P.runs → Bool) : Prop := |2 * (#{i | a i} : ℤ) - P.runs| ≤ 2 * P.imbalance

set_option synthInstance.maxSize 512 in
instance : Bits P.View := inferInstance

/-- All runs of a batch share Alice's polynomials. -/
@[reducible] def protocol : Protocol where
  Messages := Fin P.runs → P.View
  runs := P.runs
  fewest := P.fewest
  most := P.most
  batch :=
    (uniformOn P.AlmostBalanced).bind fun a =>
    (Law.pi fun i => AliceSecrets.draw P.last (a i)).bind fun alice =>
    (unif (Fin P.runs → BobSecrets P.last)).bind fun bob =>
    (P.schedule.rounds P.degree (fun i => (alice i).script) (fun i => (bob i).script) P.last).bind fun s =>
    (Law.pi fun i => P.finalPhase (alice i) (bob i) (s i).offer.2).map fun final =>
      { messages i := ((s i).past, (s i).offer, (final i).1)
        kept i := (final i).2.isSome
        alice := a
        bob i := (final i).2.getD false }

end Parameters
end EkexMemory
