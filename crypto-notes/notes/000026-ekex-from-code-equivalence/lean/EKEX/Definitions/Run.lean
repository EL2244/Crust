import EKEX.Definitions.HalfBatch
import EKEX.Definitions.Session

/-! # The two stories, the final phase, and a batch

Each party tosses a coin and plays its part in the story that the coin names. The final phase tests whether the coins
agree. This file follows the paper in counting rounds down: `t` is the number of rounds that are still to come. -/

noncomputable section
namespace EKEX
open Complexity Matrix
open scoped Finset

abbrev F : Type := ZMod 37

/-- The value of a commitment has two compartments, each a pair of field elements. -/
abbrev Value : Type := Fin 4 → F

def Value.first (v : Value) : Fin 2 → F := ![v 0, v 1]
def Value.second (v : Value) : Fin 2 → F := ![v 2, v 3]

structure Parameters where
  /-- The number of rounds after the first. -/
  last : ℕ
  /-- The sizes of the codes, as in `Schedule`. -/
  n : ℕ → ℕ
  excess : ℕ → ℤ
  /-- A noise vector has `ℓ₁` entries ±1 and `ℓ₂` entries ±2. -/
  (ℓ₁ ℓ₂ : ℕ)
  samples : ℕ
  threshold : ℕ
  /-- The number of runs in a half-batch. -/
  V : ℕ
  /-- How many runs of a batch may be kept. -/
  (fewest most : ℕ)
  /-- By how much the number of ones among Alice's bits in a half-batch may differ from `V / 2`. -/
  imbalance : ℕ
  /-- The degree bound of her polynomials in each round. -/
  degree : ℕ → ℕ

/-! ## The stories -/

/-- The coefficients λ of the power series Λ that satisfies 2 Λ = S (1 - Λ²). -/
def coefficient : ℕ → F
  | 0 => 0
  | 1 => 1 / 2
  | i + 2 => -(∑ j : Fin i, coefficient (j + 1) * coefficient (i - j)) / 2

def Λ (ξ : ℤ → Value) (t : ℕ) : Value := ∑ i ∈ Finset.range (t + 2), coefficient i • ξ (t - i)

/-- A party's secret choices for one run: its coin, and a uniform value for each `t` from -1 to `last + 1`. The even
coefficients of Λ vanish, so only the values at the parity of the coin have any effect. -/
abbrev Secrets (last : ℕ) : Type := Bool × (Fin (last + 3) → Value)

namespace Secrets
variable {last : ℕ} (s : Secrets last)

def drawn (t : ℤ) : Value := if h : -1 ≤ t ∧ t ≤ last + 1 then s.2 ⟨(t + 1).toNat, by omega⟩ else 0

/-- Alice's numbers. The first compartment of the last one is empty. -/
def ξ (t : ℤ) : Value := fun i => if t = -1 ∧ i < 2 then 0 else s.drawn t i

/-- Bob's numbers. The last one is zero, and so is the first compartment of the one before. -/
def η (t : ℤ) : Value := fun i => if t = -1 ∨ t = 0 ∧ i < 2 then 0 else s.drawn t i

/-- Round `t` has the parity of the party's coin. -/
def Leads (t : ℕ) : Prop := t % 2 = s.1.toNat

instance (t : ℕ) : Decidable (s.Leads t) := inferInstanceAs (Decidable (_ = _))

/-- Alice commits to `ξ t` in the rounds of her parity. In the others she takes that number away again, and relays. -/
def aliceScript : AliceScript 37 4 where
  relays r := ¬s.Leads (last - r)
  value r := let t := last - r; if s.Leads t then s.ξ t else -s.ξ (t + 1) - Λ s.ξ t

/-- Bob adds `η t` in the rounds of his parity. In the others he negates, and adds a constant. -/
def bobScript : BobScript 37 4 where
  turn r := if s.Leads (last - r) then 1 else -1
  shift r := let t := last - r; if s.Leads t then s.η t else 2 • s.η (t + 1) + Λ s.η t

end Secrets

/-! ## The final phase

It has six marked coordinates, in three pairs. -/

def threePairs (x y z : Fin 2 → F) : Fin 6 → F := ![x 0, x 1, y 0, y 1, z 0, z 1]

/-- Where Bob, with the coin `b`, puts two new coordinates among the four marked ones. -/
def arrange {n : ℕ} (b : Bool) (new : Fin 2 → F) (z : Fin 4 ⊕ Fin n → F) : Fin 6 ⊕ Fin n → F :=
  let v : Value := z ∘ Sum.inl
  Sum.elim (if b then threePairs new v.second v.first else threePairs v.first new v.second) (z ∘ Sum.inr)

/-- Two cosets of one code, one for each of the final numbers. -/
structure Cosets (n : ℕ) : Type where
  code : Code 37 (Fin 6 ⊕ Fin n)
  member : Bool → Fin 6 ⊕ Fin n → F

instance (n : ℕ) : Bits (Cosets n) := writtenAs fun c => (c.code, c.member)

/-- Bob's two cosets. He derives coset number `b` from the last commitment `B`. He makes the other himself, and keeps its
short member, which is the second component of the result. -/
def bobCosets {last n : ℕ} (bob : Secrets last) (B : Commitment 37 (Fin 4 ⊕ Fin n)) :
    Law (Cosets n × (Fin 6 ⊕ Fin n → F)) :=
  (randomFrame B.code.dual 2).bind fun frame =>
  law fun ((g, ω, w) : Mask n × (Bool → Fin 2 → F) × (Fin n → Bool)) =>
    let b := bob.1
    let X : Code 37 _ := .span F {y | ∃ x ∈ B.code.dual, ∃ α, y = g.apply (arrange b α (x + ∑ i, α i • frame i))}
    let derived := g.apply (arrange b 0 B.syndrome) +
      Sum.elim (threePairs 0 (if b then -(bob.η 1).second else 0) (ω b)) 0
    let own := opening
      (if b then threePairs (bob.η 1).first 0 (ω false) else threePairs 0 (-(2⁻¹ : F) • (bob.η 0).second) (ω true)) w
    (⟨X, fun j => representative X (if j = b then derived else own)⟩, own)

/-- A uniform vector with `ℓ₁` entries ±1, `ℓ₂` entries ±2 and zeros elsewhere. -/
def noise (p : ℕ) [Modulus p] (n ℓ₁ ℓ₂ : ℕ) : Law (Fin n → ZMod p) :=
  uniformOn fun e => (∀ i, lee (e i) ≤ 2) ∧ #{i | lee (e i) = 1} = ℓ₁ ∧ #{i | lee (e i) = 2} = ℓ₂

/-- The dot products of a short vector with the echelon basis of the code, and a number for each coset. -/
abbrev Sample (n : ℕ) : Type := (Fin 6 ⊕ Fin n → F) × (Bool → F)

/-- Alice encrypts zero under both cosets. Under coset number `a` this decrypts only if the coset holds her number `χ`. -/
def aliceSample {last n : ℕ} (ℓ₁ ℓ₂ : ℕ) (alice : Secrets last) (c : Cosets n) : Law (Sample n) :=
  (noise 37 n ℓ₁ ℓ₂).bind fun e =>
  law fun μ : Fin 2 → F =>
    let a := alice.1
    let χ := if a then -(2⁻¹ : F) • (alice.ξ (-1)).second else (alice.ξ 0).first
    let short := Sum.elim (if a then threePairs 0 μ 0 else threePairs μ 0 0) e
    (echelon c.code *ᵥ short, fun j => c.member j ⬝ᵥ short - if j = a then μ ⬝ᵥ χ else 0)

/-- The decryption of a sample under coset number `j`, with a short member `z` of that coset. -/
def Sample.decrypt {n : ℕ} (s : Sample n) (j : Bool) (z : Fin 6 ⊕ Fin n → F) : F := s.2 j + z ⬝ᵥ s.1

namespace Parameters
variable (P : Parameters)

@[reducible] def schedule : Schedule := ⟨4, P.last, P.n, P.excess⟩

/-- The last three messages: Bob's cosets, Alice's samples, and whether Bob keeps the run. -/
abbrev Ending : Type := Cosets (P.n P.last) × (Fin P.samples → Sample (P.n P.last)) × Bool

def finalPhase (alice bob : Secrets P.last) (B : Commitment 37 (P.schedule.Coord P.last)) : Law P.Ending :=
  (bobCosets bob B).bind fun (cosets, own) =>
  ((aliceSample P.ℓ₁ P.ℓ₂ alice cosets).iid (Fin P.samples)).map fun sample =>
    (cosets, sample, decide (∑ i, lee ((sample i).decrypt (!bob.1) own / 2) ≤ P.threshold))

/-! ## A batch -/

/-- All messages of one run. -/
abbrev View : Type := P.schedule.Past 37 P.last × P.schedule.Offer P.last 37 × P.Ending

def View.kept {P : Parameters} (v : P.View) : Bool := v.2.2.2.2

/-- The messages of a half-batch, for given secrets. -/
def play (alice bob : Fin P.V → Secrets P.last) : Law (Fin P.V → P.View) :=
  (P.schedule.rounds P.degree (fun i => (alice i).aliceScript) (fun i => (bob i).bobScript) P.last).bind fun s =>
    Law.pi fun i => (P.finalPhase (alice i) (bob i) (s i).offer.2).map fun ending => ((s i).past, (s i).offer, ending)

def AlmostBalanced (a : Fin P.V → Bool) : Prop :=
  |2 * (#{i | a i} : ℤ) - P.V| ≤ 2 * P.imbalance

/-- For each run of a half-batch: its messages, Alice's coin and Bob's coin. -/
def halfBatch : Law (Fin P.V → P.View × Bool × Bool) :=
  (uniformOn fun alice : Fin P.V → Secrets P.last => P.AlmostBalanced fun i => (alice i).1).bind fun alice =>
  (unif (Fin P.V → Secrets P.last)).bind fun bob =>
  (P.play alice bob).map fun view i => (view i, (alice i).1, (bob i).1)

/-- A batch is two independent half-batches, its even and its odd runs. With `swap`, the parties exchange the roles of
Alice and Bob in the odd runs. -/
@[reducible] def protocol (swap : Bool) : Protocol where
  Messages := Fin (P.V * 2) → P.View
  runs := P.V * 2
  fewest := P.fewest
  most := P.most
  batch := (P.halfBatch.iid (Fin 2)).map fun half =>
    let run (k : Fin (P.V * 2)) := half k.modNat k.divNat
    let coins (k : Fin (P.V * 2)) := if swap ∧ k.modNat = 1 then (run k).2.swap else (run k).2
    ⟨fun k => (run k).1, fun k => (run k).1.kept, fun k => (coins k).1, fun k => (coins k).2⟩

end Parameters
end EKEX
