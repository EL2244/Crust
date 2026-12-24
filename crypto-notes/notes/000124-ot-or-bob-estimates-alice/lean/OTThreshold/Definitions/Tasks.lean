import OTThreshold.Definitions.Protocols

/-! # Fair coin tossing and differentially private computation -/

noncomputable section
namespace OTThreshold
open Complexity Filter
open Cryptography (Str Efficient PPT Negligible)

/-! ## Coin tossing (Definition 13.1) -/

/-- The view as it was after `k` messages. -/
def View.upTo {A : Type} (v : View A) (k : ℕ) : View A := { v with messages := v.messages.take k }

/-- A PPT fail-stop adversary. It follows the protocol, but whenever it is to send a message it may quit instead. It decides
from its view, which determines that message, and from a further tape that it keeps for the whole execution. -/
structure FailStop where
  /-- `0` for Alice and `1` for Bob. The party `k % 2` sends the message that follows the first `k`. -/
  party : Fin 2
  coins : ℕ → ℕ
  quits : ℕ → Tape × View Unit → Bool
  polyTime : PolyTime coins
  efficient : Efficient quits

/-- The honest party's output. If the adversary first quits after `k` messages, the honest party computes its output from
the view that it has then. (If it never quits, `findIdx` gives `k = π.rounds`.) -/
def FailStop.outcome (A : FailStop) (κ : ℕ) (π : Protocol F2 F2) : Law F2 := do
  let r ← randomTape (A.coins κ)
  let (vA, vB) ← π.views () ()
  let own := if A.party = 0 then vA else vB
  let k := (List.range π.rounds).findIdx fun k => k % 2 = A.party.val && A.quits κ (r, own.upTo k)
  return if A.party = 0 then π.outB (vB.upTo k) else π.outA (vA.upTo k)

/-- There is an `ε`-fair coin-tossing protocol with `R` messages. The honest outputs are one uniform bit up to a negligible
error, which protocols built from OT have. -/
def FairCoinTossExists (R : ℕ) (ε : ℝ) : Prop :=
  ∃ π : ℕ → Protocol F2 F2, IsPPT π ∧ (∀ κ, (π κ).rounds = R) ∧
    (Negligible fun κ => statDist (π κ).source.outputs (law fun c : F2 => (c, c))) ∧
    ∀ A : FailStop, ∀ᶠ κ in atTop, |(A.outcome κ (π κ)).pr (· = 1) - 1 / 2| ≤ ε

/-! ## Differential privacy (Definition 15.1) -/

variable {ℓ : ℕ}

/-- The two inputs differ in one position. -/
def Neighbors (x x' : Str ℓ) : Prop := hammingDist x x' = 1

/-- No PPT test is more than `e ^ ε` times as likely to accept under `μ` as under `ν`, up to a negligible term. -/
def WithinFactor {V : Type} [Coded V] (ε : ℝ) (μ ν : ℕ → Law V) : Prop :=
  ∀ D : ℕ → V → Law F2, PPT D → ∃ negl, Negligible negl ∧ ∀ κ,
    ((μ κ).bind (D κ)).pr (· = 1) ≤ Real.exp ε * ((ν κ).bind (D κ)).pr (· = 1) + negl κ

/-- In `π` the parties get a common output, which is `φ x y` with probability at least `ρ`, and each party's view is
computationally `ε`-differentially private in the other's input. -/
structure ComputesPrivately (π : ℕ → ProtocolWithInputs (Str ℓ) (Str ℓ) F2 F2) (φ : Str ℓ → Str ℓ → F2) (ε ρ : ℝ) :
    Prop where
  common : ∀ x y, Negligible fun κ => ((π κ).views x y).pr fun v => (π κ).outA v.1 ≠ (π κ).outB v.2
  accurate : ∀ x y, ∀ᶠ κ in atTop, ρ ≤ ((π κ).views x y).pr fun v => (π κ).outA v.1 = φ x y
  alice : ∀ x y y', Neighbors y y' →
    WithinFactor ε (fun κ => ((π κ).views x y).map Prod.fst) (fun κ => ((π κ).views x y').map Prod.fst)
  bob : ∀ x x' y, Neighbors x x' →
    WithinFactor ε (fun κ => ((π κ).views x y).map Prod.snd) (fun κ => ((π κ).views x' y).map Prod.snd)

def PrivatelyComputable (φ : Str ℓ → Str ℓ → F2) (ε ρ : ℝ) : Prop := ∃ π, IsPPT π ∧ ComputesPrivately π φ ε ρ

def DependsOnBoth (φ : Str ℓ → Str ℓ → F2) : Prop := (∃ x x' y, φ x y ≠ φ x' y) ∧ ∃ x y y', φ x y ≠ φ x y'

def XOR (x y : Str 1) : F2 := x 0 + y 0

def AND (x y : Str 1) : F2 := x 0 * y 0

/-! Three accuracies, in increasing order, as functions of `l = e ^ ε`. At `l = 9` they are 82%, 82.8% and about 86.3%. -/

/-- What plain communication achieves for XOR. -/
def xorAccuracy (l : ℝ) : ℝ := (l ^ 2 + 1) / (l + 1) ^ 2

/-- What plain communication achieves for AND. -/
def andAccuracy (l : ℝ) : ℝ := l * (l ^ 2 + l + 2) / (l + 1) ^ 3

/-- A little less than `l / (l + 1)`, which is the best that privacy allows. -/
def nearlyBestAccuracy (l : ℝ) : ℝ := l / (l + 1) - (l - 1) ^ 2 / (l * (l + 1) * (2 * l + 1))

end OTThreshold
