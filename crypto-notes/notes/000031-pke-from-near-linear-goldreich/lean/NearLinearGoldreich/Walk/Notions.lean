import Foundations.Bits.Strings
import Foundations.Prob.Hiding
import Foundations.Program.Fold
import Foundations.Extra

/-! # What the walk achieves

A coin is tilted toward each of h bits in turn. If each string of these bits looks uniform once noise is added to it, then
no tilt can be noticed, and the tosses look uniform. Yet a toss is nearly always a fixed function of its h bits. -/
noncomputable section
namespace NearLinearGoldreich
open Pke

/-- The string Λ is computed from a public string and a secret. With independent noise bits of bias b added to it, it looks
uniform next to the public string. `ParitiesHard` says this of the parities. -/
def HiddenByNoise {Pub Secret I : Type} [Finite Pub] [Nonempty Pub] [Bits Pub] [Finite Secret] [Nonempty Secret] [Finite I]
    (b : ℝ) (S : ℕ) (ε : ℝ) (Λ : Pub → Secret → I → F2) : Prop :=
  ∀ (Coin : Type) [Finite Coin] [Nonempty Coin] (e : Coin → F2), (unif Coin).pr (e · = 1) = (1 - b) / 2 →
    Pseudorandom S ε fun ω : Pub × Secret × (I → Coin) => (ω.1, fun i => Λ ω.1 ω.2.1 i + e (ω.2.2 i))

/-- A walk of h steps that turns noise of bias b into errors of probability 2^-q. -/
structure Walk (b : ℝ) (q h : ℕ) : Type 1 where
  Coin : Type
  [finite : Finite Coin]
  [nonempty : Nonempty Coin]
  /-- A toss of the coin that has been tilted toward the given bits. -/
  toss : V h → Coin → F2
  /-- Its more likely outcome. -/
  Dec : V h → F2
  /-- Lemma 8.1(a). -/
  settles : ((unif (V h × Coin)).pr fun w => toss w.1 w.2 ≠ Dec w.1) ≤ 1 / 2 ^ q
  /-- Lemma 8.1(b). -/
  program : HasProg Dec (h ^ 3)
  /-- Lemma 8.2. The strings Λ t share their public string and have independent secrets. -/
  hides : ∀ {Pub Secret I : Type} [Finite Pub] [Nonempty Pub] [Bits Pub] [Finite Secret] [Nonempty Secret] [Fintype I]
    (Λ : Fin h → Pub → Secret → I → F2) {S S' S₁ : ℕ} {ε : ℝ}, (∀ t σ, HasCirc (Λ t · σ) S₁) →
    (∀ t, HiddenByNoise b S ε (Λ t)) → S' + h * S₁ + Fintype.card I * h ^ 8 ≤ S →
    Pseudorandom S' (h * ε) fun ω : Pub × (Fin h → Secret) × (I → Coin) =>
      (ω.1, fun i => toss (fun t => Λ t ω.1 (ω.2.1 t) i) (ω.2.2 i))

attribute [instance] Walk.finite Walk.nonempty

end NearLinearGoldreich
