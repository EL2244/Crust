import EvaluationWithoutOT.Definitions.Tasks

/-!
# What is proved

Each separation provides one fixed oracle, which also does the work of the paper's PSPACE oracle. The protocols that we
build are uniform and resist non-uniform adversaries. The impossibility results hold in both models. The paper asks that
`R`, `L` and `r` be computable in polynomial time. That is not needed here, since the oracle supplies their values.
-/

namespace EvaluationWithoutOT
open Filter Shared

/-! ## Evaluating a table -/

/-- **Theorem 1.1.** If the number of rounds grows, however slowly, then relative to an oracle every finite function
without an embedded OR has a protocol that is secure against semi-honest parties, although there is neither OT nor key
agreement. -/
def EvaluationWithoutKeyAgreement : Prop :=
  ∀ R : ℕ → ℕ, (∀ κ, 3 ≤ R κ) → Tendsto R atTop atTop →
    ∃ O : Oracle,
      (∀ (a b : ℕ) (f : Fin a → Fin b → ℕ), NoEmbeddedOR f → ∃ P, SecurelyEvaluates O R P f) ∧
      NoOT O ∧ NoKeyAgreement O

open Complexity (encode) in
/-- **Kushilevitz's table** is one of these functions, and it is nontrivial. No protocol for it, with any number of
rounds, has both a small error and a small advantage for adversaries with unlimited time. -/
def KushilevitzIsIntermediate : Prop :=
  NoEmbeddedOR kushilevitz ∧ ∃ ε > (0 : ℝ), ∀ P : Protocol ℕ,
    (∀ x y, (P.outputs (encode x) (encode y)).pr (· ≠ (kushilevitz x y, kushilevitz x y)) ≤ ε) →
    ∃ D, ¬P.Hides kushilevitz D ε

/-- Against every coin-tossing protocol with `R` rounds there are four fail-stop cheaters, two against each party, such
that for each large `κ` one of them achieves a bias of more than `1 / (2000 √R)`. They decide when to quit from their
view alone. -/
def NoFairCoin (O : Oracle) : Prop :=
  ∀ m P, Protocol.IsEfficient m O P → TossesCoin P →
    ∃ quits : Party → Bool → ℕ → View → Bool, (∀ p i, Efficient m O (quits p i)) ∧
      ∀ᶠ κ in atTop, ∃ p i,
        1 / (2000 * √(P κ).rounds) < (P κ).bias p ((P κ).failStop (!p) (quits p i κ))

/-- **Theorem 7.1.** With `2r + 1` rounds the protocols have security `κ ^ r`, which is exponential if `r = κ` for large
`κ`. (It is at least the paper's `2 ^ (r B / 3)` for every permitted length `B` of the tags.) Relative to the same
oracle, no coin toss beats the bias `1 / √R` by more than a constant factor. -/
def GradualRelease : Prop :=
  ∀ r : ℕ → ℕ, (∀ κ, 0 < r κ) → (∀ᶠ κ in atTop, r κ ≤ κ) → Tendsto r atTop atTop →
    ∃ O : Oracle,
      (∀ (a b : ℕ) (f : Fin a → Fin b → ℕ), NoEmbeddedOR f →
        ∃ P, SecurelyEvaluates O (fun κ => 2 * r κ + 1) P f ∧
          WithSecurity O (fun κ => κ ^ r κ) fun κ D ε => (P κ).Hides f D ε) ∧
      NoOT O ∧ NoKeyAgreement O ∧ NoFairCoin O

/-! ## Tossing a coin -/

/-- There is an exact coin toss with at most `R κ` rounds and bias `β`. It has security `κ ^ L` as long as `L ≤ κ`. -/
def HasCoinToss (O : Oracle) (R L : ℕ → ℕ) (β : ℕ → ℝ) : Prop :=
  ∃ P, IsExactCoinToss O R P ∧ BiasAtMost O P β ∧
    WithSecurity O (fun κ => κ ^ min (L κ) κ) fun κ C ε => ∀ p, (P κ).bias p C ≤ β κ + ε

/-- **Theorem 1.2.** Relative to an oracle, the bias can be `O(L² / R)` although there is no OT. The factor `L` tends
to infinity as slowly as we like. -/
def FairCoinWithoutOT : Prop :=
  ∃ C : ℝ, ∀ R L : ℕ → ℕ, (∀ κ, 0 < R κ) → PolyBounded R → Tendsto L atTop atTop →
    ∃ O : Oracle, HasCoinToss O R L (fun κ => C * (L κ : ℝ) ^ 2 / R κ) ∧ NoOT O

/-- **Theorem 1.3.** Relative to an oracle, the bias can be `O(L³ log κ / R)` although there is not even key
agreement. -/
def FairCoinWithoutKeyAgreement : Prop :=
  ∃ C : ℝ, ∀ R L : ℕ → ℕ, (∀ κ, 0 < R κ) → PolyBounded R → Tendsto L atTop atTop →
    ∃ O : Oracle, HasCoinToss O R L (fun κ => C * (L κ : ℝ) ^ 3 * Real.logb 2 κ / R κ) ∧ NoOT O ∧ NoKeyAgreement O

/-- **Hence** a bias of `o(1 / √R)` is possible without OT whenever `R` tends to infinity, and without key agreement
when `R = ω(log² κ)`. -/
def BeatsSquareRoot : Prop :=
  ∀ R : ℕ → ℕ, (∀ κ, 0 < R κ) → PolyBounded R → Tendsto R atTop atTop →
    ∃ O : Oracle, (∃ P β, IsExactCoinToss O R P ∧ BiasAtMost O P β ∧ β =o[atTop] fun κ => 1 / √(R κ)) ∧ NoOT O ∧
      (Tendsto (fun κ : ℕ => R κ / Real.logb 2 κ ^ 2) atTop atTop → NoKeyAgreement O)

/-- **Corollary 9.6.** There is no fully black-box construction of OT from coin tossing with the optimal bias
`O(1 / R)`. The reason is a pair of oracles: protocols have the first, which is enough to toss the coin, and adversaries
have both. -/
def NoBlackBoxOTFromOptimalCoin : Prop :=
  ∃ C : ℝ, ∀ R : ℕ → ℕ, (∀ κ, 0 < R κ) → PolyBounded R →
    (∃ O₁ O₂ : Oracle, (∃ P, IsExactCoinToss O₁ R P ∧ BiasAtMost (join O₁ O₂) P fun κ => C / R κ) ∧
      ∀ m P, Protocol.IsEfficient m O₁ P → ¬IsOT m (join O₁ O₂) P) ∧
    ∀ m, ¬BlackBoxOTFromCoin m R fun κ => C / R κ

/-! ## Tests of the definitions -/

/-- Relative to some other oracle, OT and key agreement do exist. -/
def OTRelativeToSomeOracle : Prop :=
  ∃ O : Oracle, ∀ m,
    (∃ P, Protocol.IsEfficient m O P ∧ IsOT m O P) ∧ ∃ P, Protocol.IsEfficient m O P ∧ IsKeyAgreement m O P

/-- The cheaters of `NoFairCoin` are among those that `BiasAtMost` speaks of. So relative to the oracle of Theorem 7.1,
no coin toss has bias at most `1 / (2000 √R)`. -/
def FailStopCheatersCount : Prop :=
  ∀ O R P, NoFairCoin O → IsCoinToss O R P → ¬BiasAtMost O P fun κ => 1 / (2000 * √(R κ))

/-- Theorem 1.1 fails for `R = 3`. Relative to every oracle, a secure protocol for Kushilevitz's table with at most
three rounds gives OT. -/
def ThreeRoundsGiveOT : Prop := ∀ O P, SecurelyEvaluates O (fun _ => 3) P kushilevitz → ¬NoOT O

/-- Cleve's bound holds relative to every oracle, so the bias `O(1 / R)` is optimal. -/
def CleveBound : Prop := ∀ O R P, IsCoinToss O R P → ¬BiasAtMost O P fun κ => 1 / (16 * R κ)

end EvaluationWithoutOT
