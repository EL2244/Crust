import ThreeXors.PostQuantum.FixingAnswers.Definitions
import Shared.Probability.Basic

/-! # Distinguishing is a game

The attacker sees a sample from one of two distributions, chosen by a coin, and guesses the coin. It wins with
probability one half plus half its advantage. So gates that keep this game hard, for both orders of the two
distributions, keep them indistinguishable. -/

noncomputable section
namespace ThreeXors.PostQuantum.FixingAnswers
open Complexity Cryptography Shared.Quantum
variable {X : Type}

/-- The advantage of the randomized test D, with its sign. -/
def gap (μ ν : Law X) (D : X → Law F2) : ℝ := (μ.bind D).pr (· = 1) - (ν.bind D).pr (· = 1)

theorem gap_swap (μ ν : Law X) (D : X → Law F2) : gap ν μ D = -gap μ ν D := (neg_sub _ _).symm

theorem gap_le_one (μ ν : Law X) (D : X → Law F2) : gap μ ν D ≤ 1 :=
  (sub_le_self _ (Law.pr_nonneg _ _)).trans (Law.pr_le_one _ _)

/-- To bound the advantage, bound the signed advantage for both orders. -/
theorem advantage_le_of_gap_le {μ ν : Law X} {D : X → Law F2} {ε : ℝ} (h : gap μ ν D ≤ ε) (h' : gap ν μ D ≤ ε) :
    advantage D μ ν ≤ ε :=
  abs_sub_le_iff.2 ⟨h, h'⟩

/-- The right guess is 1 for a sample from μ, and 0 for a sample from ν. -/
def guessingGame (μ ν : Law X) : Law (X × Set F2) :=
  (unif F2).bind fun b => (if b = 1 then μ else ν).map fun x => (x, {c | c = b})

/-- A test wins the guessing game with probability one half plus half its signed advantage. -/
theorem success_guessingGame (μ ν : Law X) (D : X → Law F2) :
    ((guessingGame μ ν).ex fun g => (D g.1).pr (· ∈ g.2)) = 1 / 2 + gap μ ν D / 2 := by
  have zero : (ν.bind D).pr (· = 0) = 1 - (ν.bind D).pr (· = 1) :=
    (Law.pr_congr _ fun _ => F2.ne_one_iff.symm).trans (Law.pr_not _ _)
  change ((unif F2).ex fun b => ((if b = 1 then μ else ν).bind D).pr (· = b)) = _
  rw [ex_unif_F2, ite_eq_right zero_ne_one, ite_eq_left rfl, zero, gap]
  ring

variable [Bits X] {G : GateSet} {Q : Set QGate} {advice : Advice} {μ ν : Law X} {S s : ℕ} {ε : ℝ}

/-- If the gates keep the guessing game hard, then they add at most 2/s to the signed advantage. -/
theorem gap_le_of_keepsGameHard (keeps : KeepsGameHard G Q advice (guessingGame μ ν) S s)
    (quantum : ∀ D, HasQCirc Q advice D S → gap μ ν D ≤ ε) {D : X → F2} (small : HasCircWith G D s) :
    gap μ ν (fun x => .pure (D x)) ≤ ε + 2 * (1 / s) := by
  have hard : QHard Q advice (guessingGame μ ν) S (1 / 2 + ε / 2) := fun A hA => by
    rw [success_guessingGame]
    linarith [quantum A hA]
  have wins := (success_guessingGame μ ν fun x => .pure (D x)).symm.trans_le (keeps _ hard D small)
  linarith

/-- If they do so for both orders, then they keep the two distributions indistinguishable. -/
theorem indistWith_of_keepsGameHard (keeps : KeepsGameHard G Q advice (guessingGame μ ν) S s)
    (keeps' : KeepsGameHard G Q advice (guessingGame ν μ) S s) (quantum : QIndist Q advice S ε μ ν) :
    IndistWith G s (ε + 2 * (1 / s)) μ ν := fun _ small =>
  advantage_le_of_gap_le (gap_le_of_keepsGameHard keeps (fun D hD => (abs_sub_le_iff.1 (quantum D hD)).1) small)
    (gap_le_of_keepsGameHard keeps' (fun D hD => (abs_sub_le_iff.1 (quantum D hD)).2) small)

end ThreeXors.PostQuantum.FixingAnswers
