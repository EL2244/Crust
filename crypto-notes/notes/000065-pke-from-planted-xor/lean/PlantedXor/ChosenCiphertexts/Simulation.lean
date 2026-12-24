import Shared.Cryptography.Asymptotics
import Shared.Cryptography.Definitions.Encryption
import Shared.Probability.Basic

/-!
# The chosen-ciphertext game as a test

Suppose that the game can be played from a *view* that lacks part of the secret key, and that this goes wrong only if the
attacker forges a ciphertext. Then the attacker's output, and the event that it forges, are two tests of the view. If the
view is indistinguishable from an ideal one, in which the message is hidden and nobody can forge, the scheme is secure.

Nothing here depends on the model of computation.
-/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Filter Shared

/-- With the oracle `O` and the input `x`, the algorithm `A` depends only on the answers to the questions `asked O x`. -/
def Asks {Q R X Y : Type} (A : (Q → R) → X → Y) (asked : (Q → R) → X → List Q) : Prop :=
  ∀ O O' x, (∀ c ∈ asked O x, O' c = O c) → A O' x = A O x

/-- The two stages of an attacker, and their questions before and after the challenge. -/
structure Attacker (PK M C State : Type) where
  choose : (C → Option M) → PK → (F2 → M) × State
  guess : (C → Option M) → State × C → F2
  early : (C → Option M) → PK → List C
  late : (C → Option M) → State × C → List C
  asks_early : Asks choose early
  asks_late : Asks guess late

/-- How the game is played from a view. -/
structure Player (V PK M C : Type) where
  publicKey : V → PK
  decrypt : V → C → Option M
  challenge : V → M → C
  /-- Whether a ciphertext passes the test of authenticity under the key of the challenge. -/
  authentic : V → C → Bool

namespace Player
variable {V PK M C State : Type} [DecidableEq C] (S : Player V PK M C) (A : Attacker PK M C State)

/-- The input of the attacker's second stage. -/
def secondInput (b : F2) (v : V) : State × C :=
  ((A.choose (S.decrypt v) (S.publicKey v)).2, S.challenge v ((A.choose (S.decrypt v) (S.publicKey v)).1 b))

/-- The first test: the attacker's output. -/
def output (b : F2) (v : V) : F2 := A.guess (S.decrypt v) (S.secondInput A b v)

/-- Some question is authentic, and is not just the challenge handed back. -/
def forgery (v : V) (challenge : C) (early late : List C) : F2 :=
  if (∃ c ∈ early, S.authentic v c = true) ∨ ∃ c ∈ late, c ≠ challenge ∧ S.authentic v c = true then 1 else 0

/-- The second test: whether the attacker forges. -/
def alarm (b : F2) (v : V) : F2 :=
  S.forgery v (S.secondInput A b v).2 (A.early (S.decrypt v) (S.publicKey v)) (A.late (S.decrypt v) (S.secondInput A b v))

theorem forgery_eq_one {v : V} {challenge : C} {early late : List C} : S.forgery v challenge early late = 1 ↔
    (∃ c ∈ early, S.authentic v c = true) ∨ ∃ c ∈ late, c ≠ challenge ∧ S.authentic v c = true :=
  one_ne_zero.ite_eq_left_iff

/-- In the simulated game, each stage asks at most `Q` questions. -/
def AtMost (Q : ℕ) : Prop :=
  ∀ b v, (A.early (S.decrypt v) (S.publicKey v)).length ≤ Q ∧ (A.late (S.decrypt v) (S.secondInput A b v)).length ≤ Q

/-- On the real view the player is faithful to `E` until a forgery, except with probability `η`. On the ideal view the
message is hidden, and each attempt to forge succeeds with probability at most `η`. -/
structure Simulates {SK : Type} (E : Encryption PK SK M C) (real ideal : Law V) (η : ℝ) : Prop where
  faithful : ∀ {State} (A : Attacker PK M C State) b,
    |(E.ccaGame A.choose A.guess b).pr (· = 1) - real.pr (S.output A b · = 1)| ≤ η + real.pr (S.alarm A b · = 1)
  hidden : ∀ {State} (A : Attacker PK M C State), ideal.pr (S.output A 0 · = 1) = ideal.pr (S.output A 1 · = 1)
  unforgeable : ∀ {State} (A : Attacker PK M C State) b Q, S.AtMost A Q → ideal.pr (S.alarm A b · = 1) ≤ Q * η + Q * η

end Player

theorem advantage_with_coins {Ξ V : Type} (coins : Law Ξ) (test : Ξ → V → F2) (μ ν : Law V) :
    advantage (fun v => coins.map (test · v)) μ ν =
      |(coins.ex fun ρ => μ.pr (test ρ · = 1)) - coins.ex fun ρ => ν.pr (test ρ · = 1)| :=
  congrArg _ (congrArg₂ _ (Law.ex_comm μ coins _) (Law.ex_comm ν coins _))

/-- **If both tests have negligible advantage, so does the attacker.** -/
theorem negligible_of_simulates {V PK SK M C State Ξ : ℕ → Type} [∀ n, DecidableEq (C n)]
    {S : ∀ n, Player (V n) (PK n) (M n) (C n)} {E : ∀ n, Encryption (PK n) (SK n) (M n) (C n)} {real ideal : ∀ n, Law (V n)}
    (h : ∀ n, (S n).Simulates (E n) (real n) (ideal n) (1 / 2 ^ n)) (coins : ∀ n, Law (Ξ n))
    (A : ∀ n, Ξ n → Attacker (PK n) (M n) (C n) (State n)) {Q : ℕ → ℕ} (hQ : PolyBounded Q)
    (few : ∀ n ρ, (S n).AtMost (A n ρ) (Q n))
    (output : ∀ b, Negligible fun n =>
      advantage (fun v => (coins n).map fun ρ => (S n).output (A n ρ) b v) (real n) (ideal n))
    (alarm : ∀ b, Negligible fun n =>
      advantage (fun v => (coins n).map fun ρ => (S n).alarm (A n ρ) b v) (real n) (ideal n)) :
    Negligible fun n => ((coins n).bind fun ρ => (E n).ccaGame (A n ρ).choose (A n ρ).guess 0).pr (· = 1) -
      ((coins n).bind fun ρ => (E n).ccaGame (A n ρ).choose (A n ρ).guess 1).pr (· = 1) := by
  -- Each of the two games is close to the game on the ideal view.
  have near (b : F2) : Negligible fun n =>
      |((coins n).bind fun ρ => (E n).ccaGame (A n ρ).choose (A n ρ).guess b).pr (· = 1) -
      (coins n).ex fun ρ => (ideal n).pr ((S n).output (A n ρ) b · = 1)| := by
    have attempts := Negligible.inv_two_pow.poly_mul hQ
    refine (((output b).add (alarm b)).add (Negligible.inv_two_pow.add (attempts.add attempts))).of_le
      (.of_forall fun n => ?_)
    have faithful := (coins n).abs_ex_sub_le fun ρ => (h n).faithful (A n ρ) b
    have rare := (coins n).ex_le_const fun ρ => (h n).unforgeable (A n ρ) b _ (few n ρ)
    rw [Law.ex_add, Law.ex_const] at faithful
    rw [abs_abs, advantage_with_coins, advantage_with_coins, Law.pr_bind]
    refine (abs_sub_le _ ((coins n).ex fun ρ => (real n).pr ((S n).output (A n ρ) b · = 1)) _).trans ?_
    linarith [le_abs_self (((coins n).ex fun ρ => (real n).pr ((S n).alarm (A n ρ) b · = 1)) -
      (coins n).ex fun ρ => (ideal n).pr ((S n).alarm (A n ρ) b · = 1))]
  refine ((near 0).add (near 1)).of_le (.of_forall fun n => ?_)
  rw [(coins n).ex_congr fun ρ => (h n).hidden (A n ρ)]
  exact (abs_sub_le _ _ _).trans (add_le_add le_rfl (abs_sub_comm _ _).le)

end PlantedXor
