import OneWayActions.OneOracle.Games

/-!
# Telling two distributions apart

Distinguishing is a game: guess from which of two laws the challenge was drawn. If the two laws look alike in the quotients,
then this game has a value close to one half, and so has the game in which the laws change places. So by `OneOracle/Games`
they are hard to tell apart.
-/

noncomputable section
namespace OneWayActions
open Complexity Cryptography Classical Filter Shared

/-- How a challenge in `C` is presented. It has some positions, and the player's input is made from their encodings. -/
structure Presentation (C Slot Ω E X : Type) where
  shown : C → Slot → Ω
  input : C → (Slot → E) → X

namespace Presentation
variable {C Slot Ω E X : Type} (p : Presentation C Slot Ω E X) (μ ν : Law C)

/-- What the player sees of the challenge `c`. -/
def seen (encode : Ω → E) (c : C) : X := p.input c fun i => encode (p.shown c i)

/-- Whenever the encodings depend only on the hash, the player sees nearly the same under `μ` as under `ν`. The statistical
distance is at most `ε` on average over the key. -/
def LookAlike (h : RandomHash Ω) (ε : ℝ) : Prop :=
  ∃ δ, h.keys.ex δ ≤ ε ∧ ∀ ω (encode : h.Value → E),
    Close (δ ω) (μ.map (p.seen fun z => encode (h.hash ω z))) (ν.map (p.seen fun z => encode (h.hash ω z)))

variable {p μ ν} in
theorem LookAlike.symm {h : RandomHash Ω} {ε : ℝ} (alike : p.LookAlike μ ν h ε) : p.LookAlike ν μ h ε :=
  let ⟨δ, small, close⟩ := alike
  ⟨δ, small, fun ω encode => (close ω encode).symm⟩

variable [Finite C] [Fintype Slot] [Bits X]

/-- The game of guessing whether the challenge was drawn from `μ` or from `ν`. -/
@[reducible] def guessingGame : Game Ω E where
  Challenge := Bool × C
  Slot := Slot
  Input := Idx X
  Output := Unit
  draw := (unif Bool).bind fun b => (cond b μ ν).map (Prod.mk b)
  shown c := p.shown c.2
  input c y := bitsOf (p.input c.2 y)
  wins c guess := guess () = c.1

theorem fits_guessingGame : (p.guessingGame μ ν).Fits (Fintype.card Slot + len X + 1) :=
  ⟨show Fintype.card Slot ≤ _ by omega, show len X ≤ _ by omega, by simp⟩

/-- A player wins with probability one half, plus half of its advantage. -/
theorem success_guessingGame (encode : Ω → E) (D : (Idx X → Bool) → Unit → Bool) :
    (p.guessingGame μ ν).success encode D = 1 / 2 +
      (((μ.map (p.seen encode)).pr fun x => D (bitsOf x) ()) - (ν.map (p.seen encode)).pr fun x => D (bitsOf x) ()) / 2 := by
  simp only [Game.success, seen, Law.pr_bind, ex_unif_bool, Law.pr_map, Bool.cond_true, Bool.cond_false, ← Bool.not_eq_true,
    Law.pr_not]
  ring

variable {p μ ν} in
theorem LookAlike.valueAtMost {h : RandomHash Ω} {ε : ℝ} (alike : p.LookAlike μ ν h ε) :
    (p.guessingGame μ ν).ValueAtMost h.keys h.hash (1 / 2 + ε / 2) := fun encode D => by
  obtain ⟨δ, small, close⟩ := alike
  calc _ ≤ h.keys.ex fun ω => 1 / 2 + δ ω / 2 := Law.ex_mono _ fun ω => by
        have advantage := (abs_sub_le_iff.1 (close ω (encode ω) fun x => D ω (bitsOf x) ())).1
        rw [success_guessingGame]
        linarith
    _ ≤ 1 / 2 + ε / 2 := by
        rw [Law.ex_add, Law.ex_const, Law.ex_div_const]
        linarith

end Presentation

namespace Towers.Resists
variable {Ω C Slot X : ℕ → Type} [∀ n, Finite (Ω n)] [∀ n, Finite (C n)] [∀ n, Fintype (Slot n)] [∀ n, Bits (X n)]
  {T : Towers Ω} {S : ℕ → ℝ} (resists : T.Resists S) (p : ∀ n, Presentation (C n) (Slot n) (Ω n) (Str (T.length n)) (X n))
  {μ ν : ∀ n, Law (C n)} (poly : PolyBounded fun n => Fintype.card (Slot n) + len (X n) + 1)
  (alike : ∀ᶠ n in atTop, ∀ j ≤ (T.tower n).height, (p n).LookAlike (μ n) (ν n) ((T.tower n).level j) (1 / (2 * S n)))
include resists poly alike

/-- No circuit of size `S` wins the guessing game with probability above `1 / 2 + 1 / (2 S)`. -/
theorem eventually_hardToGuess : ∀ᶠ w in T.hashing.worlds, ∀ᶠ n in atTop, ∀ D, w.oracle.HasCircuit (S n) D →
    ((p n).guessingGame (μ n) (ν n)).success (T.encode w n) D ≤ 1 / 2 + 1 / S n / 2 := by
  have hard := resists.eventually_hard (fun n (_ : Unit) => (p n).guessingGame (μ n) (ν n)) poly
    (fun _ => by simpa using Nat.one_le_two_pow) (fun n _ => (p n).fits_guessingGame _ _)
    (alike.mono fun _ alike _ j le => (alike j le).valueAtMost)
  exact hard.mono fun w hard => hard.mono fun n hard D circuit => (hard () D circuit).trans_eq (by ring)

/-- **Two laws that look alike in the quotients are hard to tell apart.** -/
theorem eventually_hardToDistinguish : ∀ᶠ w in T.hashing.worlds, ∀ᶠ n in atTop,
    w.oracle.HardToDistinguish (S n) ((μ n).map ((p n).seen (T.encode w n))) ((ν n).map ((p n).seen (T.encode w n))) := by
  filter_upwards [resists.eventually_hardToGuess p poly alike,
    resists.eventually_hardToGuess p poly (alike.mono fun _ alike j le => (alike j le).symm)] with w forward backward
  filter_upwards [forward, backward] with n forward backward D circuit
  specialize forward D circuit
  specialize backward D circuit
  rw [Presentation.success_guessingGame] at forward backward
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

end Towers.Resists
end OneWayActions
