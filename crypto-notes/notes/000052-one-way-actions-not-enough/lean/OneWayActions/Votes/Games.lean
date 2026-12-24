import OneWayActions.Votes.QuotientLemma
import OneWayActions.Votes.Rehearsals
import Shared.LinearAlgebra.GrowthTactic

/-!
# What cannot be done in the quotient is hard

In a game, a player is shown the encodings of some positions and has to answer a question about them (Section 6.1). A small
algorithm behaves as it would in the quotient, and there the encodings depend only on the hashes. So it does hardly better
than an unbounded player who sees only hashes. This is the argument of Section 5.3, and of *Games* in Section 6.2.
-/

noncomputable section
namespace OneWayActions
open Cryptography Classical Filter

/-- A game on the positions `Ω`, with encodings in `E`. The challenge determines some positions, the player's input is made
from their encodings, and the challenge decides which outputs win. -/
structure Game (Ω E : Type) : Type 1 where
  (Challenge Slot Input Output : Type)
  [finiteChallenge : Finite Challenge]
  [fintypeSlot : Fintype Slot]
  [finiteInput : Finite Input]
  [finiteOutput : Finite Output]
  draw : Law Challenge
  shown : Challenge → Slot → Ω
  input : Challenge → (Slot → E) → Input → Bool
  wins : Challenge → (Output → Bool) → Prop

attribute [instance] Game.finiteChallenge Game.fintypeSlot Game.finiteInput Game.finiteOutput

/-- The probability that the player `A` wins, if the position `z` has the encoding `encode z`. -/
def Game.success {Ω E : Type} (g : Game Ω E) (encode : Ω → E) (A : (g.Input → Bool) → g.Output → Bool) : ℝ :=
  g.draw.pr fun c => g.wins c (A (g.input c fun i => encode (g.shown c i)))

/-- The *value* of the game is at most `v`. That is, if the encodings depend only on a random hash, then no player, who may
know the key and compute without limit, wins with probability above `v`. -/
def Game.ValueAtMost {Ω E Key Value : Type} (g : Game Ω E) (keys : Law Key) (hash : Key → Ω → Value) (v : ℝ) : Prop :=
  ∀ (encode : Key → Value → E) (A : Key → (g.Input → Bool) → g.Output → Bool),
    (keys.ex fun ω => g.success (fun z => encode ω (hash ω z)) (A ω)) ≤ v

instance : Nonempty Answer := ⟨⟨[], ∅⟩⟩

namespace Hashing
variable {H : Hashing} (g : Game H.Position (List Bool)) (A : (g.Input → Bool) → H.Alg (g.Output → Bool))

/-- One round, as an algorithm. The challenger encodes the positions, the player answers, and a win scores 1. -/
def playRound (c : g.Challenge) : H.Alg ℝ :=
  (askEach fun i => Query.encode (g.shown c i)).bind fun answers : _ → Answer =>
    (A (g.input c fun i => (answers i).string)).map fun output => if g.wins c output then 1 else 0

theorem run_playRound (O : H.Query → Answer) (c : g.Challenge) : (playRound g A c).run O =
    if g.wins c ((A (g.input c fun i => (O (.encode (g.shown c i))).string)).run O) then 1 else 0 := by
  simp [playRound]

variable {g A} {s q Q B : ℕ} {v ε : ℝ}

/-- In the quotient the encodings depend only on the hashes, so there the player wins with at most the value of the game. -/
theorem pr_win_quotient_le (value : g.ValueAtMost (H.voters s) id v) (predict) (h : H.History) (V : Finset H.Query)
    (F₀ : Table H.Query) : (g.draw.ex fun c =>
      ((H.voters s).bind (h.randomQuotient predict V F₀)).pr fun O => (playRound g A c).run O = 1) ≤ v := by
  let inQuotient (G : Table H.Query) (π) := h.override (quotient π (predict π) (h.array V π F₀ G))
  have encodes (G π z) : (inQuotient G π (.encode z)).string = h.array V π F₀ G (.encode (π z)) := by
    unfold inQuotient History.override
    simp [IsEncoding, quotient]
  calc (g.draw.ex fun c => (H.voters s).ex fun π => (redraw V blank).pr fun G => (playRound g A c).run (inQuotient G π) = 1)
      = (redraw V blank).ex fun G => (H.voters s).ex fun π =>
          g.success (fun z => h.array V π F₀ G (.encode (π z))) fun x => (A x).run (inQuotient G π) := by
        simp only [Law.pr_eq]
        simp only [Law.ex_comm _ (redraw V blank), Law.ex_comm g.draw (H.voters s)]
        simp [run_playRound, encodes, Game.success, Law.pr_eq]
    _ ≤ v := Law.ex_le_const _ fun G => value (fun π u => h.array V π F₀ G (.encode u)) fun π x => (A x).run (inQuotient G π)

/-- **One trial, any history.** With the real oracle, the player wins with hardly more than the value of the game. -/
theorem ex_playRound_le {predict} (predicts : H.Predicts predict s q ε) (pos : 0 < s) (nonneg : 0 ≤ ε) {V : Finset H.Query}
    (arena : IsArena V q) {h : H.History} {F₀ : Table H.Query} (ready : h.Ready F₀ q Q B) (room : 3 * q ≤ B)
    (cost : ∀ c, (playRound g A c).CostsAtMost Query.size q) (inside : ∀ c, StaysIn (playRound g A c) V)
    (value : g.ValueAtMost (H.voters s) id v) :
    ((h.given V F₀).ex fun F => g.draw.ex fun c => (playRound g A c).run (oracle F)) ≤
      v + (3 * q * ε + 2 * (B / s) ^ 2 + (B + 1) / (Q + 1) ^ 2) :=
  calc ((h.given V F₀).ex fun F => g.draw.ex fun c => (playRound g A c).run (oracle F))
      = g.draw.ex fun c => (h.given V F₀).pr fun F => (playRound g A c).run (oracle F) = 1 := by
        rw [Law.ex_comm]
        simp [run_playRound, Law.pr_eq]
    _ ≤ g.draw.ex fun c => (((H.voters s).bind (h.randomQuotient predict V F₀)).pr fun O => (playRound g A c).run O = 1) +
          (3 * q * ε + 2 * (B / s) ^ 2 + (B + 1) / (Q + 1) ^ 2) :=
        Law.ex_mono _ fun c => (close_to_quotient predicts pos nonneg arena ready room (cost c) (inside c)).pr_le (· = 1)
    _ ≤ _ := by
        rw [Law.ex_add, Law.ex_const]
        exact add_le_add (pr_win_quotient_le value predict h V F₀) le_rfl

/-- Start by asking for the small tables, and run trials of size `q`. Then the history is ready for another one. -/
theorem ready_rehearse {C : Type} {trial : C → H.Alg ℝ} (cost : ∀ c, (trial c).CostsAtMost Query.size q) {F : Table H.Query}
    (proper : F.Proper) (earlier : List C) :
    ((rehearse (H.smallQueries Q q) (fun _ => trial) earlier).run (oracle F)).Ready F q Q
      (Q + earlier.length * (3 * q)) := by
  induction earlier with
  | nil => simpa [rehearse] using History.ready_small (q := q) (Q := Q) proper
  | cons c earlier ih =>
    simpa [rehearse, Nat.succ_mul, Nat.add_assoc] using ih.append ((costsAtMost_weight (cost c)).sum_le _)

/-- **Many trials.** If the error of one trial stays below `δ` for `k` trials, then a table for which the player exceeds the
value by `2 δ` is exponentially unlikely. -/
theorem unlikely_win_of_trials {predict} (predicts : H.Predicts predict s q ε) (pos : 0 < s) (nonneg : 0 ≤ ε)
    (cost : ∀ c, (playRound g A c).CostsAtMost Query.size q) (value : g.ValueAtMost (H.voters s) id v)
    {k t : ℕ} [NeZero k] {δ : ℝ} (margin : 0 < δ) (many : 4 * t ≤ k * δ ^ 2) (room : Q + k * (3 * q) ≤ B)
    (error : 3 * q * ε + 2 * (B / s) ^ 2 + (B + 1) / (Q + 1) ^ 2 ≤ δ) :
    Unlikely (fun F : Table H.Query => v + δ + δ ≤ g.success (fun z => F (.encode z)) fun x => (A x).run (oracle F))
      (1 / 2 ^ t) := by
  obtain ⟨V, arena, inside⟩ := exists_arena _ cost
  have fits {j} (le : j ≤ k) : Q + j * (3 * q) ≤ B := le_trans (by gcongr) room
  have score (F : Table H.Query) : g.success (fun z => F (.encode z)) (fun x => (A x).run (oracle F)) =
      meanScore (H.smallQueries Q q) (fun _ => playRound g A) g.draw k (oracle F) := by
    simp only [meanScore, Law.ex_const, run_playRound, string_oracle, ← Law.pr_eq, Game.success]
  simp only [score]
  refine unlikely_meanScore _ _ g.draw k V margin many (fun _ c O => ?_) ?_
  · rw [run_playRound]
    split_ifs <;> norm_num
  · rintro F₀ proper earlier few _ rfl
    have ready := (ready_rehearse cost proper earlier).mono (fits few.le)
    have one : 3 * q ≤ B := by have := fits (j := 1) (Nat.pos_of_ne_zero (NeZero.ne k)); omega
    exact (ex_playRound_le predicts pos nonneg arena ready one cost inside value).trans (add_le_add le_rfl error)

/-- **Games stay hard.** Take the value of a game under the hashes for queries of size `S ^ 50`, which in our towers have
about `100 log S` bits. For all but a fraction `2 ^ (-S⁴)` of the tables, a given player of cost `S²` exceeds that value by
less than `1 / (8 S)`. -/
theorem unlikely_win (predictable : H.Predictable) : ∀ᶠ S : ℕ in atTop, ∀ (g : Game H.Position (List Bool)) (v : ℝ),
    Fintype.card g.Slot ≤ S → (∀ c i, H.length (g.shown c i) ≤ S) → g.ValueAtMost (H.voters (S ^ 50)) id v →
    ∀ A : (g.Input → Bool) → H.Alg (g.Output → Bool), (∀ x, (A x).CostsAtMost Query.size (S ^ 2)) →
      Unlikely (fun F : Table H.Query => v + 1 / (8 * S) ≤ g.success (fun z => F (.encode z)) fun x => (A x).run (oracle F))
        (1 / 2 ^ S ^ 4) := by
  -- A round costs `2 S²`, and there are `1024 S⁶` rounds. So a history has at most `S⁹` strings besides the small tables.
  have sizes : ∀ᶠ S : ℕ in atTop, 0 < S ∧ (1000 * S ^ 3) ^ 16 ≤ S ^ 50 ∧ 2 * S ^ 2 ≤ 1000 * S ^ 3 ∧
      1024 * S ^ 6 * (3 * (2 * S ^ 2)) ≤ S ^ 9 := by growth
  have errors : ∀ᶠ S : ℕ in atTop, 3 * (2 * (S : ℝ) ^ 2) * (1 / (1000 * S ^ 3)) + 2 * (2 * (S : ℝ) ^ 9 / S ^ 50) ^ 2 +
      (2 * S ^ 9 + 1) / ((S : ℝ) ^ 9 + 1) ^ 2 ≤ 1 / (16 * S) := by growth
  have unbounded : Tendsto (fun S : ℕ => 1000 * S ^ 3) atTop atTop := by growth
  filter_upwards [sizes, errors, unbounded.eventually predictable] with S ⟨pos, fine, small, room⟩ error predictable
    g v slots short value A cheap
  obtain ⟨predict, predicts⟩ := predictable _ fine
  have cost (c) : (playRound g A c).CostsAtMost Query.size (2 * S ^ 2) :=
    ((costsAtMost_askEach Query.size (short c)).bind fun _ => (cheap _).map _).mono
      (by linarith [Nat.mul_le_mul_right S slots])
  have : NeZero (1024 * S ^ 6) := ⟨by positivity⟩
  have unlikely := unlikely_win_of_trials (predicts.mono small) (by positivity) (by positivity) cost value
    (Q := S ^ 9) (B := 2 * S ^ 9) (k := 1024 * S ^ 6) (t := S ^ 4) (δ := 1 / (16 * S)) (by positivity)
    (le_of_eq (by push_cast; field_simp; norm_num)) (by omega) (by simpa using error)
  exact unlikely.mono (fun F _ wins => le_of_eq_of_le (by ring) wins) le_rfl

end Hashing
end OneWayActions
