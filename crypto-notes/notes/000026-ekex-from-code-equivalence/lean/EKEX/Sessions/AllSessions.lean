import EKEX.Sessions.ModifiedGame
import EKEX.Sessions.OneSession

/-! # From one batch to all sessions

The sessions are switched from real to random keys one at a time. Only those that Eve asks about count. -/

noncomputable section
namespace EKEX.Implementation
open Complexity Function
variable {P : Protocol} (I : Implementation P) {n : ℕ}

def others (S : Finset (Fin n)) (random : Fin n → Key) (plays : Fin n → I.Play) : I.Others n where
  points a := I.point (plays a.1) a.2
  shown Y := I.shownOf S random fun j => I.settle (plays j) (fun l => Y (j, l)) (List.finRange 8)
  wired := by
    refine IsProj.prodMk (.pi fun j => ?_) (.pi fun j => .pi fun test => ?_)
    · simp only [transcript_settle]
      exact I.isProj_transcriptOf _ _ (.const _) (.pi fun l => .apply (j, l))
    · simp only [settle]
      cases Fate.winner (fun l => ((plays j).1 l).verdict) (List.finRange 8) with
      | none => exact .const none
      | some l => exact isProj_some (.ite _ (.const _) (Block.isProj_key.comp (.apply (j, l))))

variable {eve : Strategy (Fin n → I.Transcript) n} {q : ℝ} {asked : Finset (Fin n)} (ordinary : eve.Ordinary q asked)
include ordinary

/-- Switching one more key changes the game by Eve's mean gain from that session. -/
theorem modified_sub_insert {S : Finset (Fin n)} {j : Fin n} (hj : j ∉ S) :
    I.modified eve S - I.modified eve (insert j S) =
      (unif (Fin n → Key)).ex fun random => ((law I.play).iid (Fin n)).ex fun plays =>
        (law I.play).ex ((I.others S random plays).gain eve j) := by
  have redraw (S : Finset (Fin n)) : I.modified eve S =
      (unif (Fin n → Key)).ex fun random => ((law I.play).iid (Fin n)).ex fun plays =>
        (law I.play).ex fun s => (unif Hash).ex fun H => (unif Key).ex fun k =>
          uncurry (eve H) (I.shownOf S (update random j k) fun j' => I.settled H (update plays j s j')) := by
    rw [modified, ex_reprogram j]
    refine Law.ex_congr _ fun random => ?_
    rw [Law.ex_comm, Law.iid, Law.ex_pi_update _ j]
    exact Law.ex_congr _ fun plays => Law.ex_congr _ fun s => Law.ex_comm _ _ _
  simp only [redraw, ← Law.ex_sub]
  refine Law.ex_congr _ fun random => Law.ex_congr _ fun plays => Law.ex_congr _ fun s =>
    Law.ex_congr _ fun H => Law.ex_congr _ fun k => ?_
  let base := I.shownOf S random fun j' => I.settled H (plays j')
  let R := I.settled H s
  have real : (I.shownOf S (update random j k) fun j' => I.settled H (update plays j s j')) =
      (update base.1 j R.transcript, base.2.set j R.bobKey R.bobKey) := by
    refine Prod.ext (funext fun j' => ?_) (funext fun j' => ?_) <;> by_cases h : j' = j <;>
      simp [h, hj, base, R, shownOf, Keys.set]
  have ideal : (I.shownOf (insert j S) (update random j k) fun j' => I.settled H (update plays j s j')) =
      (update base.1 j R.transcript, base.2.set j R.bobKey (R.bobKey.map fun _ => k)) := by
    refine Prod.ext (funext fun j' => ?_) (funext fun j' => funext fun test => ?_)
    · by_cases h : j' = j <;> simp [h, base, R, shownOf]
    · by_cases h : j' = j <;> cases test <;> simp [h, base, R, shownOf, Keys.set]
  have fixed : (I.others S random plays).shown (fun a => H ((I.others S random plays).points a)) = base := by
    simp only [others, base, settled]
  rw [real, ideal, Others.beside, Others.beside, fixed]
  exact ordinary.separable H (update base.1 j R.transcript) base.2 j R.bobKey R.bobKey (R.bobKey.map fun _ => k)

/-- **From one batch to the game.** Suppose that, whatever else is fixed, an accepted batch lets Eve tell its key from a
random one by at most `e` on average. Then each session that she asks about adds about `e` to her advantage. -/
theorem advantage_le {e f : ℝ} (hn : n ≤ 2 ^ 32) (hW : P.runs ≤ 696) (admissible : I.Admissible)
    (fails : (P.batch.pr fun B => ¬P.Accepts B) ≤ f) (hf : f < 1) (he : 0 ≤ e)
    (bound : ∀ C : Setting P (Fin n → I.Transcript) n, (P.onAccepted fun m x => |C.gain eve m x|) ≤ e) :
    I.advantage eve ≤ asked.card * (e / (1 - f)) + q / 2 ^ 237 + 1 / 2 ^ 185 := by
  have switch (S : Finset (Fin n)) :
      |I.modified eve ∅ - I.modified eve S| ≤ S.card * (e / (1 - f) + 1 / 2 ^ 218 + 1 / 2 ^ 256) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      rw [Finset.card_insert_of_notMem hj, Nat.cast_succ, add_one_mul]
      refine (abs_sub_le _ _ _).trans (add_le_add ih ?_)
      rw [I.modified_sub_insert ordinary hj]
      exact Law.abs_ex_le_const _ fun _ => Law.abs_ex_le_const _ fun _ =>
        Others.abs_ex_gain_le _ eve j hn ordinary admissible fails hf he bound
  have unasked : I.modified eve asked = I.modified eve .univ :=
    Law.ex_congr _ fun _ => Law.ex_congr _ fun _ => Law.ex_congr _ fun _ =>
      ordinary.ignores _ _ fun j (hj : j ∈ asked) => by simp [shownOf, hj]
  have few : (asked.card : ℝ) ≤ 2 ^ 32 := by exact_mod_cast (asked.card_le_univ.trans (by simpa using hn) : _ ≤ 2 ^ 32)
  have real := abs_le.1 (I.game_near_modified ordinary hn hW true)
  have random := abs_le.1 (I.game_near_modified ordinary hn hW false)
  have between := abs_le.1 (unasked ▸ switch asked)
  simp only [ite_true, Bool.false_eq_true, ite_false] at real random
  exact abs_le.2 ⟨by linarith [real.1, random.2, between.1], by linarith [real.2, random.1, between.2]⟩

theorem advantage_eq_zero (none : asked = ∅) : I.advantage eve = 0 :=
  abs_eq_zero.2 <| sub_eq_zero.2 <| Law.ex_congr _ fun _ => Law.ex_congr _ fun _ => Law.ex_congr _ fun _ =>
    ordinary.ignores _ _ (by simp [none])

end EKEX.Implementation
