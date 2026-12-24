import WalkingOut.Oracle.Eve.Ideal.GivenTheView

/-!
# The real Eve (Section 10.5)

The real Eve reads the messages of a real session and makes her probes to the real oracle. She keeps her view as if she
were in the ideal experiment, and outputs the best guess for that view.
-/

noncomputable section
namespace WalkingOut.Oracle.Ideal.Attack
open Cryptography Forest
variable {W : Forest} {Cn M : Type} [Finite Cn] [Nonempty Cn] (T : Attack W Cn M)

/-- What she sees in a step of epoch `e`: the message of the turn, or the result of her probe. -/
def realStep (sent : List M) (s : View W Cn M) (e : ℕ) : (j : ℕ) → QueryAlg W.Query W.Answer (Result W M)
  | 0 => .ret (.output (sent[e]?.getD T.init))
  | _ + 1 => probe M (T.cutOff (e + 1)) (T.heavyItem s e)

/-- Her view before step `j` of epoch `e`. -/
def realView (sent : List M) : (e j : ℕ) → QueryAlg W.Query W.Answer (View W Cn M)
  | 0, 0 => .ret T.start
  | e + 1, 0 => realView sent e (T.probes e + 1)
  | e, j + 1 => (realView sent e j).bind fun s => (T.realStep sent s e j).map (T.observe s e j)

/-- **The real Eve,** on the messages `sent`. -/
def eve (sent : List M) : QueryAlg W.Query W.Answer M := (T.realView sent T.count 0).map View.bestGuess

/-- She makes no more queries than the ideal experiment has. -/
theorem atMost_eve (n : ℕ) (sent : List M) : (T.eve sent).AtMost (T.totalQueries n) := by
  suffices ∀ e j, (T.realView sent e j).AtMost (T.spent n e j) from (this T.count 0).map _
  refine T.along_steps (by simp [realView]) (fun e ih => by rwa [realView, spent_epoch]) fun e j ih => ?_
  rw [realView, spent_step]
  refine ih.bind fun s => .map ?_ _
  cases j
  exacts [QueryAlg.atMost_ret _, atMost_probe ..]

/-- If every stage has cut-off at most `θ`, then so have all her queries. -/
theorem within_eve {θ : ℕ} (largest : ∀ e, T.cutOff e ≤ θ) (sent : List M) : (T.eve sent).Within (CutOff θ) := by
  suffices ∀ e j, (T.realView sent e j).Within (CutOff θ) from (this T.count 0).map _
  refine T.along_steps (by simp [realView]) (fun e ih => by rwa [realView]) fun e j ih => ?_
  rw [realView]
  refine ih.bind fun s => .map ?_ _
  cases j
  exacts [trivial, (within_probe ..).mono fun _ low => low.mono (largest _)]

end WalkingOut.Oracle.Ideal.Attack
