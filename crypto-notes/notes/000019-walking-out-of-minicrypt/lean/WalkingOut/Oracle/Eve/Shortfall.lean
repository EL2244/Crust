import WalkingOut.Oracle.Eve.Turns

/-!
# How far an eavesdropper falls short of Alice (Section 10.5)

Eve should have Bob's key almost as often as Alice has it. The difference of the two probabilities is the mean of a
score that takes few queries, as the advice lemma needs.
-/

noncomputable section
namespace WalkingOut.Oracle.Turns
open Cryptography
open scoped Classical
variable {W : Forest} {Cn M : Type} (T : Turns W Cn M) (E : List M → QueryAlg W.Query W.Answer M)

/-- The paper's score `f = 1(k_A = k_B) - 1(g = k_B)`, where `g` is the guess of `E`, for the coins `c` and the oracle
`O`. -/
def score (c : Bool → Cn) (O : W.Query → W.Answer) : ℝ :=
  let session := T.play O c T.count
  (if session.2 false = session.2 true then 1 else 0) - if (E session.1).run O = session.2 true then 1 else 0

theorem abs_score_le (c : Bool → Cn) (O : W.Query → W.Answer) : |T.score E c O| ≤ 1 := by
  simp only [score]
  split_ifs <;> norm_num

variable {T E} in
theorem hasQueries_score {n N : ℕ} (parties : T.AtMost n) (eve : ∀ sent, (E sent).AtMost N) (c : Bool → Cn) :
    HasQueries (T.score E c) (T.count * n + N) :=
  (T.hasQueries_play parties c T.count).bind fun session => (eve session.1).hasQueries.map fun guess =>
    (if session.2 false = session.2 true then 1 else 0) - if guess = session.2 true then (1 : ℝ) else 0

variable [Finite Cn] [Nonempty Cn]

/-- The mean score over the parties' coins. -/
def shortfall (O : W.Query → W.Answer) : ℝ := (unif (Bool → Cn)).ex (T.score E · O)

theorem shortfall_eq (O : W.Query → W.Answer) : T.shortfall E O =
    ((unif (Bool → Cn)).pr fun c => (T.play O c T.count).2 false = (T.play O c T.count).2 true) -
      (unif (Bool → Cn)).pr fun c => (E (T.play O c T.count).1).run O = (T.play O c T.count).2 true :=
  Law.ex_sub ..

end WalkingOut.Oracle.Turns
