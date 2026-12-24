import TriangleKeys.Definitions.Security
import Shared.Complexity.Math.F2
import Shared.Probability.Basic

/-!
# From many bits to one: the hybrid argument of Corollary 8.11

Anyone can play Bob. So an eavesdropper who is given one of his answers can make up the others, and show them all to a
test that tells his bits from uniform ones. The verdict of the test helps her to guess the bit of the given answer.

She chooses among `t + 1` places for the given answer, the last of which is idle, so that `t = 0` is no exception.
-/

noncomputable section
namespace TriangleKeys.Hybrid
open Finset

variable {α Message Secret Answer : Type} (P : Protocol Message Secret Answer) {t : ℕ}

/-! ## Guessing a bit with the help of a test -/

/-- Guess a bit. Keep the guess if the test accepts it, and change it otherwise. -/
def predict (test : F2 → Law F2) : Law F2 :=
  (unif F2).bind fun guess => (test guess).map fun verdict => if verdict = 1 then guess else guess + 1

theorem pr_predict (test : F2 → Law F2) (key : F2) :
    (predict test).pr (· = key) = 1 / 2 + (test key).pr (· = 1) - (unif F2).ex fun coin => (test coin).pr (· = 1) := by
  have right : ∀ key verdict : F2, (if verdict = 1 then key else key + 1) = key ↔ verdict = 1 := by decide
  have wrong : ∀ key verdict : F2, (if verdict = 1 then key + 1 else key + 1 + 1) = key ↔ ¬verdict = 1 := by decide
  have either (φ : F2 → ℝ) : (unif F2).ex φ = (φ key + φ (key + 1)) / 2 := by
    rw [← ex_unif_comp (law_add_left key), ex_unif_F2, add_zero]
  simp only [predict, Law.pr_bind, Law.pr_map, either, right, wrong, Law.pr_not]
  ring

/-! ## The hybrids -/

/-- Replace the entry number `j`, if there is one. -/
def replace (runs : Fin t → α) (j : ℕ) (run : α) (i : Fin t) : α := if i.val = j then run else runs i

theorem pi_eq_bind_replace (μ ν : ℕ → Law α) (j : ℕ) (same : ∀ i ≠ j, ν i = μ i) :
    (Law.pi fun i : Fin t => ν i) = (ν j).bind fun run => (Law.pi fun i : Fin t => μ i).map (replace · j run) := by
  by_cases inside : j < t
  · have laws : (fun i : Fin t => ν i) = Function.update (fun i : Fin t => μ i) ⟨j, inside⟩ (ν j) :=
      Function.eq_update_iff.2 ⟨rfl, fun i ne => same i (Fin.val_ne_of_ne ne)⟩
    have entries (runs : Fin t → α) (run : α) : replace runs j run = Function.update runs ⟨j, inside⟩ run :=
      Function.eq_update_iff.2 ⟨ite_eq_left rfl, fun i ne => ite_eq_right (Fin.val_ne_of_ne ne)⟩
    simp only [laws, entries, Law.pi_update]
    exact Law.bind_comm ..
  · have ne (i : Fin t) : i.val ≠ j := by omega
    have entries (runs : Fin t → α) (run : α) : replace runs j run = runs := funext fun i => ite_eq_right (ne i)
    simp only [entries, Law.map_id, Law.bind_const, fun i => same _ (ne i)]

open Classical in
/-- Bob's answer, together with his real bit or with a coin. -/
def play (message : Message) (real : Prop) : Law (Answer × F2) :=
  ((P.bob message).prod (unif F2)).map fun (run, coin) => (run.1, if real then run.2 else coin)

/-- Bob answers `t` times, and only the first `j` bits are real. -/
def hybrid (t : ℕ) (message : Message) (j : ℕ) : Law (Fin t → Answer × F2) := Law.pi fun i => play P message (i.val < j)

/-- What the test reads. -/
def view (message : Message) (runs : Fin t → Answer × F2) : (Message × (Fin t → Answer)) × Str t :=
  ((message, fun i => (runs i).1), fun i => (runs i).2)

variable (test : (Message × (Fin t → Answer)) × Str t → Law F2)

/-- The probability that the test accepts the hybrid number `j`. -/
def acceptance (j : ℕ) : ℝ :=
  P.alice.ex fun (message, _) => (hybrid P t message j).ex fun runs => (test (view message runs)).pr (· = 1)

/-- The last hybrid has Bob's bits, and the first has uniform ones. -/
theorem advantageOfMany_eq : P.advantageOfMany t test = |acceptance P test (t + 1) - acceptance P test 0| := by
  have real (message : Message) : hybrid P t message (t + 1) = (P.bob message).iid (Fin t) :=
    congrArg Law.pi (funext fun i => by simp [play, Nat.lt_succ_of_lt i.2])
  have uniform (message : Message) : hybrid P t message 0 =
      (((P.bob message).iid (Fin t)).prod (unif (Str t))).map fun (runs, coins) i => ((runs i).1, coins i) := by
    simp only [hybrid, play, Nat.not_lt_zero, ite_false, Law.pi_map, Law.pi_prod, Law.map_map, unif_fun]
  simp only [acceptance, real, uniform]
  rfl

/-! ## The eavesdropper -/

/-- Eve draws a hybrid, puts the given answer just after its real bits, and lets the test judge a guess at the key. -/
def eve : Message × Answer → Law F2 := fun (message, answer) =>
  (unif (Fin (t + 1))).bind fun j => (hybrid P t message j).bind fun runs =>
    predict fun guess => test (view message (replace runs j (answer, guess)))

/-- For each `j`, her advantage is the difference between two neighboring hybrids. These differences telescope. -/
theorem advantage_eve : P.advantage (eve P test) = (acceptance P test (t + 1) - acceptance P test 0) / (t + 1) := by
  let accepts (message : Message) (runs : Fin t → Answer × F2) := (test (view message runs)).pr (· = 1)
  have neighbors (message : Message) (j : ℕ) :
      ((P.bob message).ex fun run => (hybrid P t message j).ex fun runs =>
        (predict fun guess => test (view message (replace runs j (run.1, guess)))).pr (· = run.2)) =
      1 / 2 + ((hybrid P t message (j + 1)).ex (accepts message) - (hybrid P t message j).ex (accepts message)) := by
    have redraw (k : ℕ) (near : k = j ∨ k = j + 1) :
        hybrid P t message k = (play P message (j < k)).bind fun run => (hybrid P t message j).map (replace · j run) :=
      pi_eq_bind_replace (fun i => play P message (i < j)) (fun i => play P message (i < k)) j fun i ne =>
        congrArg _ (propext (by omega))
    conv_rhs => rw [redraw j (.inl rfl), redraw (j + 1) (.inr rfl)]
    simp [pr_predict, play, accepts, Law.ex_prod, Law.ex_add, Law.ex_sub, Law.ex_comm (unif F2), add_sub_assoc]
  calc P.advantage (eve P test)
    _ = (unif (Fin (t + 1))).ex fun j => acceptance P test (j + 1) - acceptance P test j := by
      simp only [Protocol.advantage, Protocol.session, eve, Law.ex_bind, Law.ex_map, Law.pr_bind,
        Law.ex_comm _ (unif (Fin (t + 1))), neighbors, Law.ex_add, Law.ex_const, add_sub_cancel_left, Law.ex_sub]
      rfl
    _ = _ := by
      rw [ex_unif, ← sum_range fun j => acceptance P test (j + 1) - acceptance P test j, sum_range_sub, Fintype.card_fin,
        Nat.cast_succ]

theorem advantageOfMany_eq_mul : P.advantageOfMany t test = (t + 1) * |P.advantage (eve P test)| := by
  have pos : (0 : ℝ) < t + 1 := by positivity
  rw [advantageOfMany_eq, advantage_eve, abs_div, abs_of_pos pos, mul_div_cancel₀ _ pos.ne']

end TriangleKeys.Hybrid
