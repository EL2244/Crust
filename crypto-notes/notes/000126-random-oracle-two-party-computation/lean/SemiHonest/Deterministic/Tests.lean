import SemiHonest.Background.Cheap
import SemiHonest.Background.Conversation

/-!
# Runs and tests

An onlooker sees the messages of a protocol and can query its oracle. This file says what such an onlooker's *tests* are
(Definition 8.5), and lists the only facts about a secure protocol that the rehearsal will use (`Rehearsable`).
-/

noncomputable section
namespace SemiHonest.Deterministic

variable {Z V M X Y O : Type}

/-- A run is a transcript together with the whole oracle. -/
abbrev Run (Z V M : Type) := List M × (Z → V)

/-- **Definition 8.5.** `g` is the acceptance probability of a randomized algorithm that reads the first `t` messages and asks
at most `s` queries. -/
def Test (t s : ℕ) (g : Run Z V M → ℝ) : Prop :=
  ∃ g₀ : List M → (Z → V) → ℝ, (∀ h, CheapTest s (g₀ h)) ∧ ∀ ω, g ω = g₀ (ω.1.take t) ω.2

/-- The party `i` has the same input in the two cells of the table. -/
def SameInput : Bool → X × Y → X × Y → Prop
  | false, e, e' => e.1 = e'.1
  | true, e, e' => e.2 = e'.2

/-- Two cells that the party `i` must not tell apart. -/
structure Adjacent (dom : Set (X × Y)) (f : X → Y → O) (i : Bool) (e e' : X × Y) : Prop where
  left : e ∈ dom
  right : e' ∈ dom
  input : SameInput i e e'
  value : f e.1 e.2 = f e'.1 e'.2

/-- The runs in which Alice takes her input from a cell drawn from `u`, and Bob takes his from one drawn from `v`. -/
def onCells (P : X → Y → Law (Run Z V M)) (u v : Law (X × Y)) : Law (Run Z V M) :=
  u.bind fun e => v.bind fun e' => P e.1 e'.2

/-- The runs in which the party `i` has its input from the cell `e`, and the other party has a random one. -/
def given (P : X → Y → Law (Run Z V M)) (ρ : Law (X × Y)) : Bool → X × Y → Law (Run Z V M)
  | false, e => onCells P (.pure e) ρ
  | true, e => onCells P ρ (.pure e)

/-- What the rehearsal needs to know about the runs `P x y` of a protocol for `f` with `R` messages. Messages are numbered from
0. The learner asks `Q` queries, and `s` may be much larger. -/
structure Rehearsable (P : X → Y → Law (Run Z V M)) (dom : Set (X × Y)) (f : X → Y → O) (R Q s : ℕ) (η : ℝ) : Prop where
  /-- The oracle does not depend on the inputs. -/
  oracle_first : ∀ x y x' y', (P x y).map Prod.snd = (P x' y').map Prod.snd
  /-- Bob's input does not matter before he speaks. -/
  alice_first : ∀ x y y', ((P x y).map fun ω => (ω.1.take 1, ω.2)) = (P x y').map fun ω => (ω.1.take 1, ω.2)
  /-- **Lemma 8.8.** On a cheap event `A`, that the messages so far are plausible for the receiver's input, adjacent inputs of
  the sender look alike against a random receiver, even after the receiver's reply. -/
  change_input : ∀ ρ, ∀ t < R, ∀ e e', Adjacent dom f (!speaker t) e e' →
    ∃ A, Test t Q A ∧ (∀ ω, A ω = 0 ∨ A ω = 1) ∧ ((given P ρ (!speaker t) e).ex fun ω => 1 - A ω) ≤ η ∧
      ∀ h, Test (t + 2) s h →
        |((given P ρ (speaker t) e).ex fun ω => A ω * h ω) - (given P ρ (speaker t) e').ex fun ω => A ω * h ω| ≤ η
  /-- **Correctness and Lemma 8.7.** If neither input of a cell can be told from a random one, then the value of `f` there is
  the usual output on random inputs. -/
  must_reveal : ∀ ρ, ∃ usual : Law O, ∀ e ∈ dom, ∀ d : Bool → ℝ,
    (∀ i h, Test R Q h → |(onCells P ρ ρ).ex h - (given P ρ i e).ex h| ≤ d i) →
      usual.pr (· ≠ f e.1 e.2) ≤ 2 * d false + d true + 1 / 20

end SemiHonest.Deterministic
