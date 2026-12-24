import Shared.Cryptography.Ideal.Simulation
import OneQuantumParty.Picture.Tests
import OneQuantumParty.Picture.Influence

/-!
# The picture (Section 2)

> At the points that Eve has not read, Alice has been querying a table `G` of her own. Bob's view is independent of
> Alice and `G`. The oracle is `G` with Bob's answers written over it.

This file defines pictures, and says what it means for a reading by Eve to restore the picture. No protocol is involved.
-/

noncomputable section
namespace OneQuantumParty
open Finset Shared.Quantum Cryptography
variable {X Y B Q : Type}

/-- Bob's view: his memory, and the queries that he has made with their answers. -/
structure View (X Y B : Type) where
  memory : B
  table : PartialTable X Y

/-- The points that Bob has queried. -/
def View.queried [Fintype X] (v : View X Y B) : Finset X := domain v.table

/-- What Eve keeps: the paper's record ξ, with ν and U. The paper moves the value of `G` at a recorded point into an
auxiliary register. Here it stays in `G`, where the record hides it. -/
structure Picture (X Y B Q : Type) where
  record : PartialTable X Y
  views : Law (View X Y B)
  alice : (X → Y) → Ket Q

namespace Picture
variable (ξ : Picture X Y B Q)

/-- The oracle is Alice's table, overwritten with Bob's answers and then with Eve's record. -/
def oracle (v : View X Y B) (G : X → Y) : X → Y := overwrite (overwrite G v.table) ξ.record

/-- The probability that the point `x` belongs to `S v`. The set `S v` will be the paper's D(v) or D⁺(v). -/
def weight (S : View X Y B → Finset X) (x : X) : ℝ := ξ.views.pr (x ∈ S ·)

variable [Fintype X]

/-- The number of points that Eve has read. -/
def spent : ℕ := (domain ξ.record).card

variable [DecidableEq X]

/-- The points that Eve has not read. -/
def unread : Finset X := (domain ξ.record)ᶜ

@[simp] theorem mem_unread {x : X} : x ∈ ξ.unread ↔ ξ.record x = none := by simp [unread]

/-- No unread point has weight above `θ`. -/
def Light (S : View X Y B → Finset X) (θ : ℝ) : Prop := ∀ x ∈ ξ.unread, ξ.weight S x ≤ θ

/-- Each party has made at most `k` queries so far, and Eve at most `T`. -/
structure Valid (k T : ℕ) : Prop where
  degree : DegreeOutside (domain ξ.record) k ξ.alice
  queried : ∀ v ∈ ξ.views.support, v.queried.card ≤ k
  spent : ξ.spent ≤ T

variable [Fintype Y] [Nonempty Y]

/-- The mean, in the ideal state (10.1), of a function of Bob's memory, the oracle and Alice's vector. -/
def ex (f : B → (X → Y) → Ket Q → ℝ) : ℝ :=
  ξ.views.ex fun v => (unif (X → Y)).ex fun G => f v.memory (ξ.oracle v G) (ξ.alice G)

variable [Fintype Q]

/-- The paper's Ψ: the influence of Bob's unread points on Alice's state. -/
def exposure : ℝ := ∑ x ∈ ξ.unread, ξ.weight View.queried x * influence ξ.alice x

/-- Eve's queries so far, plus `1 / q` for each point of Bob's that she has yet to find. Reading a point of weight above
`q` does not increase this on average, which is the content of Lemma 10.3. -/
def cost (q : ℝ) (S : View X Y B → Finset X) : ℝ := (ξ.spent + (∑ x ∈ ξ.unread, ξ.weight S x) / q) * mass ξ.alice

/-- The randomized algorithm `eve` reads the oracle and outputs a new picture, whose record is then written into the
oracle. It stays within the budget `T` and falsifies each point with probability at most `ε`. Up to `error`, no test can
tell the result from the ideal state of a picture that is drawn from `next`. -/
structure Leads (eve : Law (QueryAlg X Y (Picture X Y B Q))) (next : Law (Picture X Y B Q)) (T : ℕ) (ε error : ℝ) :
    Prop where
  queries : ∀ A ∈ eve.support, ∀ H, ξ.spent + (A.asked H).length ≤ (A.run H).spent ∧ (A.run H).spent ≤ T
  sparse : ∀ H x, (eve.pr fun A => overwrite H (A.run H).record x ≠ overwrite H ξ.record x) ≤ ε
  close : ∀ f : Picture X Y B Q → B → (X → Y) → Ket Q → ℝ, (∀ ξ' b H, IsTest (f ξ' b H)) →
    (eve.ex fun A => ξ.ex fun b H => f (A.run H) b (overwrite H (A.run H).record)) ≤
      (next.ex fun ξ' => ξ'.ex (f ξ')) + error

/-- In a picture drawn from `next`, the weights are down to `θ` unless Eve has run out of queries, and on average her
`cost` has not risen. -/
structure Lightens (next : Law (Picture X Y B Q)) (k T : ℕ) (q : ℝ) (S : View X Y B → Finset X) (θ : ℝ) : Prop where
  valid : ∀ ξ' ∈ next.support, ξ'.Valid k T
  light : ∀ ξ' ∈ next.support, ξ'.spent < T → ξ'.Light S θ
  mass_eq : (next.ex fun ξ' => mass ξ'.alice) = mass ξ.alice
  cost_le : (next.ex fun ξ' => ξ'.cost q S) ≤ ξ.cost q S

end Picture
end OneQuantumParty
