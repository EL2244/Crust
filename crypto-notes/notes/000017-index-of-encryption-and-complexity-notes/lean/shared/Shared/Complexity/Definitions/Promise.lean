import Mathlib
import Shared.Complexity.Definitions.Classes

/-!
# Promise problems and randomized classes

A randomized algorithm is a deterministic one that is also given a string of polynomially many fair coins.
-/

noncomputable section

namespace Complexity

/-- The probability that a uniformly random string of `m` bits has the property `E`. -/
def coinProb (m : ℕ) (E : List Bool → Prop) : ℝ := (Nat.card {r : Fin m → Bool // E (List.ofFn r)} : ℝ) / 2 ^ m

/-- A promise problem. Nothing is asked about an instance that is in neither set. -/
structure PromiseProblem (α : Type) where
  (yes no : Set α)
  disjoint : ∀ a ∈ yes, a ∉ no

namespace PromiseProblem

variable {α β : Type}

/-- The problem of deciding membership in `A`, with no promise. -/
def ofSet (A : Set α) : PromiseProblem α := ⟨A, Aᶜ, fun _ h h' => h' h⟩

/-- The problem with the two answers exchanged. -/
def compl (A : PromiseProblem α) : PromiseProblem α := ⟨A.no, A.yes, fun a h h' => A.disjoint a h' h⟩

/-- `f` gives the right answer whenever the promise holds. -/
def SolvedBy (A : PromiseProblem α) (f : α → Bool) : Prop := (∀ a ∈ A.yes, f a = true) ∧ ∀ a ∈ A.no, f a = false

variable [Coded α] [Coded β]

/-- Promise-P. -/
def InP (A : PromiseProblem α) : Prop := ∃ f : α → Bool, PolyTime f ∧ A.SolvedBy f

/-- Promise-NP. -/
def InNP (A : PromiseProblem α) : Prop := ∃ (V : Set (α × List Bool)) (c : ℕ), PolyDecidable V ∧
  (∀ a ∈ A.yes, ∃ w, w.length ≤ poly c (codeLength a) ∧ (a, w) ∈ V) ∧ ∀ a ∈ A.no, ∀ w, (a, w) ∉ V

/-- Promise-RP, with acceptance probability at least `1 / 2`. -/
def InRP (A : PromiseProblem α) : Prop := ∃ (V : Set (α × List Bool)) (c : ℕ), PolyDecidable V ∧
  (∀ a ∈ A.yes, 1 / 2 ≤ coinProb (poly c (codeLength a)) fun r => (a, r) ∈ V) ∧ ∀ a ∈ A.no, ∀ r, (a, r) ∉ V

/-- Promise-BPP. -/
def InBPP (A : PromiseProblem α) : Prop := ∃ (V : Set (α × List Bool)) (c : ℕ), PolyDecidable V ∧
  let accept (a : α) := coinProb (poly c (codeLength a)) fun r => (a, r) ∈ V
  (∀ a ∈ A.yes, 2 / 3 ≤ accept a) ∧ ∀ a ∈ A.no, accept a ≤ 1 / 3

/-- Promise-MA: Merlin sends `w`, and then Arthur tosses the coins `r`. -/
def InMA (A : PromiseProblem α) : Prop := ∃ (V : Set (α × List Bool × List Bool)) (c : ℕ), PolyDecidable V ∧
  let accept (a : α) (w : List Bool) := coinProb (poly c (codeLength a)) fun r => (a, w, r) ∈ V
  (∀ a ∈ A.yes, ∃ w, w.length ≤ poly c (codeLength a) ∧ 2 / 3 ≤ accept a w) ∧ ∀ a ∈ A.no, ∀ w, accept a w ≤ 1 / 3

/-- Promise-AM: Arthur tosses the coins `r` in public, and then Merlin sends `w`. -/
def InAM (A : PromiseProblem α) : Prop := ∃ (V : Set (α × List Bool × List Bool)) (c : ℕ), PolyDecidable V ∧
  let accept (a : α) := coinProb (poly c (codeLength a)) fun r => ∃ w, w.length ≤ poly c (codeLength a) ∧ (a, r, w) ∈ V
  (∀ a ∈ A.yes, 2 / 3 ≤ accept a) ∧ ∀ a ∈ A.no, accept a ≤ 1 / 3

/-- A many-one reduction in polynomial time. -/
def ReducesTo (A : PromiseProblem α) (B : PromiseProblem β) : Prop :=
  ∃ f : α → β, PolyTime f ∧ (∀ a ∈ A.yes, f a ∈ B.yes) ∧ ∀ a ∈ A.no, f a ∈ B.no

/-- A randomized many-one reduction in polynomial time that keeps the answer yes with probability at least `p a`, and
the answer no with probability at least `q a`. It carries a randomized algorithm for `B` over to `A` when `p` and `q` are
easy to compute from the size and `p + q` exceeds 1 by an inverse polynomial. For `p = q = 1 / 2` it says nothing. -/
def RandomlyReducesWith (p q : α → ℝ) (A : PromiseProblem α) (B : PromiseProblem β) : Prop :=
  ∃ (f : α × List Bool → β) (c : ℕ), PolyTime f ∧
    (∀ a ∈ A.yes, p a ≤ coinProb (poly c (codeLength a)) fun r => f (a, r) ∈ B.yes) ∧
    ∀ a ∈ A.no, q a ≤ coinProb (poly c (codeLength a)) fun r => f (a, r) ∈ B.no

/-- A randomized reduction with error at most `1 / 3` on each side. -/
def RandomlyReducesTo (A : PromiseProblem α) (B : PromiseProblem β) : Prop :=
  RandomlyReducesWith (fun _ => 2 / 3) (fun _ => 2 / 3) A B

/-- Every language in NP reduces to `A`. -/
def NPHard (A : PromiseProblem α) : Prop := ∀ L ∈ NP, (ofSet L).ReducesTo A

/-- Every language in NP has a randomized reduction to `A`. -/
def RandomlyNPHard (A : PromiseProblem α) : Prop := ∀ L ∈ NP, (ofSet L).RandomlyReducesTo A

end PromiseProblem

def RP : Set Lang := {L | (PromiseProblem.ofSet L).InRP}
def BPP : Set Lang := {L | (PromiseProblem.ofSet L).InBPP}
def MA : Set Lang := {L | (PromiseProblem.ofSet L).InMA}
def AM : Set Lang := {L | (PromiseProblem.ofSet L).InAM}

end Complexity
