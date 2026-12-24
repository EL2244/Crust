import CollisionNP.Definitions

/-! # Finding hash collisions is not NP-hard unless the polynomial hierarchy collapses: the statements -/

noncomputable section

namespace CollisionNP

open Complexity PromiseProblem

/-- NP is contained in coAM, and the polynomial hierarchy collapses to its second level. -/
def Collapse : Prop := NP ⊆ co AM ∧ PH = SigmaP 2

/-- **The title.** If finding collisions is NP-hard, even under randomized and fully adaptive reductions, then the polynomial
hierarchy collapses. -/
def CollisionsNotNPHard : Prop := (∀ L ∈ NP, BlackBoxReduces (ofSet L) IsCollisionFinder) → Collapse

/-- **The abstract.** If even one family of hash functions has a black-box reduction from satisfiability to finding its
collisions, then the polynomial hierarchy collapses. -/
def HashingFromSATCollapses : Prop :=
  ∀ (K : Type) [Coded K] (H : HashFamily K), BlackBoxReduces (ofSet SAT) H.BrokenBy → Collapse

/-- **Theorem 1.2.** A promise problem that a randomized polynomial-time algorithm with adaptive access to Sam decides with
bounded error is in AM ∩ coAM. -/
def MainTheorem : Prop :=
  ∀ (α : Type) [Coded α] (L : PromiseProblem α) (R : Reduction α Query Answer) (δ : ℝ),
    δ < 1 / 2 → Decides (R.verdictFresh Sam) L δ → InAMAndCoAM L

/-- The barrier for a class of attackers: whatever has a black-box reduction to them is in AM ∩ coAM, and so it is not
NP-hard unless the hierarchy collapses. -/
def Barrier {Q A : Type} [Coded Q] [Coded A] (IsAttacker : (Q → A) → Prop) : Prop :=
  ∀ (α : Type) [Coded α] (L : PromiseProblem α), BlackBoxReduces L IsAttacker → InAMAndCoAM L ∧ (L.NPHard → Collapse)

/-- **Corollary 1.3.** -/
def CollisionFinderBarrier : Prop := Barrier IsCollisionFinder

/-- **Corollary 11.2**, for multicollision finders. -/
def MulticollisionFinderBarrier : Prop := Barrier IsMulticollisionFinder

/-- **Corollary 11.2**, for collision samplers. -/
def CollisionSamplerBarrier : Prop := Barrier IsCollisionSampler

/-- The barrier holds for the collision resistance of any one family. -/
def HashFamilyBarrier : Prop := ∀ (K : Type) [Coded K] (H : HashFamily K), Barrier H.BrokenBy

/-- It holds for resistance to `c`-fold collisions, if `c` is polynomial and the family compresses by `log c` bits. -/
def MulticollisionFamilyBarrier : Prop :=
  ∀ (K : Type) [Coded K] (H : HashFamily K) (c : K → ℕ), PolyTime c →
    (∀ k, 2 ≤ c k ∧ c k * 2 ^ H.outputs k ≤ 2 ^ H.inputs k) →
    Barrier fun O : K → Answer => ∀ k, IsCollision (H.hash k) (c k) (O k)

/-- It holds for the distributional collision resistance of any family, compressing or not. The attackers come within
`2 ^ -t` of a random collision, for any `t`, and use `r` random bits, for any large enough `r`. The reduction may choose these
bits. -/
def DistributionalFamilyBarrier : Prop :=
  ∀ (K : Type) [Coded K] (H : Family K) (t r : K → ℕ), (∀ k, 8 * (codeLength k + 2 * H.inputs k + t k) + 8 ≤ r k) →
    Barrier fun O : (Σ k, Str (r k)) → Answer => ∀ k, SamplesCollisions (H.hash k) (1 / 2 ^ t k) fun ξ => O ⟨k, ξ⟩

/-- It also holds if the attacker draws fresh bits that the reduction does not see. -/
def FreshCollisionsBarrier : Prop :=
  ∀ (K : Type) [Coded K] (H : Family K) (α : Type) [Coded α] (L : PromiseProblem α) (R : Reduction α K Answer) (δ : ℝ),
    δ < 1 / 2 → Decides (R.verdictFresh fun k => randomCollision (H.hash k)) L δ → InAMAndCoAM L ∧ (L.NPHard → Collapse)

/-- **The end of Section 11.** No search problem in PWPP is NP-hard under randomized Turing reductions unless the hierarchy
collapses. A reduction to a search problem has to work with every function that solves it. -/
def PWPPBarrier : Prop :=
  ∀ Solution, InPWPP Solution → Barrier fun O : List Bool → List Bool => ∀ x, Solution x (O x)

end CollisionNP
