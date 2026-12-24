import TractableCSP.TaylorAlgebras
import TractableCSP.Votes
import TractableCSP.UnaryPolymorphism
import TractableCSP.AffineCase
import TractableCSP.Induction.Retraction

/-!
# The induction (Section 5.3)

From a stable family to a solution. One step of the induction removes a largest algebra A from the domains, and the level
drops by a constant. The step rests on four propositions, each of which has a file of its own.

    three_cases                                                                   TaylorAlgebras.lean
      A has a proper absorbing subalgebra, or a subdirectly complete quotient:
        shrinks_of_absorbing, shrinks_of_complete: votes remove the domain A      Votes.lean
      A has a p-affine quotient S. Is every term that is invertible on S invertible on all the domains?
        no,  smaller_instance: a unary polymorphism shrinks a domain              UnaryPolymorphism.lean
        yes, affine_case: there is a solution                                     AffineCase.lean, PGroups.lean

Shrinking a domain by a unary polymorphism does not lower the level, so it can be repeated as often as necessary. This is
expressed by taking a minimal counterexample.
-/

noncomputable section
namespace TractableCSP
open Finset

/-- A counterexample: its domains are Taylor algebras of a height below h, and it has a stable family of level k, but no
solution. -/
structure Counterexample {ℓ r : ℕ} {V : Type} {A : V → Type} [∀ v, Alg ℓ (A v)] (d h k : ℕ) (I : Multisorted r A) :
    Prop where
  taylor : ∀ v, TaylorAlg (A v)
  small : ∀ v, Nat.card (A v) ≤ d
  low : height d A < h
  family : ∃ Z, StableFor d k I Z
  unsolvable : ¬ I.Solvable

/-- The claim of the induction: below the height h, the level k is enough. -/
def LevelSuffices (ℓ d r h k : ℕ) : Prop :=
  ∀ (V : Type) [Finite V] (A : V → Type) [∀ v, Alg ℓ (A v)] [∀ v, Finite (A v)] (I : Multisorted r A),
    ¬ Counterexample d h k I

variable {ℓ d r h k : ℕ} {V : Type} [Fintype V] {A : V → Type} [∀ v, Alg ℓ (A v)] {I : Multisorted r A}

/-- A counterexample in which the total size of the domains is minimal. -/
structure MinimalCounterexample (d h k : ℕ) (I : Multisorted r A) : Prop extends Counterexample d h k I where
  minimal : ∀ (B : V → Type) [∀ v, Alg ℓ (B v)] [∀ v, Finite (B v)] (J : Multisorted r B),
    ∑ v, Nat.card (B v) < ∑ v, Nat.card (A v) → ¬ Counterexample d h k J

namespace MinimalCounterexample
variable [∀ v, Finite (A v)]

/-- No domain can shrink, if the level is kept and no solution is gained. -/
theorem not_smaller (counter : MinimalCounterexample d h k I) {B : V → Type} [∀ v, Alg ℓ (B v)] [∀ v, Finite (B v)]
    (J : Multisorted r B) (taylor : ∀ v, TaylorAlg (B v)) (earlier : ∀ v, NoLater (B v) (A v))
    (family : ∃ Z, StableFor d k J Z) (sound : J.Solvable → I.Solvable) (v : V) : ¬ Nat.card (B v) < Nat.card (A v) :=
  fun smaller => counter.minimal B J (sum_lt_sum (fun v _ => (earlier v).card_le) ⟨v, mem_univ v, smaller⟩)
    ⟨taylor, fun v => (earlier v).card_le.trans (counter.small v), (height_le earlier).trans_lt counter.low, family,
      mt sound counter.unsolvable⟩

/-- **Step 1: there is a subdirect stable family.** -/
theorem subdirect_family (counter : MinimalCounterexample d h k I) (level : 1 ≤ k) :
    ∃ Z, StableFor d k I Z ∧ Subdirect Z := by
  obtain ⟨Z, family, closed⟩ := counter.family.choose_spec.exists_closed
  -- The restriction to the subalgebras Z_v is again a counterexample, so by minimality Z_v = A_v.
  let values (v : V) : Subalg (A v) := .of {a | ∃ z ∈ Z {v}, z v = a} fun a occurs => by
    choose z mem value using occurs
    exact ⟨w z, closed _ z mem, by simp [value]⟩
  refine ⟨Z, family, closed, fun v a => ?_⟩
  by_contra missing
  exact counter.not_smaller (I.restrict values) (fun v => (counter.taylor v).subalg _) (fun v => (values v).noLater)
    (family.restrict level fun v z mem => ⟨z, mem, rfl⟩) .of_restrict v (Finite.card_subtype_lt missing)

/-- **Step 2: every unary polymorphism is injective.** -/
theorem unary_injective (counter : MinimalCounterexample d h k I) {f : ∀ v, A v → A v} (preserved : I.PreservedBy f)
    (v : V) : Function.Injective (f v) := by
  obtain ⟨Z, family⟩ := counter.family
  -- The image of the instance under e = f^(d!) is again a counterexample, so by minimality e is the identity.
  let e (v : V) : Retraction (A v) := ⟨(f v)^[d.factorial], iterate_factorial_idem (counter.small v) (f v)⟩
  have preserved : I.PreservedBy fun v => (e v).map := preserved.iterate _
  have identity (a : A v) : (f v)^[d.factorial] a = a := by
    by_contra moved
    exact counter.not_smaller (I.retract preserved) (fun v => (e v).taylor (counter.taylor v)) (fun v => (e v).noLater)
      ⟨_, family.retract preserved⟩ (fun ⟨_, solves⟩ => ⟨_, solves⟩) v (Finite.card_subtype_lt moved)
  intro a b same
  rw [← identity a, iterate_factorial_eq, same, ← iterate_factorial_eq, identity b]

/-- **Step 3: there is a solution,** if the level k, which is N lower, is enough without the largest algebra. -/
theorem solvable (counter : MinimalCounterexample d (h + 1) (k + voteArity d ℓ) I) (ih : LevelSuffices ℓ d r h k)
    (arity : 2 ≤ r) (level : groupLevel d r + h * voteArity d ℓ ≤ k) : I.Solvable := by
  have r_le_K : r ≤ groupLevel d r := Nat.le_mul_of_pos_right r (by positivity)
  have three_d_le_N : 3 * d ≤ voteArity d ℓ := le_max_right _ _
  obtain ⟨Z, family, subdirect⟩ := counter.subdirect_family (by omega)
  by_cases singletons : ∀ v, Subsingleton (A v)
  · exact family.solvable_of_subsingleton (by omega)
  -- Let A top be a largest domain.
  obtain ⟨top, _, largest⟩ : ∃ top, Nontrivial (A top) ∧ ∀ v, Nat.card (A v) ≤ Nat.card (A top) := by
    simp only [not_forall, not_subsingleton_iff_nontrivial, ← Finite.one_lt_card_iff_nontrivial] at singletons ⊢
    obtain ⟨v, two⟩ := singletons
    obtain ⟨top, -, largest⟩ := exists_max_image univ (fun v => Nat.card (A v)) ⟨v, mem_univ v⟩
    exact ⟨top, two.trans_le (largest v (mem_univ v)), fun v => largest v (mem_univ v)⟩
  have lower {V' : Type} (σ : V' → V) C proper :=
    (height_lt largest (counter.small top) σ C proper).trans_le (Nat.le_of_lt_succ counter.low)
  have h_pos : 0 < h := Nat.zero_lt_of_lt (lower Empty.elim nofun nofun)
  have N_le : voteArity d ℓ ≤ h * voteArity d ℓ := Nat.le_mul_of_pos_left _ h_pos
  have two_le := family.stable.two_le
  -- The induction hypothesis solves the instances whose domains are subalgebras of ours and differ from A top.
  have solve {V' : Type} [Finite V'] (σ : V' → V) (C : ∀ u, Subalg (A (σ u))) (J : Multisorted r fun u => C u)
      (proper : ∀ u, HasQuotient (A (σ u)) (A top) → C u ≠ ⊤) (family : ∃ Z, StableFor d k J Z) :
      J.Solvable :=
    by_contra fun unsolvable => ih V' _ J ⟨fun u => (counter.taylor _).subalg _,
      fun u => (C u).noLater.card_le.trans (counter.small _), lower σ C proper, family, unsolvable⟩
  have vote {P : V → Prop} (applies : ∀ v, HasQuotient (A v) (A top) → P v) : Shrinks d k Z P → I.Solvable :=
    fun ⟨C, proper, Z', stable, sub, within⟩ => .of_restrict <| solve id C (I.restrict C) (fun v h => proper v (applies v h))
      ((family.subfamily stable sub).restrict (by omega) fun v => within v (mem_univ v))
  obtain ⟨X, _, t, few, absorbing⟩ | ⟨S, _, _, _, quotient, complete | ⟨_, p, small_prime, affine⟩⟩ :=
    three_cases (A top) (counter.taylor top) (counter.small top)
  · -- (a) An absorbing subalgebra.
    exact vote (fun v copy => copy.hasAbsorbing absorbing) (shrinks_of_absorbing family.stable subdirect (by omega) t few)
  · -- (b) A subdirectly complete quotient.
    have := quotient.card_le.trans (counter.small top)
    exact vote (fun v copy => copy.trans quotient)
      (shrinks_of_complete family.stable subdirect (by omega) complete (by omega))
  · -- (c) A p-affine quotient S.
    refine affine_case arity counter.small affine small_prime (fun u => ?_) (family.lower (by omega))
    -- If a term were invertible on S but not on a domain, then Maróti's instance would contradict Step 2.
    by_contra fails
    obtain ⟨C, proper, family', collapses⟩ := smaller_instance (k := k) (family.lower (by omega)) subdirect (by omega) fails
    obtain ⟨f, preserved, not_injective⟩ :=
      collapses (solve Sigma.fst C _ (fun e copy => proper e (copy.trans quotient)) family')
    exact not_injective (counter.unary_injective preserved u)

end MinimalCounterexample

/-- Each algebra in the list raises the level by N. -/
theorem levelSuffices (arity : 2 ≤ r) (h : ℕ) : LevelSuffices ℓ d r h (groupLevel d r + h * voteArity d ℓ) := by
  induction h with
  | zero => exact fun _ _ _ _ _ _ counter => Nat.not_lt_zero _ counter.low
  | succ h ih =>
    rw [add_one_mul, ← add_assoc]
    intro V _ A _ _ I counter
    have := Fintype.ofFinite V
    induction total : ∑ v, Nat.card (A v) using Nat.strong_induction_on generalizing A with | _ n smaller
    exact counter.unsolvable <| MinimalCounterexample.solvable
      ⟨counter, fun B _ _ J lt counter => smaller _ (total ▸ lt) B J counter rfl⟩ ih arity le_rfl

/-- The paper's K + M N. -/
def levelFor (ℓ d r : ℕ) : ℕ := groupLevel d r + listLength d ℓ * voteArity d ℓ

/-- **Theorem 5.2.** An instance whose domains are Taylor algebras has a solution if it has a stable family of the level
K + M N. -/
theorem multisorted_theorem [∀ v, Finite (A v)] (arity : 2 ≤ r) (taylor : ∀ v, TaylorAlg (A v))
    (small : ∀ v, Nat.card (A v) ≤ d) {Z : Family A} (family : StableFor d (levelFor ℓ d r) I Z) : I.Solvable :=
  by_contra fun unsolvable => levelSuffices arity (listLength d ℓ) V A I
    ⟨taylor, small, height_lt_listLength (Nat.zero_lt_of_lt family.stable.two_le), ⟨Z, family⟩, unsolvable⟩

end TractableCSP
