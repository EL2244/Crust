import TractableCSP.RankLogic.Codes
import TractableCSP.RankLogic.System
import TractableCSP.RankLogic.Isomorphisms

/-!
# The algorithm in fixed-point logic with rank operators (Corollary 11.2)

A growing relation records the assignments that have been deleted. The linear systems are first-order definable from the
instance and this relation, and their solvability modulo p is a comparison of two ranks.

The paper has a relation for each list of values. Our logic has no simultaneous fixed points, so the values are written into
the tuples (`RankLogic/Codes.lean`). An unknown then has many copies. They need not be made equal, since repeating a column
does not change whether a system is solvable.
-/

noncomputable section
namespace TractableCSP
open Finset Function

variable {D : Type} [Fintype D] {k d : ℕ} {Γ : ConstraintLanguage D}

namespace RankLogic

/-- **The test is definable,** if the family Z is. -/
theorem definable_test {σ : Vocabulary} {p : ℕ} (prime : p.Prime)
    {Z : ∀ (V : Type) [Fintype V], σ.Structure V → Set (Partial V D)}
    (family : Definable fun V _ _ M y => decode k D y ∈ Z V M) :
    Definable fun V _ _ M z => Nontrivial V → Extendable (ZMod p) k (Z V M) (decode k D z) := by
  -- An unknown is named by a sign and a code, and an equation by its kind, a code and a variable.
  let tuple {V : Type} [Fintype V] (y : Fin (width k D) → V) : Small k V D := ⟨decode k D y, card_vars_decode y⟩
  let place {V : Type} [Fintype V] (x : Option (Fin (width k D)) → V) := (tuple fun i => x (some i), x none)
  refine (Definable.solvable prime
    (fun V _ _ M z e u => Occurs k (Z V M) (decode k D z) (Prod.map id place e) (Prod.map id tuple u))
    (fun V _ _ M z e => IsOne k (decode k D z) (Prod.map id place e)) ?left ?right).congr ?same
  case left =>
    intro kind sign
    cases kind <;> simp only [Occurs, Prod.map, id, place, tuple]
    first_order [definable_equal .., definable_assign .., definable_value .., definable_sameVars .., definable_fewer _,
      family.rename _]
  case right =>
    intro kind
    simp only [IsOne, Prod.map, id, place, tuple]
    first_order [definable_equal ..]
  case same =>
    refine fun V _ _ M z => forall_congr' fun _ => ?_
    have tuples : Surjective (tuple (V := V)) := fun y => (exists_code y.2).imp fun _ => Subtype.ext
    have places : Surjective (place (V := V)) := fun (y, v) =>
      (tuples y).elim fun x code => ⟨(Option.elim · v x), Prod.ext code rfl⟩
    rw [extendable_iff_solvableMod _ (card_vars_decode z)]
    exact solvableMod_repeat prime (surjective_id.prodMap places) (surjective_id.prodMap tuples) _ _

variable {V : Type} [Fintype V]

/-- The partial solutions of the instance M that have no code in the relation `deleted`. -/
def remaining (M : Γ.vocabulary.Structure V) (deleted : Set (Fin (width k D) → V)) : Set (Partial V D) :=
  {y | (#(vars y) ≤ k ∧ ∀ i x, M.RelMap (.mk i) x → ∀ t, (∀ j, y (x j) = some (t j)) → t ∈ Γ.rel i) ∧
    ∀ x ∈ deleted, ¬ decode k D x = y}

/-- They are definable if the instance and that relation are. -/
theorem definable_remaining {σ : Vocabulary} {I : ∀ V, σ.Structure V → Γ.vocabulary.Structure V}
    {deleted : ∀ (V : Type) [Fintype V] [DecidableEq V], σ.Structure V → Set (Fin (width k D) → V)}
    (constraints : ∀ i, Definable fun V _ _ M x => (I V M).RelMap (.mk i) x)
    (relation : Definable fun V _ _ M x => x ∈ deleted V M) :
    Definable fun V _ _ M y => decode k D y ∈ remaining (I V M) (deleted V M) := by
  simp only [remaining, Set.mem_ofPred_eq, card_vars_decode]
  first_order [(constraints _).rename _, relation.rename _, definable_value .., definable_equal ..]

variable [DecidableEq V]

/-- One round adds the codes of the assignments that fail the test to the relation `deleted`. -/
def deleteMore (d : ℕ) (M : Γ.vocabulary.Structure V) (deleted : Set (Fin (width k D) → V)) : Set (Fin (width k D) → V) :=
  deleted ∪ {z | ¬ ∀ p : {p : Fin (d + 1) // p.1.Prime},
    Nontrivial V → Extendable (ZMod p.1) k (remaining M deleted) (decode k D z)}

/-- The codes that are deleted in some round. -/
def everDeleted (k d : ℕ) (M : Γ.vocabulary.Structure V) : Set (Fin (width k D) → V) :=
  {z | ∃ stage, z ∈ (deleteMore d M)^[stage] ∅}

/-- **The deleted assignments are a definable fixed point.** -/
theorem definable_everDeleted : Definable fun V _ _ (M : Γ.vocabulary.Structure V) z => z ∈ everDeleted k d M :=
  have family := definable_remaining (Γ := Γ) (σ := Γ.vocabulary.add (width k D))
    (I := fun V M => @FirstOrder.Language.LHom.reduct _ _ .sumInl V M)
    (deleted := fun _ _ _ M => {x | M.RelMap (.inr .new) x})
    (fun i => .rel (σ := Γ.vocabulary.add _) (.inl (.mk i)) id) (.rel (σ := Γ.vocabulary.add _) (.inr .new) id)
  (Definable.finiteAnd fun p : {p : Fin (d + 1) // p.1.Prime} => definable_test p.2 family).not.fixedPoint

/-- The stages of the fixed point are the rounds of the algorithm. -/
theorem remaining_stage [Nontrivial V] (I : Instance Γ V) (stage : ℕ) :
    remaining (structureOf I) ((deleteMore (k := k) d (structureOf I))^[stage] ∅) =
      (prune fun Z z => ∀ p, p.Prime → p ≤ d → Extendable (ZMod p) k Z z)^[stage] (partialSolutions k I) := by
  have start : remaining (k := k) (structureOf I) ∅ = partialSolutions k I := by
    simp [remaining, partialSolutions, FirstOrder.Language.Structure.RelMap, Sigma.forall]
  rw [← start]
  refine Semiconj.iterate_right (f := remaining (structureOf I)) (fun deleted => ?_) stage ∅
  refine Set.ext fun y => ⟨fun ⟨solution, kept⟩ => ?_, ?_⟩
  · obtain ⟨z, rfl⟩ := exists_code solution.1
    have passes := not_not.1 fun fails => kept z (.inr fails) rfl
    exact ⟨⟨solution, fun x mem => kept x (.inl mem)⟩, fun p prime small => passes ⟨⟨p, by omega⟩, prime⟩ ‹_›⟩
  · refine fun ⟨⟨solution, kept⟩, passes⟩ => ⟨solution, ?_⟩
    rintro z (mem | fails) rfl
    · exact kept z mem rfl
    · exact fails fun p _ => passes p.1 p.2 p.1.is_le

theorem accepts_iff_remaining [Nontrivial V] (I : Instance Γ V) :
    Accepts k d I ↔ ∃ z, decode k D z ∈ remaining (structureOf I) (everDeleted k d (structureOf I)) := by
  constructor
  · -- What is left when the algorithm stops is left at every stage.
    intro ⟨rounds, stopped, y, mem⟩
    have always (stage : ℕ) : y ∈ remaining (structureOf I) ((deleteMore (k := k) d (structureOf I))^[stage] ∅) := by
      rw [← iterate_fixed stopped stage, ← iterate_add_apply, add_comm, iterate_add_apply] at mem
      rw [remaining_stage]
      exact iterate_prune_subset rounds mem
    obtain ⟨z, rfl⟩ := exists_code (always 0).1.1
    exact ⟨z, (always 0).1, fun x ⟨stage, deleted⟩ => (always stage).2 x deleted⟩
  · intro ⟨z, solution, kept⟩
    refine (somethingSurvives_iff_iterate le_rfl).2 ⟨decode k D z, ?_⟩
    rw [← remaining_stage]
    exact ⟨solution, fun x deleted => kept x ⟨_, deleted⟩⟩

end RankLogic

open RankLogic in
/-- **The algorithm is a sentence of fixed-point logic with rank operators,** for every language and level. -/
theorem accepts_definable (Γ : ConstraintLanguage D) (k d : ℕ) : ∃ φ : Formula Γ.vocabulary Empty,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (I : Instance Γ V), φ.Holds (structureOf I) Empty.elim ↔ Accepts k d I := by
  obtain ⟨small, one_variable, correct⟩ := definable_one_variable Γ k d
  have survives := definable_remaining (I := fun _ M => M) (fun i => .rel (σ := Γ.vocabulary) (.mk i) id)
    (definable_everDeleted (Γ := Γ) (k := k) (d := d))
  have answer : Definable fun V _ _ M a => ¬ Nontrivial V ∧ small V M a ∨
      Nontrivial V ∧ ∃ z, decode k D z ∈ remaining M (everDeleted k d M) := by
    simp only [nontrivial_iff, ne_eq]
    first_order [one_variable, survives.rename _]
  obtain ⟨φ, holds⟩ := answer Empty id
  refine ⟨φ, fun V _ _ I => (holds V _ _).trans ?_⟩
  rcases subsingleton_or_nontrivial V with one | two
  · simp [not_nontrivial V, correct]
  · simp [two, accepts_iff_remaining]

end TractableCSP
