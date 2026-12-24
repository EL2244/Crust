import AnyHardCode.Advice.Derivation.Claims
import AnyHardCode.Advice.Derivation.Loops
import AnyHardCode.Advice.Groups.Basic
import AnyHardCode.Advice.Groups.Labels

/-! # Subgroups that cover the labels

Say that a subgroup `U` of `M` *covers* the labels if each coset `t R U` contains a symmetry. Take symmetries in `a R U` and in
`b R U'`. Modulo `R` the labels commute with `M`, so the commutator of these symmetries lies in `⁅a, b⁆ R ⁅U, U'⁆`. And modulo
`R` every label has the form `⁅a, b⁆`. So if two subgroups cover the labels and normalize each other, then their intersection
covers the labels too. -/

noncomputable section
namespace AnyHardCode.Advice
open Complexity Equiv Finset PermGroups
open scoped Pointwise commutatorElement

/-- The subgroups `U` and `U'` of `M` normalize each other, and `W` is their intersection. -/
structure IsMeet {G : Type} [Group G] (M U U' W : Subgroup G) : Prop where
  le : U ≤ M
  le' : U' ≤ M
  normal : U ≤ .normalizer U'
  normal' : U' ≤ .normalizer U
  eq : U ⊓ U' = W

namespace AreLabels
variable {V : Type} [Fintype V] {s : Scale V} {H R M U U' W : Subgroup (Perm V)} {Λ : Finset (Perm V)} {t g : Perm V}

theorem commute_sup (labels : AreLabels s H R M Λ) (le : U ≤ M) (label : t ∈ Λ) (mem : g ∈ R ⊔ U) : ⁅t, g⁆ ∈ R := by
  rw [← SetLike.mem_coe, Subgroup.coe_mul_of_right_le_normalizer_left _ _ (le.trans (labels.le.trans labels.normal))] at mem
  obtain ⟨r, hr, u, hu, rfl⟩ := mem
  have moved := Subgroup.le_normalizer_iff.1 labels.normal t (labels.mem t label) r hr
  simpa [commutatorElement_def, mul_assoc] using mul_mem (mul_mem moved (labels.commute t label u (le hu))) (inv_mem hr)

/-- A label normalizes every group between `R` and `R M`. -/
theorem mem_normalizer (labels : AreLabels s H R M Λ) (le : U ≤ M) (label : t ∈ Λ) : t ∈ Subgroup.normalizer ↑(R ⊔ U) :=
  Subgroup.mem_normalizer_fintype fun g mem => by
    simpa [commutatorElement_def] using mul_mem (Subgroup.mem_sup_left (labels.commute_sup le label mem)) mem

theorem commutator_le (labels : AreLabels s H R M Λ) (meet : IsMeet M U U' W) : ⁅R ⊔ U, R ⊔ U'⁆ ≤ R ⊔ W := by
  have normal := labels.le.trans labels.normal
  have left : ⁅U, U'⁆ ≤ U := Subgroup.le_normalizer_iff_commutator_le_left.1 meet.normal'
  have right : ⁅U, U'⁆ ≤ U' := Subgroup.le_normalizer_iff_commutator_le_right.1 meet.normal
  grw [commutator_sup_le (meet.le.trans normal) (meet.le'.trans normal), le_inf left right, meet.eq]

end AreLabels

variable {V X : Type} [Fintype V] [DecidableEq V] [Coded V] [MulAction (Perm V) X] [Finite X] [Coded X]
  {s : Scale V} {H R M : Subgroup (Perm V)} {Λ : Finset (Perm V)}

/-- For each label `t`, the coset `t R U` contains a symmetry. -/
@[efficient] abbrev covers (x : X) (R : Subgroup (Perm V)) (Λ : Finset (Perm V)) (U : Subgroup (Perm V)) : Line F2 :=
  ⋀ t : Λ, claim x (t.1 • (↑(R ⊔ U) : Set (Perm V)))

namespace Covers

/-- It is enough that each coset `t U` contain one. -/
@[efficient] def ofCosets (x : X) (R U : Subgroup (Perm V)) {Γ : Line F2}
    (d : ∀ t : Λ, Γ ⊢ claim x (t.1 • (U : Set (Perm V)))) : Γ ⊢ covers x R Λ U :=
  each fun t => d t ≫ Claim.widen x _ _ (Set.smul_set_mono (SetLike.coe_mono le_sup_right))

open Subgroup in
/-- The commutator rule, for two labels. -/
@[efficient] def commutator (x : X) (labels : AreLabels s H R M Λ) (U U' W : Subgroup (Perm V)) (meet : IsMeet M U U' W)
    (a b : Λ) : covers x R Λ U ⋏ covers x R Λ U' ⊢ claim x (⁅a.1, b.1⁆ • (↑(R ⊔ W) : Set (Perm V))) :=
  inAnd (conjunct _ a) (conjunct _ b) ≫ Claim.commutator x a.1 b.1 (R ⊔ U) (R ⊔ U') (R ⊔ W)
    (normal := by
      have commute := labels.commutator_le meet
      obtain ⟨first, second⟩ := le_inf_iff.1 meet.eq.ge
      rintro g (mem | mem | rfl | rfl)
      · exact le_normalizer_iff_commutator_le_right.2 ((commutator_mono le_rfl (sup_le_sup_left second R)).trans commute) mem
      · exact le_normalizer_iff_commutator_le_left.2 ((commutator_mono (sup_le_sup_left first R) le_rfl).trans commute) mem
      exacts [labels.mem_normalizer (first.trans meet.le) a.2, labels.mem_normalizer (first.trans meet.le) b.2])
    (commute := labels.commutator_le meet)
    (labels := fun g mem =>
      have commute (t : Λ) : ⁅t.1, g⁆ ∈ R := mem.elim (labels.commute_sup meet.le t.2) (labels.commute_sup meet.le' t.2)
      ⟨mem_sup_left (commute a), mem_sup_left (commute b)⟩)

/-- **Two subgroups that normalize each other can be intersected.** -/
@[efficient] def intersect (x : X) (labels : AreLabels s H R M Λ) (U U' W : Subgroup (Perm V)) (meet : IsMeet M U U' W) :
    covers x R Λ U ⋏ covers x R Λ U' ⊢ covers x R Λ W :=
  each fun t =>
    let pair := search (fun p : Λ × Λ => t.1⁻¹ * ⁅p.1.1, p.2.1⁆ ∈ R) (by simpa using labels.commutator t.1 t.2)
    (commutator x labels U U' W meet pair.1.1 pair.1.2).cast rfl
      (congrArg (claim x) ((leftCoset_eq_iff _).2 (Subgroup.mem_sup_left pair.2)).symm)

end Covers

end AnyHardCode.Advice
