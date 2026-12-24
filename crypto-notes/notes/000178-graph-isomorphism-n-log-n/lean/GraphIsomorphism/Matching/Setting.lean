import GraphIsomorphism.Configurations.Base.Main
import GraphIsomorphism.Matching.Arrays
import Shared.Algebra.Groups.Alternating
import Shared.Complexity.PermGroups.Defs

/-!
# The setting of Proposition 10.1

`Matches` is the goal, and `Refinement` is what is known once the two relations have been refined to coherent
configurations. That a group does not contain the alternating groups is witnessed throughout by a 3-cycle.
-/

noncomputable section

namespace GraphIsomorphism

open Equiv Finset PermGroups Pointwise

variable {V C : Type} [DecidableEq V] {parts : Finset (Finset V)} {Δ : Finset V} {χ χ' : List V → C}
  {σ : Perm V} {h w : ℕ}

/-- `M` is empty or a coset. It permutes the parts, contains every permutation that does so and takes `R` to `R'`, and
has lost a 3-cycle. -/
structure Matches (parts : Finset (Finset V)) (R R' : Finset (List V)) (M : Set (Perm V)) : Prop where
  coset : IsCoset M
  permutes : ∀ σ ∈ M, σ • parts = parts
  contains : ∀ σ : Perm V, σ • parts = parts → σ • R = R' → σ ∈ M
  loses : ∃ Δ ∈ parts, ∃ a ∈ Δ, ∃ b ∈ Δ, ∃ c ∈ Δ, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ σ ∈ M, σ * Perm.threeCycle a b c ∉ M

/-- Some 3-cycle of points of `Δ` changes the color of `u`. -/
def Breaks (χ : List V → C) (Δ : Finset V) (u : List V) : Prop :=
  ∃ a ∈ Δ, ∃ b ∈ Δ, ∃ c ∈ Δ, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ χ (u.map (Perm.threeCycle a b c)) ≠ χ u

theorem Homogeneous.smul (hΔ : Homogeneous χ h Δ) (iso : σ ∈ configIsos w χ χ') (le : h ≤ w) :
    Homogeneous χ' h (σ • Δ) := by
  intro u v nu nv su sv lu lv
  have back (u : List V) (len : u.length ≤ w) : χ' u = χ (u.map σ.symm) := by simpa using iso (u.map σ.symm) (by simpa)
  rw [back u (by omega), back v (by omega)]
  exact hΔ _ _ (nu.map σ.symm.injective) (nv.map σ.symm.injective)
    (List.forall_mem_map.2 fun a ha => inv_smul_mem_iff.2 (su a ha))
    (List.forall_mem_map.2 fun a ha => inv_smul_mem_iff.2 (sv a ha)) (by lengths) (by lengths)

theorem homogeneous_smul_iff (iso : σ ∈ configIsos w χ χ') (le : h ≤ w) :
    Homogeneous χ' h (σ • Δ) ↔ Homogeneous χ h Δ :=
  have back : σ⁻¹ ∈ configIsos w χ' χ := fun u len => by simpa using (iso (u.map σ.symm) (by simpa)).symm
  ⟨fun H => inv_smul_smul σ Δ ▸ H.smul back le, fun H => H.smul iso le⟩

/-- If no 3-cycle of `Δ` changes the color of a short tuple, then no even permutation does. -/
theorem color_map_of_even (none : ∀ u : List V, (∀ v ∈ u, v ∈ Δ) → u.length ≤ h → ¬Breaks χ Δ u)
    {g : Perm {v // v ∈ Δ}} (even : g ∈ alternatingGroup _) :
    ∀ z : List {v // v ∈ Δ}, z.length ≤ h → χ ((z.map g).map Subtype.val) = χ (z.map Subtype.val) := by
  let H : Subgroup (Perm {v // v ∈ Δ}) :=
    { carrier := {g | ∀ z : List {v // v ∈ Δ}, z.length ≤ h → χ ((z.map g).map Subtype.val) = χ (z.map Subtype.val)}
      one_mem' := fun z _ => by rw [Perm.coe_one, List.map_id]
      mul_mem' := fun {g g'} hg hg' z len => by
        rw [← hg' z len, ← hg (z.map g') (by lengths), Perm.coe_mul, ← List.map_map]
      inv_mem' := fun {g} hg z len => by
        rw [← hg (z.map ⇑g⁻¹) (by lengths), List.map_map (g := g), ← Perm.coe_mul, mul_inv_cancel, Perm.coe_one,
          List.map_id] }
  suffices alternatingGroup _ ≤ H from this even
  refine Perm.alternatingGroup_le_of_threeCycle_mem fun a b c ab ac bc z len => ?_
  have same : χ ((z.map Subtype.val).map (Perm.threeCycle a.1 b.1 c.1)) = χ (z.map Subtype.val) := not_not.1 fun ne =>
    none (z.map Subtype.val) (List.forall_mem_map.2 fun v _ => v.2) (by lengths) ⟨a, a.2, b, b.2, c, c.2,
      Subtype.val_injective.ne ab, Subtype.val_injective.ne ac, Subtype.val_injective.ne bc, ne⟩
  refine .trans (congrArg χ ?_) same
  rw [List.map_map, List.map_map]
  exact List.map_congr_left fun v _ => by
    simp only [Function.comp_apply, Perm.threeCycle, Perm.mul_apply, Subtype.val_injective.map_swap]

/-- The alternating group is highly transitive, so it preserves the colors only on a homogeneous set. -/
theorem exists_breaks (differ : ¬Homogeneous χ h Δ) (room : h + 2 ≤ #Δ) :
    ∃ u : List V, (∀ v ∈ u, v ∈ Δ) ∧ u.length ≤ h ∧ Breaks χ Δ u := by
  by_contra! none
  refine differ fun u v nu nv su sv lu lv => ?_
  obtain ⟨g, hg, maps⟩ := alternatingGroup.exists_extending_pair (α := {v // v ∈ Δ}) (ι := Fin u.length)
    (x := fun i => ⟨u[i.1], su _ (List.getElem_mem _)⟩) (y := fun i => ⟨v[i.1]'(by omega), sv _ (List.getElem_mem _)⟩)
    (by rw [Fintype.card_fin, Fintype.card_coe]; omega)
    (fun i j e => Fin.ext (nu.getElem_inj_iff.1 (congrArg Subtype.val e)))
    fun i j e => Fin.ext (nv.getElem_inj_iff.1 (congrArg Subtype.val e))
  have same := color_map_of_even none hg (List.ofFn fun i : Fin u.length => ⟨u[i.1], su _ (List.getElem_mem _)⟩)
    (by simpa)
  refine .trans (congrArg χ ?_) (same.symm.trans (congrArg χ ?_)) <;>
    simp only [List.map_ofFn, Function.comp_def, maps] <;> apply List.ext_getElem <;> simp [lv]

variable [Fintype V]

/-- The part that contains `a`. -/
def partOf (parts : Finset (Finset V)) (a : V) : Finset V := {b | ∃ Δ ∈ parts, b ∈ Δ ∧ a ∈ Δ}

section
variable (partition : ∀ v, ∃! Δ, Δ ∈ parts ∧ v ∈ Δ)
include partition

theorem partOf_eq {a : V} (hΔ : Δ ∈ parts) (ha : a ∈ Δ) : partOf parts a = Δ := by
  ext b
  simp only [partOf, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨_, hΔ', hb, ha'⟩ => (partition a).unique ⟨hΔ', ha'⟩ ⟨hΔ, ha⟩ ▸ hb, fun hb => ⟨Δ, hΔ, hb, ha⟩⟩

theorem partOf_spec (a : V) : partOf parts a ∈ parts ∧ a ∈ partOf parts a := by
  obtain ⟨Δ, hΔ, -⟩ := partition a
  rwa [partOf_eq partition hΔ.1 hΔ.2]

theorem isClassMap_partOf : IsClassMap (partOf parts) := fun a b =>
  ⟨partOf_eq partition (partOf_spec partition a).1, fun e => e ▸ (partOf_spec partition b).2⟩

theorem partOf_apply (permutes : σ • parts = parts) (a : V) : partOf parts (σ a) = σ • partOf parts a :=
  partOf_eq partition (permutes.le ((smul_mem_smul_finset_iff σ).2 (partOf_spec partition a).1))
    ((smul_mem_smul_finset_iff σ).2 (partOf_spec partition a).2)

theorem mem_of_card_eq_one (one : #parts = 1) (hΔ : Δ ∈ parts) (v : V) : v ∈ Δ :=
  card_le_one.1 one.le _ (partOf_spec partition v).1 Δ hΔ ▸ (partOf_spec partition v).2

end

/-- The hypotheses of Proposition 10.1, with `w`-ary configurations `χ` and `χ'` that refine the relations. -/
structure Refinement (parts : Finset (Finset V)) (R R' : Finset (List V)) (t w : ℕ) (χ χ' : List V → C) : Prop where
  partition : ∀ v, ∃! Δ, Δ ∈ parts ∧ v ∈ Δ
  eight_le : ∀ Δ ∈ parts, 8 ≤ #Δ
  large : #parts = 1 ∨ (10 * t) ^ 8 ≤ Fintype.card V ∧ ∀ Δ ∈ parts, Fintype.card V ^ 3 ≤ #Δ ^ 4
  arity : 45 * t + baseConstant * (Nat.log 2 (Fintype.card V) + 1) ≤ w
  coherent : IsCoherent w χ
  coherent' : IsCoherent w χ'
  sees : SeesParts χ (partOf parts)
  sees' : SeesParts χ' (partOf parts)
  canonical : ∀ σ : Perm V, σ • parts = parts → σ • R = R' → σ ∈ configIsos w χ χ'
  asymmetric : ∃ Δ ∈ parts, ∃ u : List V, u.length ≤ t ∧ Breaks χ Δ u

theorem Refinement.pos {R R' : Finset (List V)} {t : ℕ} (H : Refinement parts R R' t w χ χ') : 1 ≤ t := by
  obtain ⟨_, -, u, len, _, -, _, -, _, -, -, -, -, ne⟩ := H.asymmetric
  exact (List.length_pos_iff.2 (by rintro rfl; exact ne rfl)).trans_le len

theorem Refinement.long {R R' : Finset (List V)} {t : ℕ} (H : Refinement parts R R' t w χ χ') : 40 * t ≤ w := by
  have := H.arity
  omega

end GraphIsomorphism
