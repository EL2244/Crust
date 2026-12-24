import GraphIsomorphism.Matching.Setting
import Shared.Complexity.PermGroups.Colorings
import Shared.Complexity.PermGroups.Homomorphisms

/-!
# Proposition 10.1, Case 2: no part has a structure of its own

By Theorem 9.1 some parts are then matched with one another. The matchings arrange the points into arrays whose rows are
the parts, and we keep only these arrays.
-/

noncomputable section

namespace GraphIsomorphism

open Complexity Equiv Finset PermGroups Pointwise

section
variable {V C : Type} [DecidableEq V] {row column row' column' : V → Finset V}

theorem isCoset_gridIsos : IsCoset (gridIsos row column row' column') := fun f hf g hg h hh x => by
  have e := hg (g⁻¹ (h x))
  rw [show g (g⁻¹ (h x)) = h x from g.apply_symm_apply _, (hh x).1, (hh x).2] at e
  simp only [Perm.mul_apply, hf _, mul_smul, e, inv_smul_smul, and_self]

theorem isLocal_arrayIsos : IsLocal (arrayIsos row column row' column') where
  smul_eq h := h.1
  congr h agree := ⟨(image_congr agree).trans h.1, fun x hx y hy => by rw [agree x hx, agree y hy]; exact h.2 x hx y hy⟩
  trans {c d c' d' f g h} hf hg hh := by
    have onto : (g⁻¹ * h) • c = d := by rw [mul_smul, hh.1, ← hg.1, inv_smul_smul]
    refine ⟨by rw [mul_assoc, mul_smul, onto, hf.1], fun x hx y hy => ?_⟩
    have mem {x} (hx : x ∈ c) : g⁻¹ (h x) ∈ d := (eq_smul_iff.1 onto.symm x).2 hx
    have back := hg.2 _ (mem hx) _ (mem hy)
    simp only [show ∀ v, g (g⁻¹ v) = v from g.apply_symm_apply, hh.2 x hx y hy] at back
    simp only [Perm.mul_apply, hf.2 _ (mem hx) _ (mem hy), back, and_self]

variable [Fintype V] {parts : Finset (Finset V)} {R R' : Finset (List V)} {t w : ℕ} {χ χ' ψ : List V → C}
  (H : Refinement parts R R' t w χ χ') (alike : ∀ Δ ∈ parts, Homogeneous χ (40 * t) Δ)

include H alike in
/-- There are several parts, since the asymmetry has to be somewhere. So the parts are large, and Section 9 applies. -/
theorem Refinement.featureless (coherent : IsCoherent w ψ) (sees : SeesParts ψ (partOf parts))
    (homogeneous : ∀ Δ ∈ parts, Homogeneous ψ (40 * t) Δ) : ∃ m, Featureless ψ (partOf parts) (5 * t) m := by
  have := H.arity
  obtain one | ⟨many, large⟩ := H.large
  · obtain ⟨Δ, hΔ, u, len, _, -, _, -, _, -, -, -, -, ne⟩ := H.asymmetric
    have all := mem_of_card_eq_one H.partition one hΔ
    exact absurd ((alike Δ hΔ).map_eq (H.coherent.mono (by omega)) _ (by omega) fun _ _ => ⟨all _, all _⟩) ne
  · exact exists_featureless H.pos (coherent.mono (by omega)) (isClassMap_partOf H.partition) sees
      (fun a => homogeneous _ (partOf_spec H.partition a).1) many fun a => large _ (partOf_spec H.partition a).1

include H alike in
/-- If only the second configuration has a part with a structure, then there is no isomorphism. -/
theorem Refinement.matches_empty (differ : ¬∀ Δ ∈ parts, Homogeneous χ' (40 * t) Δ) : Matches parts R R' ∅ := by
  obtain ⟨Δ, hΔ, _, -, a, ha, b, hb, c, hc, ab, ac, bc, -⟩ := H.asymmetric
  refine ⟨isCoset_empty, nofun, fun σ permutes maps => differ fun Δ' hΔ' => ?_,
    Δ, hΔ, a, ha, b, hb, c, hc, ab, ac, bc, nofun⟩
  obtain ⟨Δ, hΔ, rfl⟩ := mem_smul_finset.1 (permutes.ge hΔ')
  exact (alike Δ hΔ).smul (H.canonical σ permutes maps) H.long

variable [DecidableEq C]

/-- The points that are matched with `a`. -/
abbrev columnOf (parts : Finset (Finset V)) (χ : List V → C) (a : V) : Finset V := exceptional χ (partOf parts) [a]

include H alike in
/-- By Theorem 9.1(b), the asymmetry can only come from two points that are matched. -/
theorem Refinement.exists_matched : ∃ a, ∃ z ∈ columnOf parts χ a, z ≠ a := by
  by_contra! unmatched
  obtain ⟨m, F⟩ := H.featureless alike H.coherent H.sees alike
  obtain ⟨Δ, hΔ, u, len, a, ha, b, hb, c, hc, -, -, -, ne⟩ := H.asymmetric
  rw [Perm.threeCycle, Perm.coe_mul, ← List.map_map,
    F.color_map_swap unmatched (by lengths) ((partOf_eq H.partition hΔ ha).ge hb)] at ne
  exact ne (F.color_map_swap unmatched (by omega) ((partOf_eq H.partition hΔ hb).ge hc))

include H alike in
/-- **Case 2.** The coset consists of the permutations that map rows to rows and columns to columns. -/
theorem Refinement.matches_gridIsos :
    Matches parts R R' (gridIsos (partOf parts) (columnOf parts χ) (partOf parts) (columnOf parts χ')) := by
  refine ⟨isCoset_gridIsos, fun σ hσ => MulAction.mem_stabilizer_finset'.2 fun Δ hΔ => ?_, fun σ hσ maps x => ?_, ?_⟩
  · -- It permutes the parts.
    obtain ⟨a, ha⟩ := card_pos.1 (lt_of_lt_of_le (by decide) (H.eight_le Δ hΔ))
    rw [← partOf_eq H.partition hΔ ha, ← (hσ a).1]
    exact (partOf_spec H.partition _).1
  · -- It contains the isomorphisms, since the columns are defined by colors.
    have rows := partOf_apply H.partition hσ
    have iso (y) : χ' [σ y, σ x] = χ [y, x] := H.canonical σ hσ maps [y, x] (by have := H.arity; have := H.pos; lengths)
    have same (y) : peers χ' (partOf parts) [σ x] (σ y) = σ • peers χ (partOf parts) [x] y :=
      eq_smul_iff.2 fun z => by rw [mem_peers, mem_peers, iso, iso, eq_smul_iff.1 (rows y)]
    exact ⟨rows x, eq_smul_iff.2 fun y => by simp only [mem_exceptional, same, rows, card_smul_finset]⟩
  obtain ⟨m, F⟩ := H.featureless alike H.coherent H.sees alike
  obtain ⟨a, z, matched, ne⟩ := H.exists_matched alike
  -- It has lost a 3-cycle that moves `a` within its part, because this leaves `z` behind.
  obtain ⟨hΔ, ha⟩ := partOf_spec H.partition a
  obtain ⟨b, hb, c, hc, bc⟩ := one_lt_card.1 (show 1 < #((partOf parts a).erase a) by
    rw [card_erase_of_mem ha]; have := H.eight_le _ hΔ; omega)
  rw [mem_erase] at hb hc
  have outside : z ∉ partOf parts a := fun h => ne (F.isArrays.unique h matched)
  refine ⟨_, hΔ, a, ha, b, hb.2, c, hc.2, hb.1.symm, hc.1.symm, bc, fun σ hσ hσ' => hb.1 (F.isArrays.unique hb.2 ?_)⟩
  have moved := (eq_smul_iff.1 (hσ _).2 _).1 ((eq_smul_iff.1 (hσ' a).2 z).2 matched)
  have cycle : Perm.threeCycle a b c a = b ∧ Perm.threeCycle a b c z = z := by
    simp only [Perm.threeCycle_apply hb.1.symm hc.1.symm bc, ite_true, ne, (ne_of_mem_of_not_mem hb.2 outside).symm,
      (ne_of_mem_of_not_mem hc.2 outside).symm, ite_false, and_self]
  replace moved : z ∈ columnOf parts χ b := by simpa only [cycle] using moved
  exact (F.isArrays.columns a b).2 (((F.isArrays.columns b z).1 moved).symm.trans ((F.isArrays.columns a z).1 matched))

end

variable {α : Type} {e : α → Tree} {V : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]

section
variable {row column row' column' : ∀ a, V a → Finset (V a)} (hV : Listed e V)
  (hr : PTime e row) (hc : PTime e column) (hr' : PTime e row') (hc' : PTime e column')
  (H : ∀ a, IsArrays (row a) (column a)) (H' : ∀ a, IsArrays (row' a) (column' a))
include hV hr hc hr' hc' H H'

/-- The isomorphisms between two arrays that take `o` to `z`. -/
theorem ptime_pointed {o z : ∀ a, V a} (ho : PTime e o) (hz : PTime e z) : PTime e fun a => {g : Perm (V a) |
    ∃ t : Perm (V a), (row' a (z a) = t • row a (o a) ∧ column' a (z a) = t • column a (o a)) ∧
      ∀ x, coordinates (row' a) (column' a) (z a) (g x) = t • coordinates (row a) (column a) (o a) x} := by
  let axes (a) := colorIsos (fun v => (decide (v ∈ row a (o a)), decide (v ∈ column a (o a))))
    fun v => (decide (v ∈ row' a (z a)), decide (v ∈ column' a (z a)))
  have mem (a t) : t ∈ axes a ↔ row' a (z a) = t • row a (o a) ∧ column' a (z a) = t • column a (o a) := by
    simp [axes, colorIsos, eq_smul_iff, forall_and]
  simp only [← mem]
  refine PTime.of_fibers (C := axes) (fun a t => colorIsos (fun x => t • coordinates (row a) (column a) (o a) x)
    fun x => coordinates (row' a) (column' a) (z a) x) hV (by polytime) (by polytime) (fun _ => isCoset_colorIsos _ _)
    (fun a t ht => (H a).exists_perm (H' a) ((mem a t).1 ht)) fun a s _ t _ u _ f hf g hg h hh x => ?_
  have back := (hh x).symm.trans ((congrArg _ (g.apply_symm_apply (h x)).symm).trans (hg (g⁻¹ (h x))))
  refine (hf _).trans ?_
  simp only [mul_smul] at back ⊢
  rw [back, inv_smul_smul]

/-- The isomorphisms are put together from those between each pair of arrays, for which all images of one point are
tried. -/
theorem ptime_gridIsos : PTime e fun a => gridIsos (row a) (column a) (row' a) (column' a) := by
  refine (PTime.componentwise (P := fun a => univ.image fun o => arrayOf (row a) (column a) o)
    (P' := fun a => univ.image fun o => arrayOf (row' a) (column' a) o)
    (iso := fun a => arrayIsos (row a) (column a) (row' a) (column' a)) hV (by polytime) (by polytime) ?_
    (fun _ => isLocal_arrayIsos) (fun a v => ⟨_, mem_image_of_mem _ (mem_univ v), (H a).arrays.self v⟩)
    fun a => forall_mem_image.2 fun _ _ => forall_mem_image.2 fun _ _ v h h' =>
      (((H' a).arrays ..).1 h).symm.trans (((H' a).arrays ..).1 h')).congr
    fun a => Set.ext fun g => by simp [(H a).mem_gridIsos (H' a), componentwise]
  refine PTime.of_union (s := fun p => p.1.2.1 ×ˢ p.1.2.2) (fun p i => {g : Perm (V p.1.1) | ∃ t : Perm (V p.1.1),
      (row' _ i.2 = t • row _ i.1 ∧ column' _ i.2 = t • column _ i.1) ∧
        ∀ x, coordinates (row' _) (column' _) i.2 (g x) = t • coordinates (row _) (column _) i.1 x})
    (by polytime) (by polytime) (ptime_pointed (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)
      (fun _ => H _) (fun _ => H' _) (by polytime) (by polytime)) (fun _ => isLocal_arrayIsos.isCoset _ _) ?_
  rintro ⟨⟨a, A, A'⟩, hA, hA'⟩ g
  obtain ⟨o, -, rfl⟩ : ∃ o ∈ univ, arrayOf (row a) (column a) o = A := mem_image.1 hA
  obtain ⟨o', -, rfl⟩ : ∃ o ∈ univ, arrayOf (row' a) (column' a) o = A' := mem_image.1 hA'
  refine ⟨fun hg => ?_, fun ⟨i, hi, hg⟩ => ?_⟩
  · obtain ⟨z, hz, hg⟩ := ((H a).mem_arrayIsos (H' a)).1 hg
    exact ⟨(o, z), mem_product.2 ⟨(H a).arrays.self o, hz⟩, hg⟩
  · have := ((H a).mem_arrayIsos (H' a)).2 ⟨i.2, (mem_product.1 hi).2, hg⟩
    rwa [((H a).arrays ..).1 (mem_product.1 hi).1] at this

end

/-- The coset of Case 2 is computed without any query. -/
theorem Refinement.ptime_gridIsos {C : α → Type} [∀ a, Coded (C a)] [∀ a, DecidableEq (C a)]
    {χ χ' : ∀ a, List (V a) → C a} {parts : ∀ a, Finset (Finset (V a))} {R R' : ∀ a, Finset (List (V a))} {t w : α → ℕ}
    (H : ∀ a, Refinement (parts a) (R a) (R' a) (t a) (w a) (χ a) (χ' a)) (hV : Listed e V)
    (hχ : PTime (ext e fun a => List (V a)) fun p => χ p.1 p.2)
    (hχ' : PTime (ext e fun a => List (V a)) fun p => χ' p.1 p.2) (hparts : PTime e parts)
    (alike : ∀ a, ∀ Δ ∈ parts a, Homogeneous (χ a) (40 * t a) Δ)
    (alike' : ∀ a, ∀ Δ ∈ parts a, Homogeneous (χ' a) (40 * t a) Δ) :
    PTime e fun a =>
      gridIsos (partOf (parts a)) (columnOf (parts a) (χ a)) (partOf (parts a)) (columnOf (parts a) (χ' a)) := by
  have rows : PTime e fun a => partOf (parts a) := by polytime [PDec.bex]
  refine GraphIsomorphism.ptime_gridIsos hV rows (by polytime [PDec.bex]) rows (by polytime [PDec.bex])
    (fun a => ?_) fun a => ?_
  · exact ((H a).featureless (alike a) (H a).coherent (H a).sees (alike a)).elim fun _ F => F.isArrays
  · exact ((H a).featureless (alike a) (H a).coherent' (H a).sees' (alike' a)).elim fun _ F => F.isArrays

end GraphIsomorphism
