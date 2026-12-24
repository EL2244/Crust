import AnyHardCode.Advice.Groups.Giants
import AnyHardCode.Advice.Groups.ProductAction

/-! # The one use of Maróti's theorem

Every nontrivial subgroup `N` of `H` shows in an action that we can handle. To find it, enlarge the stabilizer of a point that
`N` moves to a group `A` that is maximal among those not containing `N`. The action of `N ⊔ A` on the cosets of `A` is primitive,
so by Maróti's theorem it is small or a product action. In a product action, either `N` moves one of the few rows, or it moves a
cell within a row, where the action is small or a giant. -/

namespace AnyHardCode.Advice
open Equiv Finset MulAction PermGroups
open scoped Pointwise

variable {V : Type} [Fintype V] [DecidableEq V] {s : Scale V} {H N L A : Subgroup (Perm V)}

/-- Some group `L ≥ N` acts on the cosets of a local subgroup `A`, with a kernel of small index or as a giant, and `N` moves one
of them. -/
def ShowsInAction (s : Scale V) (H N : Subgroup (Perm V)) : Prop := ∃ L A, IsLocal H A ∧ A ≤ L ∧ L ≤ H ∧ N ≤ L ∧ ¬N ≤ A ∧
  ((fixing L (cosets L A)).relIndex H ≤ s.bound 12 ∨ IsGiant s L (cosets L A))

/-! ## Small actions -/

theorem IsLocal.card_cosets_le (h : IsLocal H A) (s : Scale V) (le : L ≤ H) : #(cosets L A) ≤ 2 ^ s.ω :=
  card_cosets.trans_le ((Subgroup.relIndex_le_of_le_right le Subgroup.index_ne_zero_of_finite).trans (h.relIndex_le s))

theorem small_of_order (h : IsLocal H L) (order : Nat.card (induced L (cosets L A)) ≤ s.bound 11) :
    (fixing L (cosets L A)).relIndex H ≤ s.bound 12 := by
  grw [← Subgroup.relIndex_mul_relIndex _ L H fixing_le h.le, invariant_cosets.relIndex_fixing, order, h.relIndex_le s]
  exact s.bound_one ▸ s.bound_mul_le (by norm_num) (by norm_num)

theorem small_of_degree (h : IsLocal H A) (above : A ≤ L) (le : L ≤ H) (few : A.relIndex L ≤ 2 * s.ω ^ 9) :
    (fixing L (cosets L A)).relIndex H ≤ s.bound 12 := by
  refine small_of_order (h.mono above le) ?_
  calc Nat.card (induced L (cosets L A)) ≤ Nat.card (Perm (cosets L A)) := Subgroup.card_le_card_group _
    _ ≤ #(cosets L A) ^ A.relIndex L := by
      rw [Nat.card_perm, Nat.card_eq_finsetCard, ← card_cosets]
      exact Nat.factorial_le_pow _
    _ ≤ s.bound 1 ^ (s.ω * s.ω ^ 9) :=
      pow_le_pow (by simpa using h.card_cosets_le s le) s.bound_pos (few.trans (by gcongr; linarith [s.large]))
    _ = s.bound 11 := by rw [← pow_succ', s.bound_pow]

omit [DecidableEq V] in
/-- Maróti's theorem, as far as we need it. -/
theorem small_or_productType (maroti : Maroti) {Ω : Type} [Finite Ω] {P : Subgroup (Perm Ω)} (primitive : IsPreprimitive P Ω)
    (two : 2 ≤ Nat.card Ω) (few : Nat.card Ω ≤ 2 ^ s.ω) : Nat.card P ≤ s.bound 11 ∨ ProductType P := by
  obtain product | mathieu | small := maroti Ω P two primitive
  · exact .inr product
  · left
    calc Nat.card P ≤ 2 ^ 64 := by grind
      _ ≤ s.bound 1 := s.bound_one ▸ Nat.pow_le_pow_right two_pos s.large
      _ ≤ s.bound 11 := s.bound_mono (by norm_num)
  · have exponent : 1 + Nat.log 2 (Nat.card Ω) ≤ s.ω ^ 10 := by
      grw [few, Nat.log_pow one_lt_two, Nat.one_add_le_iff]
      exact lt_self_pow₀ (by linarith [s.large]) (by norm_num)
    exact .inl (small.le.trans ((pow_le_pow (s.bound_one ▸ few) s.bound_pos exponent).trans_eq s.bound_pow))

/-! ## A primitive action -/

theorem isPreprimitive_cosets (maximal : A ⋖ L) : IsPreprimitive (induced L (cosets L A)) (cosets L A) := by
  let ψ := (invariant_cosets (G := L) (A := A)).toPermHom
  let _ : MulAction L (cosets L A) := .compHom _ ψ
  have acts (g : L) (C : cosets L A) : (g • C).1 = g.1 • C.1 := restrictTo_apply (invariant_cosets g.1 g.2) C
  let base : cosets L A := ⟨A, self_mem_cosets⟩
  have stabilizes : stabilizer L base = A.subgroupOf L := by
    ext g
    rw [mem_stabilizer_iff, Subtype.ext_iff, acts, ← mem_stabilizer_iff, stabilizer_subgroup, Subgroup.mem_subgroupOf]
  have coatom : IsCoatom (A.subgroupOf L) := (OrderIso.isCoatom_iff (α := Set.Iic L) (Subgroup.MapSubtype.orderIso L).symm _).2
    ((covBy_iff_coatom_Iic maximal.le).1 maximal)
  have : IsPretransitive L (cosets L A) := (isPretransitive_iff_base base).2 fun C =>
    let ⟨g, hg, eq⟩ := mem_cosets.1 C.2
    ⟨⟨g, hg⟩, Subtype.ext ((acts _ _).trans eq)⟩
  have : Nontrivial (cosets L A) := by
    obtain ⟨g, hg, outside⟩ := SetLike.exists_of_lt maximal.lt
    exact ⟨(⟨g, hg⟩ : L) • base, base, fun fixes => outside (stabilizes.le fixes)⟩
  have : IsPreprimitive L (cosets L A) := (isCoatom_stabilizer_iff_preprimitive L base).1 (stabilizes ▸ coatom)
  exact .of_surjective (φ := fun g : L => ⟨ψ g, g, g.2, acts g⟩) (f := ⟨id, fun _ _ => rfl⟩) Function.surjective_id

/-- The case of a product action, on points each of which is fixed as soon as one point of `V` is. -/
theorem IsGrid.showsInAction {Z : Type} [MulAction (Perm V) Z] {S : Finset Z} {r m : ℕ} {cell : Fin r → Fin m → Set Z}
    (grid : IsGrid L S cell) (invariant : Invariant L S) (few : #S ≤ 2 ^ s.ω) (le : L ≤ H) (contains : N ≤ L)
    (moves : ¬N ≤ fixing L S) (pinned : ∀ p ∈ S, ∃ v : V, ∀ g ∈ H, g • v = v → g ∈ L ∧ g • p = p) : ShowsInAction s H N := by
  obtain ⟨n, hn, i, a, moved⟩ : ∃ n ∈ N, ∃ i a, n • cell i a ≠ cell i a := by
    contrapose! moves
    exact fun n hn => grid.mem_fixing invariant (contains hn) (moves n hn)
  let A := L ⊓ stabilizer (Perm V) (cell i a)
  let B := L ⊓ stabilizer (Perm V) (Set.range (cell i))
  have nested : A ≤ B := fun g hg => ⟨hg.1, grid.smul_row hg.1 hg.2⟩
  have below : B ≤ H := inf_le_left.trans le
  have isLocal : IsLocal H A := by
    obtain ⟨p, hp, q, hq, pins⟩ := grid.exists_pins i a
    obtain ⟨⟨v, first⟩, w, second⟩ := And.intro (pinned p hp) (pinned q hq)
    refine ⟨v, w, fun g fixes => ?_, nested.trans below⟩
    obtain ⟨hg, hv, hw⟩ : g ∈ H ∧ g • v = v ∧ g • w = w := by simpa [PermGroups.mem_fixing] using fixes
    exact ⟨(first g hg hv).1, pins g (first g hg hv).1 (first g hg hv).2 (second g hg hw).2⟩
  by_cases keepsRow : N ≤ B
  · -- The stabilizer of the row acts on its cells.
    have images (g) (hg : g ∈ B) : g • cell i a ∈ Set.range (cell i) := Eq.le hg.2 (Set.smul_mem_smul_set ⟨a, rfl⟩)
    refine ⟨B, A, isLocal, nested, below, keepsRow, fun fixes => moved (fixes hn).2, (le_total m (2 * s.ω ^ 9)).imp ?_ ?_⟩
    · exact fun short => small_of_degree isLocal nested below
        ((relIndex_le_card (cell i) images (inf_le_inf_right _ inf_le_left)).trans (by simpa))
    · refine fun long => isGiant_cosets (fun _ _ same => (grid.eq_of_cell_eq same).2) images (fun g hg => and_iff_right hg.1)
        (fun τ even => ?_) (by simpa) (isLocal.card_cosets_le s below)
      obtain ⟨g, hg, acts⟩ := grid.alternating τ even
      exact ⟨g, ⟨hg, grid.smul_row hg (acts i a).symm⟩, acts i⟩
  · -- The whole group acts on the rows.
    have rows : r ≤ s.ω := (Nat.pow_le_pow_iff_right one_lt_two).1 (grid.few_rows.trans few)
    refine ⟨L, B, isLocal.mono nested below, inf_le_left, le, contains, keepsRow, .inl ?_⟩
    refine small_of_degree (isLocal.mono nested below) inf_le_left le ?_
    grw [relIndex_le_card _ (fun g hg => grid.exists_row hg i) le_rfl, Fintype.card_fin]
    linarith [Nat.le_self_pow (n := 9) (by norm_num) s.ω]

/-- A nontrivial subgroup moves some point in an action of a local subgroup that is either small or a giant. -/
theorem exists_small_or_giant (maroti : Maroti) (s : Scale V) (le : N ≤ H) (nontrivial : N ≠ ⊥) : ShowsInAction s H N := by
  obtain ⟨n, hn, p, moved⟩ : ∃ n ∈ N, ∃ p, n p ≠ p := by simpa [Subgroup.eq_bot_iff_forall, Perm.ext_iff] using nontrivial
  obtain ⟨A, above, ⟨below, moves⟩, maximal⟩ := Finite.exists_le_maximal (p := fun A => A ≤ H ∧ ¬N ≤ A)
    (a := H ⊓ stabilizer (Perm V) p) ⟨inf_le_left, fun fixes => moved (fixes hn).2⟩
  have isLocal : IsLocal H A := ⟨p, p, fun g fixes => above (by simpa [mem_fixing] using fixes), below⟩
  have inside : N ⊔ A ≤ H := sup_le le below
  have covers : A ⋖ N ⊔ A := ⟨right_lt_sup.2 moves, fun B larger smaller =>
    larger.not_ge (maximal ⟨smaller.le.trans inside, fun h => smaller.not_ge (sup_le h larger.le)⟩ larger.le)⟩
  have two : 2 ≤ #(cosets (N ⊔ A) A) := by
    rw [card_cosets, Nat.two_le_iff]
    exact ⟨Subgroup.index_ne_zero_of_finite, mt Subgroup.relIndex_eq_one.1 covers.lt.not_ge⟩
  have few := isLocal.card_cosets_le s inside
  obtain small | product := small_or_productType (s := s) maroti (isPreprimitive_cosets covers) (by simpa) (by simpa)
  · exact ⟨_, A, isLocal, covers.le, inside, le_sup_left, moves, .inl (small_of_order (isLocal.mono covers.le inside) small)⟩
  obtain ⟨r, m, cell, grid⟩ := exists_grid product invariant_cosets two
  refine grid.showsInAction invariant_cosets few inside le_sup_left (mt fixing_cosets_le.trans' moves) fun C coset => ?_
  -- Whatever fixes the point `l p` fixes the coset `l A`.
  obtain ⟨l, hl, rfl⟩ := mem_cosets.1 coset
  refine ⟨l • p, fun g hg fixes => ?_⟩
  have conjugate : l⁻¹ * g * l ∈ A :=
    above ⟨H.mul_mem (H.mul_mem (H.inv_mem (inside hl)) hg) (inside hl), mem_stabilizer_smul_iff.1 fixes⟩
  exact ⟨by simpa [mul_mem_cancel_right hl, mul_mem_cancel_left (inv_mem hl)] using covers.le conjugate,
    mem_stabilizer_smul_iff.2 ((stabilizer_subgroup A).ge conjugate)⟩

end AnyHardCode.Advice
