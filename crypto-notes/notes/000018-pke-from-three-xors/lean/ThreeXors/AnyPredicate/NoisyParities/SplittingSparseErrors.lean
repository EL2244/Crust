import ThreeXors.AnyPredicate.NoisyParities.ClosurePropertiesOfHiding
import ThreeXors.AnyPredicate.NoisyParities.NoisySamplesAndSteps
import ThreeXors.Pads.Splitting.RandomPartitionsOfGroups

/-! # Rare errors are one product

An array of tables with few ones on each subcube is a single product at any given cut, up to thin tables (`errSt`). Each
factor depends on only one index of the array.

List the errors of each subcube. The indicator of the jth error is a product of two tests, each on a part of the
coordinates. Every such term gets its own random partition of the columns, so the terms can be merged as in Section 4.1.

This belongs to step 5 of the plan in `NoisySamplesAndSteps`. The main theorem does not need it. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyParity
open Pke Finset Pke.Keys Pke.WeakPrfs.Lin Classical

section
variable {X : Type} [DecidableEq X]

/-- The point x, with its coordinates in Y replaced by η. -/
def overwriteCoordinates (Y : Finset X) (η : {c // c ∈ Y} → F2) (x : X → F2) : X → F2 :=
  fun c => if h : c ∈ Y then η ⟨c, h⟩ else x c

/-- The table f on the subcube through o in the directions G, and zero elsewhere. -/
def restrictToSubcube (G : Finset X) (f : Table X) (o : X → F2) : Table X :=
  fun y => if ∀ c ∉ G, y c = o c then f y else 0

/-- One factor's part of the test that x is a listed error. The map l picks an error y of f from the subcube through x,
after the coordinates in Y are set to η. The test is that x agrees with η on Y ∩ Z, and with y on G ∩ H. -/
def MatchesListedError (Y G : Finset X) (f : Table X) (η : {c // c ∈ Y} → F2) (l : Table X → Option (X → F2))
    (Z H : X → Prop) (x : X → F2) : Prop :=
  (∀ c (h : c ∈ Y), Z c → x c = η ⟨c, h⟩) ∧
    ∃ y, l (restrictToSubcube G f (overwriteCoordinates Y η x)) = some y ∧
    (∀ c ∉ G, y c = overwriteCoordinates Y η x c) ∧ ∀ c ∈ G, H c → x c = y c

/-- The test ignores the coordinates of Y outside Z, and those of G outside H. -/
theorem matchesListedError_of_agree {Y G W : Finset X} (d : Disjoint Y G) {f : Table X} {η : {c // c ∈ Y} → F2}
    {l : Table X → Option (X → F2)} {Z H : X → Prop} (hW : ∀ c ∈ W, (c ∈ Y ∧ ¬Z c) ∨ (c ∈ G ∧ ¬H c)) {x x' : X → F2}
    (e : ∀ c ∉ W, x c = x' c) (h : MatchesListedError Y G f η l Z H x) : MatchesListedError Y G f η l Z H x' := by
  obtain ⟨h1, y, h2, h3, h4⟩ := h
  -- The two points select the same subcube, and so the same listed error.
  have ex : ∀ c ∉ G, overwriteCoordinates Y η x c = overwriteCoordinates Y η x' c := fun c hc => by
    unfold overwriteCoordinates
    by_cases hY : c ∈ Y
    · rw [dite_eq_left hY, dite_eq_left hY]
    · rw [dite_eq_right hY, dite_eq_right hY]
      exact e c fun w => (hW c w).elim (fun q => hY q.1) fun q => hc q.1
  have cu : restrictToSubcube G f (overwriteCoordinates Y η x') = restrictToSubcube G f (overwriteCoordinates Y η x) :=
      funext fun y => by
    unfold restrictToSubcube
    by_cases q : ∀ c ∉ G, y c = overwriteCoordinates Y η x c
    · rw [ite_eq_left q, ite_eq_left fun c hc => (q c hc).trans (ex c hc)]
    · rw [ite_eq_right q, ite_eq_right fun q' => q fun c hc => (q' c hc).trans (ex c hc).symm]
  -- They also agree wherever the test compares them with η or with that error.
  refine ⟨fun c hc z => ?_, y, cu ▸ h2, fun c hc => (h3 c hc).trans (ex c hc), fun c hc z => ?_⟩
  · exact (e c fun w => (hW c w).elim (fun q => q.2 z) fun q => disjoint_left.1 d hc q.1).symm.trans (h1 c hc z)
  · exact (e c fun w => (hW c w).elim (fun q => disjoint_left.1 d q.1 hc) fun q => q.2 z).symm.trans (h4 c hc z)

/-- The indicator of the test is blind to any window of coordinates that the test ignores. -/
theorem matchesListedError_blind {Y G W : Finset X} (d : Disjoint Y G) (E : Prop) {f : Table X} {η : {c // c ∈ Y} → F2}
    {l : Table X → Option (X → F2)} {Z H : X → Prop} (hW : ∀ c ∈ W, (c ∈ Y ∧ ¬Z c) ∨ (c ∈ G ∧ ¬H c)) :
    (fun x => if E ∧ MatchesListedError Y G f η l Z H x then (1 : F2) else 0) ∈ Bl W := fun x x' e => by
  have : MatchesListedError Y G f η l Z H x = MatchesListedError Y G f η l Z H x' :=
    propext ⟨matchesListedError_of_agree d hW e, matchesListedError_of_agree d hW fun c hc => (e c hc).symm⟩
  exact congrArg (fun P : Prop => if E ∧ P then (1 : F2) else 0) this

theorem overwriteCoordinates_self (Y : Finset X) (x : X → F2) : overwriteCoordinates Y (fun c => x c.1) x = x :=
  funext fun c => by
  unfold overwriteCoordinates
  by_cases hY : c ∈ Y
  · rw [dite_eq_left hY]
  · rw [dite_eq_right hY]

/-- The tests on two complementary parts both pass exactly when x is η on Y and is the listed error of its subcube. -/
theorem matchesListedError_both_iff {Y G : Finset X} {f : Table X} {η : {c // c ∈ Y} → F2}
    {l : Table X → Option (X → F2)} {Z H : X → Prop} {x : X → F2} :
    (MatchesListedError Y G f η l Z H x ∧ MatchesListedError Y G f η l (fun c => ¬Z c) (fun c => ¬H c) x) ↔
      (η = fun c => x c.1) ∧ l (restrictToSubcube G f x) = some x := by
  constructor
  · rintro ⟨⟨a1, y, a2, a3, a4⟩, b1, y', b2, -, b4⟩
    obtain rfl : η = fun c => x c.1 := funext fun c => by
      by_cases z : Z c.1
      · exact (a1 c.1 c.2 z).symm
      · exact (b1 c.1 c.2 z).symm
    obtain rfl : y = y' := Option.some.inj (a2.symm.trans b2)
    rw [overwriteCoordinates_self] at a2 a3
    obtain rfl : y = x := funext fun c => by
      by_cases g : c ∈ G
      · by_cases z : H c
        · exact (a4 c g z).symm
        · exact (b4 c g z).symm
      · exact a3 c g
    exact ⟨rfl, a2⟩
  · rintro ⟨rfl, h⟩
    unfold MatchesListedError
    rw [overwriteCoordinates_self]
    exact ⟨⟨fun _ _ _ => rfl, x, h, fun _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ => rfl, x, h, fun _ _ => rfl,
      fun _ _ _ => rfl⟩

/-- Merging: a sum of products equals the product of the sums, modulo any space that contains the cross terms. -/
theorem merged_product_of_cross_terms {I : Type} [Fintype I] (M : Submodule F2 (Table X)) (p q : I → Table X)
    (h : ∀ i j, i ≠ j → p i * q j ∈ M) :
    ∑ i, p i * q i + (∑ i, p i) * (∑ i, q i) ∈ M := by
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Submodule.sum_mem _ fun i _ => ?_
  have z : p i * q i + p i * q i = 0 := funext fun x => CharTwo.add_self_eq_zero (p i x * q i x)
  rw [Finset.mul_sum, ← Finset.add_sum_erase univ _ (mem_univ i), ← add_assoc, z, zero_add]
  exact Submodule.sum_mem _ fun j hj => h i j (mem_erase.1 hj).1.symm
end

/-- There is one product for each entry of the array, value of the coordinates in Y and place in the list of errors. For
any two of them, the partitions leave t columns that both factors of the cross term ignore. -/
theorem errSt : SparseErrorsSplit := by
  intro X A B _ _ _ _ La a t K Y G D₀ S col d hAB hK T hT
  -- List the errors of each subcube, and give each product ξ a partition `C ξ` of the columns.
  obtain ⟨list, hl⟩ := NoisyTools.exists_list_of_ones (X → F2) (2 ^ La)
  have cI : Fintype.card ((A × B × ({c // c ∈ Y} → F2)) × Fin (2 ^ La)) ≤ 2 ^ (a + #Y + La) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
      ZMod.card, pow_add, pow_add, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hAB)
  obtain ⟨C, hC⟩ := Keys.Node.exists_parts (g := 2) (t := t) (K := K) cI (by omega)
  -- The factor p tests the coordinates in S and in the first part of the columns, and q tests the others.
  let p : A → (A × B × ({c // c ∈ Y} → F2)) × Fin (2 ^ La) → Table X := fun al ξ x =>
    if ξ.1.1 = al ∧ MatchesListedError Y G (T ξ.1.1 ξ.1.2.1) ξ.1.2.2 (fun v => list v ξ.2) (fun c => c ∈ S)
      (fun c => C ξ (col c) = 0) x then 1 else 0
  let q : B → (A × B × ({c // c ∈ Y} → F2)) × Fin (2 ^ La) → Table X := fun be ξ x =>
    if ξ.1.2.1 = be ∧ MatchesListedError Y G (T ξ.1.1 ξ.1.2.1) ξ.1.2.2 (fun v => list v ξ.2) (fun c => ¬c ∈ S)
      (fun c => ¬C ξ (col c) = 0) x then 1 else 0
  -- These products add up to the table.
  have dg (al be) : T al be = ∑ ξ, p al ξ * q be ξ := funext fun x => by
    -- At a point x, only the products for this entry and for the value of x on Y can be 1.
    have one (ξ) : (p al ξ * q be ξ) x = if ξ.1 = (al, be, fun c => x c.1) then
        (if list (restrictToSubcube G (T al be) x) ξ.2 = some x then 1 else 0) else 0 := by
      obtain ⟨⟨al', be', η⟩, j⟩ := ξ
      have dd := matchesListedError_both_iff (Y := Y) (G := G) (f := T al' be') (η := η) (l := fun v => list v j)
        (Z := fun c => c ∈ S) (H := fun c => C ((al', be', η), j) (col c) = 0) (x := x)
      show (if _ then (1 : F2) else 0) * (if _ then (1 : F2) else 0) = _
      by_cases e : (al', be', η) = (al, be, fun c : {c // c ∈ Y} => x c.1) ∧
        list (restrictToSubcube G (T al be) x) j = some x
      · obtain ⟨e1, e2⟩ := e
        cases e1
        have := dd.2 ⟨rfl, e2⟩
        rw [ite_eq_left ⟨rfl, this.1⟩, ite_eq_left ⟨rfl, this.2⟩, ite_eq_left rfl, ite_eq_left e2, mul_one]
      · rw [← ite_and, ite_eq_right e]
        by_cases a1 : al' = al ∧ MatchesListedError Y G (T al' be') η (fun v => list v j) (fun c => c ∈ S)
          (fun c => C ((al', be', η), j) (col c) = 0) x
        · rw [ite_eq_right (c := _ = be ∧ _), mul_zero]
          rintro ⟨rfl, b2⟩
          obtain ⟨rfl, a2⟩ := a1
          obtain ⟨rfl, u⟩ := dd.1 ⟨a2, b2⟩
          exact e ⟨rfl, u⟩
        · rw [ite_eq_right a1, zero_mul]
    -- The list of the subcube through x is long enough, so it contains x once if x is an error, and otherwise never.
    have few : #{τ | restrictToSubcube G (T al be) x τ = 1} ≤ 2 ^ La := by
      refine le_trans (card_le_card fun y hy => ?_) (hT al be x)
      have hy := (mem_filter.1 hy).2
      unfold restrictToSubcube at hy
      by_cases g : ∀ c ∉ G, y c = x c
      · rw [ite_eq_left g] at hy; exact mem_filter.2 ⟨mem_univ _, g, hy⟩
      · rw [ite_eq_right g] at hy; exact absurd hy (by decide)
    have v := hl _ few x
    have v' : restrictToSubcube G (T al be) x x = T al be x := ite_eq_left fun _ _ => rfl
    rw [Finset.sum_apply, Finset.sum_congr rfl fun ξ _ => one ξ, Fintype.sum_prod_type, Finset.sum_comm, ← v', v]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.sum_ite_eq', mem_univ, ite_true]
  -- Merge the products. Each sum of factors ignores its side of the cut.
  refine ⟨fun al x => (∑ ξ, p al ξ) (zeroOn D₀ x), fun be x => (∑ ξ, q be ξ) (zeroOn D₀ x),
    fun al => Bl.comp_zeroOn ?_ _, fun be => Bl.comp_zeroOn ?_ _, fun al be => ?_⟩
  · exact Submodule.sum_mem _ fun ξ _ => matchesListedError_blind d _ fun c hc => .inl (mem_sdiff.1 hc)
  · exact Submodule.sum_mem _ fun ξ _ => matchesListedError_blind d _ fun c hc =>
      .inl ⟨(mem_inter.1 hc).1, not_not.2 (mem_inter.1 hc).2⟩
  -- Both factors of a cross term ignore the columns in the second part of one partition and the first of the other.
  · have m : T al be + (∑ ξ, p al ξ) * (∑ ξ, q be ξ) ∈ Keys.Node.thin ∅ (fun _ : Unit => G) (fun _ => col) t := by
      rw [dg al be]
      refine merged_product_of_cross_terms _ _ _ fun i j ne => ?_
      obtain ⟨U, cU, hU⟩ := hC i j ne 1 0
      refine Keys.Node.mem_thin () cU (Bl.mul (matchesListedError_blind d _ fun c hc => .inr ⟨(mem_filter.1 hc).1, ?_⟩)
        (matchesListedError_blind d _ fun c hc => .inr ⟨(mem_filter.1 hc).1, ?_⟩))
      · rw [(hU _ (mem_filter.1 hc).2).1]; decide
      · exact not_not.2 (hU _ (mem_filter.1 hc).2).2
    exact Keys.Node.comp_zeroOn_mem_thin m D₀

end NoisyParity
