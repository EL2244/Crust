import GraphIsomorphism.Halving.Pairs
import GraphIsomorphism.Luks.Partitions

/-!
# The fifth guess

Fix one more point `v` of a regular coloring. Either this splits the points into small classes, or one color `k`
dominates. The other pairs then form a graph of small degree. It is a disjoint union of cliques, or else the neighbors
of `v` serve as coordinates that split the remaining points into small classes.
-/

noncomputable section

namespace GraphIsomorphism

open Finset

variable {V C : Type} [Fintype V] [DecidableEq V] [DecidableEq C] {c : V → V → C} {S : Set V} {k : C}
  {a b v : V} {h : ℕ}

/-- The points to which `a` is not joined by the color `k`. For a dominant color, these are `a` itself, its neighbors in
the graph, and the fixed points. -/
def around (c : V → V → C) (k : C) (a : V) : Finset V := {b | c a b ≠ k}

omit [DecidableEq V] in
@[simp] theorem mem_around : b ∈ around c k a ↔ c a b ≠ k := by simp [around]

/-- Case 1: the color classes over `v` are small. -/
def SmallClasses (h : ℕ) (c : V → V → C) (v : V) : Prop := ∀ z, #(block univ (fun b => c v b) z) ≤ h

/-- Case 2: the points fall into few cliques, which are small. -/
def Cliques (h : ℕ) (c : V → V → C) (k : C) : Prop :=
  #(univ.image fun a => around c k a) ≤ h ∧ ∀ z, #(block univ (fun a => around c k a) z) ≤ h

/-- Case 3: the set `D` is small, and few other points have the same colors towards `D`. -/
def Coordinates (h : ℕ) (c : V → V → C) (D : Finset V) : Prop :=
  #D ≤ h ∧ ∀ b, b ∉ D → #{b' | ∀ a ∈ D, c a b' = c a b} ≤ h

namespace Regular

variable (reg : Regular c S)

include reg

omit [DecidableEq V] in
theorem card_color (ha : a ∈ S) (hv : v ∈ S) (k : C) : #{b | c a b = k} = #{b | c v b = k} := by
  simpa [← Set.ncard_coe_finset] using reg.degree a ha v hv k

/-- What is known about a color of degree more than `h`. -/
structure Dominant (c : V → V → C) (S : Set V) (h : ℕ) (k : C) : Prop where
  mem {a b : V} : c a b = k → a ∈ S ∧ b ∈ S ∧ a ≠ b
  symm {a b : V} : c a b = k → c b a = k
  exists_eq : ∀ a ∈ S, ∃ b, c a b = k
  small : ∀ a ∈ S, #(around c k a) ≤ h

/-- A color of more than half the degree is symmetric, and the other pairs form a graph of small degree. -/
theorem dominant (half : Fintype.card V ≤ 2 * h) (hv : v ∈ S) (many : h < #{b | c v b = k}) : Dominant c S h k := by
  classical
  have pos : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
  have mem {a b} (eq : c a b = k) : a ∈ S ∧ b ∈ S ∧ a ≠ b := by
    obtain ⟨z, hz, z', hz', ne⟩ := one_lt_card.1 (show 1 < #{b | c v b = k} by omega)
    have e := eq.trans (mem_filter.1 hz).2.symm
    have := reg.pattern e
    have := reg.pattern (eq.trans (mem_filter.1 hz').2.symm)
    have := reg.pattern (reg.reverse e)
    grind
  refine ⟨mem, fun {a b} eq => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · -- More than half of the pairs have this color, so some pair has it in both directions.
    let E : Finset (V × V) := {p | c p.1 p.2 = k}
    let T : Finset V := {a | a ∈ S}
    obtain ⟨p, hp⟩ : (E ∩ E.image Prod.swap).Nonempty := by
      have big : #T * h < #E := calc
        _ = ∑ _a ∈ T, h := by simp
        _ < ∑ a ∈ T, #{b | c a b = k} :=
          sum_lt_sum_of_nonempty ⟨v, by simpa [T]⟩ fun a ha => reg.card_color (mem_filter.1 ha).2 hv k ▸ many
        _ ≤ ∑ a, #{b | c a b = k} := sum_le_sum_of_subset (subset_univ _)
        _ = #E := by simp only [E, card_filter, Fintype.sum_prod_type]
      refine inter_nonempty_of_card_lt_card_add_card (s := T ×ˢ T) (fun p hp => by simp [T, mem (mem_filter.1 hp).2])
        (image_subset_iff.2 fun p hp => by simp [T, mem (mem_filter.1 hp).2]) ?_
      rw [card_product, card_image_of_injective _ Prod.swap_injective]
      linarith [Nat.mul_le_mul_left #T ((card_le_univ T).trans half)]
    obtain ⟨q, hq, rfl⟩ := mem_image.1 (mem_inter.1 hp).2
    exact (reg.reverse (eq.trans (mem_filter.1 hq).2.symm)).trans (mem_filter.1 (mem_inter.1 hp).1).2
  · obtain ⟨b, hb⟩ := card_pos.1 (show 0 < #{b | c a b = k} by rw [reg.card_color ha hv]; omega)
    exact ⟨b, (mem_filter.1 hb).2⟩
  · have all : #{b | c a b = k} + #(around c k a) = Fintype.card V := card_filter_add_card_filter_not _
    rw [reg.card_color ha hv] at all
    omega

/-- If nonadjacent points have no common neighbor, the graph is a disjoint union of cliques. -/
theorem cliques (half : Fintype.card V ≤ 2 * h) (hv : v ∈ S) (dom : Dominant c S h k)
    (trans : ∀ a b, c a b = k → ∀ w ∈ S, c a w ≠ k → c w b = k) : Cliques h c k := by
  have self (a : V) : a ∈ around c k a := mem_around.2 fun eq => (dom.mem eq).2.2 rfl
  have fixed (a : V) : around c k a = univ ↔ a ∉ S := by
    simp only [eq_univ_iff_forall, mem_around]
    exact ⟨fun no ha => (dom.exists_eq a ha).elim no, fun no b eq => no (dom.mem eq).1⟩
  constructor
  · -- Every clique has at least two points.
    have two : ∀ X ∈ (univ.image (around c k)).erase univ, 2 ≤ #{a | around c k a = X} := fun X hX => by
      obtain ⟨ne, hX⟩ := mem_erase.1 hX
      obtain ⟨a, -, rfl⟩ := mem_image.1 hX
      have ha : a ∈ S := not_not.1 (mt (fixed a).2 ne)
      obtain ⟨a', ha', b', hb', ne, other⟩ := reg.differ k
      obtain ⟨b, hb⟩ := card_pos.1 ((card_pos.2 ⟨b', by simp⟩).trans_eq (reg.card_color ha' ha (c a' b')))
      have eq : c a b = c a' b' := (mem_filter.1 hb).2
      have hb : b ∈ S := not_not.1 fun no => no ((reg.pattern eq).2 no ▸ hb')
      refine one_lt_card.2 ⟨a, by simp, b, mem_filter.2 ⟨mem_univ _, Finset.ext fun z => ?_⟩,
        mt (reg.pattern eq).1.1 ne⟩
      rw [← eq] at other
      rw [mem_around, mem_around]
      exact not_congr ⟨fun e => trans b z e a ha (mt dom.symm other), fun e => trans a z e b hb other⟩
    have := calc #(univ.image (around c k)) * 2
      _ = ∑ _X ∈ univ.image (around c k), 2 := by simp
      _ ≤ ∑ X ∈ univ.image (around c k), (#{a | around c k a = X} + if X = univ then 1 else 0) :=
          sum_le_sum fun X hX => by
        split
        · exact Nat.succ_le_succ (card_pos.2 ((mem_image.1 hX).imp fun _ h => mem_filter.2 h))
        · exact two X (mem_erase.2 ⟨‹_›, hX⟩)
      _ ≤ Fintype.card V + 1 := by
        rw [sum_add_distrib, sum_ite_eq']
        exact Nat.add_le_add (card_eq_sum_card_image ..).ge (by split <;> omega)
    change #(univ.image (around c k)) ≤ h
    omega
  -- Every clique is small.
  intro z
  by_cases hz : z ∈ S
  · exact (card_le_card fun a ha => (mem_block.1 ha).2 ▸ self a).trans (dom.small z hz)
  · refine (card_le_card fun a ha => mem_around.2 fun eq => ?_).trans (dom.small v hv)
    exact (fixed a).1 ((mem_block.1 ha).2.trans ((fixed z).2 hz)) (dom.mem eq).2.1

/-- The three cases in the proof of Theorem 12.1. -/
theorem three_cases (half : Fintype.card V ≤ 2 * h) (hv : v ∈ S) :
    SmallClasses h c v ∨ ∃ z, Cliques h c (c v z) ∨ Coordinates h c (around c (c v z) v) := by
  refine or_iff_not_imp_left.2 fun no => (not_forall.1 no).imp fun z many => ?_
  have dom := reg.dominant (k := c v z) half hv (not_le.1 many)
  by_cases trans : ∀ a b, c a b = c v z → ∀ w ∈ S, c a w ≠ c v z → c w b = c v z
  · exact .inl (reg.cliques half hv dom trans)
  -- One nonadjacent pair has a common neighbor, so all have. Points with the same coordinates then share a neighbor.
  push Not at trans
  obtain ⟨a, b, eq, w, hw, left, right⟩ := trans
  refine .inr ⟨dom.small v hv, fun b' hb' => ?_⟩
  obtain ⟨w', e, e'⟩ := reg.triangle (eq.trans (not_not.1 (mt mem_around.2 hb')).symm) w
  have hw' : w' ∈ S := not_not.1 fun no => no ((reg.pattern e.symm).2 no ▸ hw)
  refine (card_le_card fun x hx => mem_around.2 ?_).trans (dom.small w' hw')
  rwa [(mem_filter.1 hx).2 w' (mem_around.2 (e ▸ left)), ← e']

end Regular

end GraphIsomorphism
