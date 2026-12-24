import MirrorTheory.Systems.Numbering
import MirrorTheory.Systems.HeadStart
/-!
# Thrown rigid sets are random sets in the sense of Section 3

All the corollaries apply the theorems on random sets in the same way, so we set this up once. The points are divided into
classes `C`, each class lands in its own copy of the group, and `G` acts on `G × C` in the first coordinate.
-/
noncomputable section
open Finset
open Fintype (card)

namespace MirrorTheory
variable {G V ι C : Type} [Group G] [DecidableEq G] [DecidableEq C]

/-- The places of the points `A` after translation by `g`, each in the copy of the group that belongs to its class. -/
def Glued.place (X : Glued G V ι) (cls : V → C) (A : Finset V) (g : G) : Finset (G × C) :=
  A.image fun a => (g * X.offset a, cls a)

variable [Fintype G] [Fintype V] [DecidableEq ι]

variable (G V ι C) in
/-- Rigid sets with classes and forbidden values `F`. A set of `n` points satisfies (Intersection) and (Codegree) with the
parameter `w n`. -/
structure Throws extends Glued G V ι where
  cls : V → C
  F : Finset G
  w : ℕ → ℝ
  w₀ : ℝ
  nonDegenerate : ∀ a b, part a = part b → cls a = cls b → offset a = offset b → a = b
  two_le_w : ∀ n, 2 ≤ n → 2 ≤ w n
  w_mono : Monotone w
  w_le : ∀ j, w #(toGlued.points j) ≤ w₀
  intersection : ∀ i j, i ≠ j → 2 ≤ #(toGlued.points i) → 2 ≤ #(toGlued.points j) → ∀ g h,
    #(toGlued.place cls (toGlued.points i) g ∩ toGlued.place cls (toGlued.points j) h) ≤ w #(toGlued.points i)
  codegree : ∀ i, 2 ≤ #(toGlued.points i) → ∀ x y, x ≠ y →
    #{g | x ∈ toGlued.place cls (toGlued.points i) g ∧ y ∈ toGlued.place cls (toGlued.points i) g} ≤ w #(toGlued.points i)

/-- Whatever the shapes are, the two hypotheses hold with `w n = n`. -/
def Glued.throws (X : Glued G V ι) (cls : V → C) (F : Finset G) {ξ : ℕ} (hξ : ∀ j, #(X.points j) ≤ ξ)
    (hX : ∀ a b, X.part a = X.part b → cls a = cls b → X.offset a = X.offset b → a = b) : Throws G V ι C where
  toGlued := X
  cls := cls
  F := F
  w n := n
  w₀ := ξ
  nonDegenerate := hX
  two_le_w n h := by exact_mod_cast h
  w_mono := Nat.mono_cast
  w_le j := Nat.cast_le.2 (hξ j)
  intersection _ _ _ _ _ _ _ := Nat.cast_le.2 ((card_le_card inter_subset_left).trans card_image_le)
  codegree i _ x _ _ := Nat.cast_le.2 <| card_le_card_of_surjOn (fun a => x.1 * (X.offset a)⁻¹) fun g hg => by
    obtain ⟨a, ha, rfl⟩ := mem_image.1 (mem_filter.1 hg).2.1
    exact ⟨a, ha, mul_inv_cancel_right _ _⟩

namespace Throws

/-- Translation in every copy of the group at once. -/
scoped instance (priority := high) translate : MulAction G (G × C) where
  smul g x := (g * x.1, x.2)
  one_smul x := Prod.ext (one_mul x.1) rfl
  mul_smul g h x := Prod.ext (mul_assoc g h x.1) rfl

variable (T : Throws G V ι C) (O : T.Numbering)

/-- Points of one class have different values, and no value is forbidden. -/
def Valid (P : V → G) : Prop := (∀ a b, T.cls a = T.cls b → P a = P b → a = b) ∧ ∀ a, P a ∉ T.F

variable [Fintype C]

/-- The set `B_j` when the `j`-th translation is `g`. -/
def set (j : ℕ) (g : G) : Finset (G × C) := if j = 0 then T.F ×ˢ univ else T.place T.cls (O.block j) g

theorem valid_of_disjoint {g : Fin (O.k' + 1) → G}
    (h : Pairwise fun i j : Fin (O.k' + 1) => Disjoint (T.set O i (g i)) (T.set O j (g j))) : T.Valid (O.glued.throw g) := by
  have mem (a : V) : (O.glued.throw g a, T.cls a) ∈ T.set O (O.rank a) (g (O.rank a)) := by
    rw [set, ite_eq_right (O.rank_ne_zero a)]
    exact mem_image.2 ⟨a, O.mem_block.2 rfl, rfl⟩
  refine ⟨fun a b cls same => ?_, fun a forbidden => ?_⟩
  · have rank : O.rank a = O.rank b := by_contra fun ne => disjoint_left.1 (h ne) (mem a) (same ▸ cls ▸ mem b)
    exact T.nonDegenerate a b ((O.rank_eq_iff a b).1 rank) cls (by simpa [Glued.throw, Glued.Numbering.glued, rank] using same)
  · exact disjoint_left.1 (h (j := 0) (Fin.ne_of_val_ne (O.rank_ne_zero a))) (mem a) (by simpa [set])

/-- The forbidden values and the thrown sets, largest first. -/
def randomSets : RandomSets (G × C) C where
  orbit := Prod.snd
  N := card G
  k := O.k
  k' := O.k'
  μ j := law (T.set O j)
  count j c := if j = 0 then #T.F else #{a ∈ O.block j | T.cls a = c}
  w j := if j = 0 then T.w₀ else T.w #(O.block j)

variable {j : ℕ}

theorem orbitSize_eq (c : C) : (T.randomSets O).orbitSize c = card G := by
  rw [RandomSets.orbitSize, show ({x | (T.randomSets O).orbit x = c} : Finset (G × C)) = univ ×ˢ {c} by
    ext; simp only [mem_filter, mem_product, mem_univ, mem_singleton]; rfl]
  simp

theorem count_of_pos (hj : 1 ≤ j) (c : C) : (T.randomSets O).count j c = #{a ∈ O.block j | T.cls a = c} := ite_eq_right (by omega)

theorem w_of_pos (hj : 1 ≤ j) : (T.randomSets O).w j = T.w #(O.block j) := ite_eq_right (by omega)

theorem μ_of_pos (hj : 1 ≤ j) : (T.randomSets O).μ j = law (T.place T.cls (O.block j)) := law_congr fun _ => ite_eq_right (by omega)

theorem n_of_pos (hj : 1 ≤ j) : (T.randomSets O).n j = #(O.block j) := by
  simp only [RandomSets.n, T.count_of_pos O hj]
  exact (card_eq_sum_card_fiberwise fun _ _ => mem_univ _).symm

theorem n_zero : (T.randomSets O).n 0 = card C * #T.F := by simp [RandomSets.n, randomSets]

theorem card_filter_set (j : ℕ) (g : G) (c : C) : #{x ∈ T.set O j g | x.2 = c} = (T.randomSets O).count j c := by
  simp only [set, randomSets]
  split_ifs
  · rw [show {x ∈ T.F ×ˢ (univ : Finset C) | x.2 = c} = T.F ×ˢ ({c} : Finset C) by
      ext; simp only [mem_filter, mem_product, mem_univ, mem_singleton, and_true]]
    simp
  · rw [Glued.place, filter_image]
    refine card_image_of_injOn fun a ha b hb e => ?_
    have rank : O.rank a = O.rank b :=
      Fin.ext ((O.mem_block.1 (mem_filter.1 ha).1).trans (O.mem_block.1 (mem_filter.1 hb).1).symm)
    exact T.nonDegenerate a b ((O.rank_eq_iff a b).1 rank) (Prod.mk.inj e).2 (mul_left_cancel (Prod.mk.inj e).1)

theorem sum_count (c : C) : ∑ j ∈ Icc 1 O.k', (T.randomSets O).count j c = #{a | T.cls a = c} := by
  rw [card_eq_sum_card_fiberwise (t := Icc 1 O.k') fun a _ => O.rank_mem a]
  exact sum_congr rfl fun j hj => by rw [T.count_of_pos O (mem_Icc.1 hj).1, Glued.Numbering.block, filter_comm]

/-- If every class fits beside the forbidden values, then we are in the setting of Section 3. -/
theorem hypotheses (room : ∀ c, #T.F + #{a | T.cls a = c} ≤ card G) : (T.randomSets O).Hypotheses G where
  orbit_eq_iff x y := ⟨fun h => ⟨y.1 * x.1⁻¹, Prod.ext (inv_mul_cancel_right _ _) h⟩, by rintro ⟨g, rfl⟩; rfl⟩
  N_pos := Fintype.card_pos
  N_le c := (T.orbitSize_eq O c).ge
  fixed := ⟨_, law_const (T.F ×ˢ univ)⟩
  invariant j hj h := by
    rw [T.μ_of_pos O (mem_Icc.1 hj).1, law_map, ← law_comp (law_mul_left h) (T.place T.cls (O.block j))]
    refine law_congr fun g => ?_
    exact image_image.trans (image_congr fun a _ => Prod.ext (mul_assoc h g _).symm rfl)
  count_eq j _ B hB c := by
    obtain ⟨g, rfl⟩ := mem_support_law.1 hB
    exact T.card_filter_set O j g c
  room c := (sum_range_succ_eq_add_sum_Icc _ O.k').trans_le (by rw [sum_count, orbitSize_eq]; exact room c)
  k_le := O.k_le
  large j hj := by
    rw [T.n_of_pos O (mem_Icc.1 hj).1, T.w_of_pos O (mem_Icc.1 hj).1]
    exact ⟨O.large j hj, T.two_le_w _ (O.large j hj)⟩
  single j hj := (T.n_of_pos O (Nat.zero_lt_of_lt (mem_Ioc.1 hj).1)).trans (O.single j hj)
  n_sorted i hi j hj := by
    obtain ⟨pos, lt⟩ := mem_Ico.1 hj
    rw [T.n_of_pos O pos, T.n_of_pos O (pos.trans lt.le)]
    exact O.sorted i (hi.trans O.k_le) j hj
  w_sorted i hi j lt := by
    rw [T.w_of_pos O (Nat.zero_lt_of_lt lt)]
    obtain rfl | pos := j.eq_zero_or_pos
    · obtain ⟨a, rfl, -⟩ := O.exists_of_large (mem_Icc.2 ⟨lt, hi⟩)
      exact O.block_rank a ▸ T.w_le _
    · exact T.w_of_pos O pos ▸ T.w_mono (O.sorted i (hi.trans O.k_le) j (mem_Ico.2 ⟨pos, lt⟩))
  intersection i hi j hj := by
    obtain ⟨pos, lt⟩ := mem_Ico.1 hj
    obtain ⟨a, rfl, ha⟩ := O.exists_of_large (mem_Icc.2 ⟨pos.trans lt.le, hi⟩)
    obtain ⟨b, rfl, hb⟩ := O.exists_of_large (mem_Icc.2 ⟨pos, lt.le.trans hi⟩)
    simp only [T.μ_of_pos O pos, T.μ_of_pos O (pos.trans lt.le), T.w_of_pos O (pos.trans lt.le), O.block_rank, mem_support_law]
    rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩
    exact T.intersection _ _ (fun e => lt.ne' (congrArg _ ((O.rank_eq_iff a b).2 e))) ha hb g h
  codegree i hi x y ne := by
    obtain ⟨a, rfl, ha⟩ := O.exists_of_large hi
    rw [T.μ_of_pos O (mem_Icc.1 hi).1, T.w_of_pos O (mem_Icc.1 hi).1, O.block_rank, pr_law, pr_unif]
    exact div_le_div_of_nonneg_right (T.codegree _ ha x y ne) (Nat.cast_nonneg _)

end Throws
end MirrorTheory
