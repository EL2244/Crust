import MappingClasses.Periodic.Moves.Basis

/-!
# Standard systems of generators, and the moves between them

The fundamental group of an orbifold with a boundary circle has a basis in which that circle is a product of *blocks*.
There is a commutator for each handle, and a single letter for each *hole*, that is, for each cone point or further
puncture. We call such a basis a *standard system*. If we picture a handle as a tube, its commutator is the product of
the loops around its two *feet*. A hole counts as a single foot, so that we can treat both kinds of block alike.

A Dehn twist or a half twist takes a standard system to another one. We check this for the four moves that we need, by
writing each as a sequence of Nielsen transformations.
-/

noncomputable section

namespace MappingClasses

open Subgroup

namespace Moves

variable {G : Type} [Group G]

/-- A handle `b a b⁻¹ a⁻¹` if `order = none`, and otherwise a hole `b a b⁻¹`. In that case `a` is the mark of the hole,
`b` is the path to it, and the order is `0` for a puncture. -/
structure Block (G : Type) where
  order : Option ℕ
  a : G
  b : G

namespace Block

variable (X : Block G) (v : G)

/-- The loop around the hole, or around one foot of the handle. -/
def foot : G := X.b * X.a * X.b⁻¹

/-- The first letter of a block runs along the handle, or around the hole. -/
def first : G × ℕ := match X.order with | none => (X.b, 0) | some n => (X.foot, n)

/-- The second letter is the other foot of a handle. For a hole it is trivial. -/
def second : G × ℕ := match X.order with | none => (X.a⁻¹, 0) | some _ => (1, 1)

/-- Drag the foot along the loop `v`. -/
def slide : Block G := ⟨X.order, X.a, v * X.b⟩

@[simp] theorem foot_slide : (X.slide v).foot = v * X.foot * v⁻¹ := by simp [slide, foot, mul_assoc]

@[simp] theorem second_slide : (X.slide v).second = X.second := rfl

end Block

/-- The letters of a list of blocks. -/
def letters (L : List (Block G)) : List (G × ℕ) := L.flatMap fun X => [X.first, X.second]

/-- The loop around a list of blocks. -/
def boundary (L : List (Block G)) : G := (L.map fun X => X.foot * X.second.1).prod

variable {K : Subgroup G} {X Y : Block G} {A B L L' M : List (Block G)} {a b d v : G} {n : ℕ}

@[simp] theorem boundary_cons : boundary (X :: L) = X.foot * X.second.1 * boundary L := by simp [boundary]

@[simp] theorem boundary_append : boundary (A ++ B) = boundary A * boundary B := by simp [boundary]

theorem forall_mem_letters {p : G × ℕ → Prop} : (∀ x ∈ letters L, p x) ↔ ∀ X ∈ L, p X.first ∧ p X.second := by
  simp only [letters, List.forall_mem_flatMap, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]

theorem mem_letters (h : X ∈ L) : X.first ∈ letters L ∧ X.second ∈ letters L := forall_mem_letters.1 (fun _ => id) X h

theorem foot_mem (h : X ∈ L) : X.foot ∈ span (letters L) := by
  have first := mem_span (mem_letters h).1
  have second := mem_span (mem_letters h).2
  obtain ⟨_ | n, a, b⟩ := X
  exacts [mul_mem (mul_mem first (inv_mem_iff.1 second)) (inv_mem first), first]

theorem boundary_mem (h : M ⊆ L) : boundary M ∈ span (letters L) :=
  list_prod_mem (List.forall_mem_map.2 fun _ mem => mul_mem (foot_mem (h mem)) (mem_span (mem_letters (h mem)).2))

theorem IsBasis.reorder (h : IsBasis K (letters L)) (perm : L.Perm L') : IsBasis K (letters L') :=
  h.perm (perm.flatMap_right _)

/-- A foot may be dragged along any word in the other letters. -/
theorem IsBasis.slide (h : IsBasis K (letters (A ++ X :: B))) (hv : v ∈ span (X.second :: letters (A ++ B))) :
    IsBasis K (letters (A ++ X.slide v :: B)) := by
  refine .reorder ?_ List.perm_middle.symm
  have front : IsBasis K (X.first :: X.second :: letters (A ++ B)) := h.reorder List.perm_middle
  show IsBasis K ((X.slide v).first :: X.second :: letters (A ++ B))
  obtain ⟨_ | n, a, b⟩ := X
  · simpa only [mul_one] using! IsBasis.mul_mul front hv (one_mem _)
  · simpa only [← Block.foot_slide] using! IsBasis.conj front hv

/-- The blocks form a standard system of generators of `K`, with the boundary `d`. -/
structure IsSystem (K : Subgroup G) (L : List (Block G)) (d : G) : Prop where
  isBasis : IsBasis K (letters L)
  boundary_eq : boundary L = d

namespace IsSystem

theorem boundary_mem (h : IsSystem K L d) (sub : M ⊆ L) : boundary M ∈ K := h.isBasis.eq_span ▸ Moves.boundary_mem sub

/-- A hole can be moved past other blocks. -/
theorem pull (h : IsSystem K (A ++ M ++ ⟨some n, a, b⟩ :: B) d) :
    IsSystem K (A ++ ⟨some n, a, boundary M * b⟩ :: (M ++ B)) d where
  isBasis := (h.isBasis.slide (v := boundary M) (le_adjoin (Moves.boundary_mem (by simp)))).reorder <| by
    rw [List.append_assoc]
    exact List.perm_middle.append_left A
  boundary_eq := by simp [← h.boundary_eq, Block.foot, Block.second, mul_assoc]

/-- The twist about one foot. -/
theorem twist (h : IsSystem K (A ++ X :: B) d) : IsSystem K (A ++ ⟨X.order, X.a, X.b * X.a⟩ :: B) d := by
  have foot : Block.foot ⟨X.order, X.a, X.b * X.a⟩ = X.foot := by simp [Block.foot, mul_assoc]
  refine ⟨.reorder ?_ List.perm_middle.symm, by simp [← h.boundary_eq, foot, Block.second]⟩
  have front : IsBasis K (X.first :: X.second :: letters (A ++ B)) := h.isBasis.reorder List.perm_middle
  show IsBasis K (Block.first ⟨X.order, X.a, X.b * X.a⟩ :: X.second :: letters (A ++ B))
  obtain ⟨_ | n, a, b⟩ := X
  · simpa only [one_mul] using! IsBasis.mul_mul (v := a) front (one_mem _) (inv_mem_iff.1 mem_adjoin)
  · simpa only [Block.first, foot] using front

/-- The twist about the curve that runs lengthwise over a handle. -/
theorem shear (h : IsSystem K (A ++ ⟨none, a, b⟩ :: B) d) : IsSystem K (A ++ ⟨none, a * b, b⟩ :: B) d := by
  refine ⟨.reorder (.perm ?_ (.swap ..)) List.perm_middle.symm,
    by simp [← h.boundary_eq, Block.foot, Block.second, mul_assoc]⟩
  have front : IsBasis K ((a⁻¹, 0) :: (b, 0) :: letters (A ++ B)) :=
    (h.isBasis.reorder List.perm_middle).perm (.swap ..)
  simpa only [mul_one, ← mul_inv_rev] using! front.mul_mul (inv_mem mem_adjoin) (one_mem _)

/-- The twist about a curve around two feet drags each of them once around the other. -/
theorem twist_pair (h : IsSystem K (A ++ X :: (M ++ Y :: B)) d) : ∃ v w : G,
    IsSystem K (A ++ X.slide (v * Y.a * v⁻¹) :: (M ++ Y.slide (w * X.a * w⁻¹) :: B)) d := by
  obtain ⟨N, hN⟩ : ∃ N, N = X.second.1 * boundary M := ⟨_, rfl⟩
  obtain ⟨Y', hY⟩ : ∃ Y', Y' = Y.slide (N⁻¹ * X.foot * N) := ⟨_, rfl⟩
  have first : IsBasis K (letters (A ++ X :: (M ++ Y' :: B))) := by
    have mem : X ∈ (A ++ X :: M) ++ B := by simp
    have between : N ∈ _ := hN ▸ mul_mem (mem_span (mem_letters mem).2) (Moves.boundary_mem (M := M) (by grind))
    simpa [hY] using IsBasis.slide (X := Y) (K := K) (by simpa using h.isBasis)
      (le_adjoin (mul_mem (mul_mem (inv_mem between) (foot_mem mem)) between))
  have between : N ∈ span (X.second :: letters (A ++ (M ++ Y' :: B))) :=
    hN ▸ mul_mem mem_adjoin (le_adjoin (Moves.boundary_mem (by simp)))
  have second := first.slide (mul_mem (mul_mem between (le_adjoin (foot_mem (X := Y') (by simp)))) (inv_mem between))
  refine ⟨N * Y'.b, N⁻¹ * X.b, ?_, ?_⟩
  · simpa [hY, Block.foot, Block.slide, mul_assoc] using second
  · simp only [← h.boundary_eq, boundary_append, boundary_cons, Block.second_slide]
    simp [hY, hN, Block.foot, Block.slide, mul_assoc]

end IsSystem

end Moves

end MappingClasses
