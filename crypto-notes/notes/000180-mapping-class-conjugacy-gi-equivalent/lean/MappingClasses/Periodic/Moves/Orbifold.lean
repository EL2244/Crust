import MappingClasses.Periodic.Moves.Blocks

/-!
# Building an orbifold from bands

This is the classification of surfaces, in the form in which we need it. A disc has a standard system of generators, and
there still is one after a band has been attached. A band with both ends on one boundary circle splits it, and adds a
hole. A band between two boundary circles joins them, and turns a hole into a handle.
-/

noncomputable section

namespace MappingClasses

open Subgroup

namespace Moves

variable {G ι : Type} [Group G] {K : Subgroup G} {A L : List (Block G)} {C C' : List (G × ℕ)} {c c' d g t : G} {n : ℕ}

/-- The marks of the holes, with their orders. -/
def holes (L : List (Block G)) : List (G × ℕ) := L.filterMap fun X => X.order.map (X.a, ·)

/-- The blocks have the holes `C`, and the paths to them lie in `K`. -/
structure HasHoles (K : Subgroup G) (L : List (Block G)) (C : List (G × ℕ)) : Prop where
  perm : (holes L).Perm C
  mem : ∀ X ∈ L, X.b ∈ K

theorem HasHoles.hole (h : HasHoles K L C) (hg : g ∈ K) : HasHoles K (⟨some n, c, g⟩ :: L) ((c, n) :: C) :=
  ⟨h.perm.cons _, List.forall_mem_cons.2 ⟨hg, h.mem⟩⟩

theorem HasHoles.handle (h : HasHoles K L C) (hg : g ∈ K) : HasHoles K (⟨none, c, g⟩ :: L) C :=
  ⟨h.perm, List.forall_mem_cons.2 ⟨hg, h.mem⟩⟩

theorem HasHoles.adjoin (h : HasHoles K L C) : HasHoles (adjoin K t) L C := ⟨h.perm, fun X hX => le_adjoin (h.mem X hX)⟩

/-- Any hole can be brought to the front. -/
theorem IsSystem.exists_front (h : IsSystem K (A ++ L) d) (has : HasHoles K L ((c, n) :: C)) :
    ∃ u ∈ K, ∃ L', HasHoles K L' C ∧ IsSystem K (A ++ ⟨some n, c, u⟩ :: L') d := by
  obtain ⟨⟨_ | n, c, u⟩, mem, ⟨⟩⟩ := List.mem_filterMap.1 (has.perm.mem_iff.2 List.mem_cons_self)
  obtain ⟨M, B, rfl⟩ := List.append_of_mem mem
  rw [← List.append_assoc] at h
  exact ⟨_, mul_mem (h.boundary_mem (M := M) (by simp)) (has.mem _ mem), M ++ B,
    ⟨((List.perm_middle.symm.filterMap _).trans has.perm).cons_inv, fun X hX => has.mem X (by grind)⟩, h.pull⟩

/-- `K` has a standard system with the holes `C`, whose boundary runs around one more puncture, with the mark `c`. -/
def Bounds (K : Subgroup G) (c : G) (C : List (G × ℕ)) : Prop :=
  ∃ u ∈ K, ∃ L, HasHoles K L C ∧ IsSystem K L (u * c⁻¹ * u⁻¹)

theorem Bounds.perm (perm : C.Perm C') : Bounds K c C → Bounds K c C' :=
  fun ⟨u, hu, L, has, h⟩ => ⟨u, hu, L, ⟨has.perm.trans perm, has.mem⟩, h⟩

theorem Bounds.exists_front : Bounds K c ((c', n) :: C) →
    ∃ u ∈ K, ∃ v ∈ K, ∃ L, HasHoles K L C ∧ IsSystem K (⟨some n, c', v⟩ :: L) (u * c⁻¹ * u⁻¹) :=
  fun ⟨u, hu, _, has, h⟩ => ⟨u, hu, h.exists_front (A := []) has⟩

theorem isSystem_hole_iff : IsSystem K (⟨some n, c, g⟩ :: L) d ↔
    IsBasis K ((g * c * g⁻¹, n) :: letters L) ∧ g * c * g⁻¹ * boundary L = d := by
  have eq : boundary (⟨some n, c, g⟩ :: L) = g * c * g⁻¹ * boundary L := by simp [Block.foot, Block.second]
  exact ⟨fun h => ⟨IsBasis.one_cons_iff.1 (h.isBasis.perm (.swap ..)), eq ▸ h.boundary_eq⟩,
    fun h => ⟨(IsBasis.one_cons_iff.2 h.1).perm (.swap ..), eq.trans h.2⟩⟩

/-- The boundary can change places with another puncture. -/
theorem Bounds.exchange (h : Bounds K c ((c', 0) :: C)) : Bounds K c' ((c, 0) :: C) := by
  obtain ⟨u, hu, v, hv, L, has, h⟩ := h.exists_front
  obtain ⟨basis, eq⟩ := isSystem_hole_iff.1 h
  obtain rfl : c = (u⁻¹ * (v * c' * v⁻¹ * boundary L) * u)⁻¹ := by rw [eq]; simp [mul_assoc]
  refine ⟨v, hv, _, has.hole (mul_mem (h.boundary_mem (M := L) (by simp)) hu),
    isSystem_hole_iff.2 ⟨?_, by simp [mul_assoc]⟩⟩
  simpa [mul_assoc] using basis.inv.mul_mul (one_mem _) (inv_mem (boundary_mem (List.Subset.refl L)))

/-- `K` is the fundamental group of an orbifold whose cone points and punctures have the marks and orders in `C`. There
is at least one puncture. -/
def IsOrbifold (K : Subgroup G) (C : List (G × ℕ)) : Prop := ∃ c C', ((c, 0) :: C').Perm C ∧ Bounds K c C'

namespace IsOrbifold

theorem perm (h : IsOrbifold K C) (perm : C.Perm C') : IsOrbifold K C' :=
  let ⟨c, C₀, perm₀, h⟩ := h; ⟨c, C₀, perm₀.trans perm, h⟩

private theorem boundary_or_hole (h : IsOrbifold K ((c, n) :: C)) :
    n = 0 ∧ Bounds K c C ∨ ∃ c₀ C₀, ((c₀, 0) :: C₀).Perm C ∧ Bounds K c₀ ((c, n) :: C₀) := by
  classical
  obtain ⟨c₀, C₀, perm, h⟩ := h
  obtain ⟨⟨⟩⟩ | mem := List.mem_cons.1 (perm.mem_iff.2 List.mem_cons_self)
  · exact .inl ⟨rfl, h.perm perm.cons_inv⟩
  · have front := List.perm_cons_erase mem
    exact .inr ⟨c₀, _, (((front.cons _).trans (.swap ..)).symm.trans perm).cons_inv, h.perm front⟩

/-- Any puncture can be taken as the boundary of a standard system. -/
theorem bounds (h : IsOrbifold K ((c, 0) :: C)) : Bounds K c C :=
  h.boundary_or_hole.elim And.right fun ⟨_, _, perm, h⟩ => h.exchange.perm perm

/-- A mark matters only up to conjugation. -/
theorem of_conj (h : IsOrbifold K ((g * c * g⁻¹, n) :: C)) (hg : g ∈ K) : IsOrbifold K ((c, n) :: C) := by
  obtain ⟨rfl, u, hu, L, has, h⟩ | ⟨c₀, C₀, perm, h⟩ := h.boundary_or_hole
  · exact ⟨c, C, .refl _, u * g, mul_mem hu hg, L, has, by simpa [mul_assoc] using h⟩
  · obtain ⟨u, hu, v, hv, L, has, h⟩ := h.exists_front
    exact ⟨c₀, (c, n) :: C₀, .trans (.swap ..) (perm.cons _), u, hu, _, has.hole (mul_mem hv hg),
      by simpa [isSystem_hole_iff, mul_assoc] using h⟩

/-- A cone point of order one is an ordinary point. -/
theorem of_one (h : IsOrbifold K ((1, 1) :: C)) : IsOrbifold K C := by
  obtain ⟨⟨⟩, -⟩ | ⟨c₀, C₀, perm, h⟩ := h.boundary_or_hole
  obtain ⟨u, hu, v, -, L, has, h⟩ := h.exists_front
  simp only [isSystem_hole_iff, mul_one, mul_inv_cancel, one_mul, IsBasis.one_cons_iff] at h
  exact ⟨c₀, C₀, perm, u, hu, L, has, h.1, h.2⟩

/-- A disc has the empty system. -/
theorem disc : IsOrbifold (⊥ : Subgroup G) [(1, 0)] :=
  ⟨1, [], .refl _, 1, one_mem _, [], ⟨.refl _, by simp⟩, rfl, by simp [boundary]⟩

/-- Splitting a hole off a boundary circle. -/
theorem split (h : IsOrbifold K ((c, 0) :: C)) (ht : Independent K t n) :
    IsOrbifold (adjoin K t) ((c * t⁻¹, 0) :: (t, n) :: C) := by
  obtain ⟨u, hu, L, has, h⟩ := h.bounds
  exact ⟨_, _, .refl _, u, le_adjoin hu, _, has.adjoin.hole (le_adjoin hu), isSystem_hole_iff.2
    ⟨adjoin_mul_mul hu (inv_mem hu) ▸ h.isBasis.cons (ht.conj hu), by simp [h.boundary_eq, mul_assoc]⟩⟩

theorem one_cons (h : IsOrbifold K ((c, 0) :: C)) : IsOrbifold K ((c, 0) :: (1, 1) :: C) := by
  simpa [adjoin, zpowers_one_eq_bot] using h.split independent_one

/-- Joining two boundary circles. -/
theorem join (h : IsOrbifold K ((c, 0) :: (c', 0) :: C)) (ht : Independent K t 0) :
    IsOrbifold (adjoin K t) ((c * (t * c' * t⁻¹), 0) :: C) := by
  obtain ⟨u, hu, v, hv, L, has, h⟩ := h.bounds.exists_front
  obtain ⟨basis, eq⟩ := isSystem_hole_iff.1 h
  refine ⟨_, _, .refl _, u, le_adjoin hu, ⟨none, (v * c' * v⁻¹)⁻¹, u * t * v⁻¹⟩ :: L,
    has.adjoin.handle (adjoin_mul_mul hu (inv_mem hv) ▸ mem_adjoin), ?_, ?_⟩
  · have := basis.cons (ht.mul_mul hu (inv_mem hv))
    rwa [adjoin_mul_mul hu (inv_mem hv), ← inv_inv (v * c' * v⁻¹)] at this
  · simp [Block.foot, Block.second, eq_inv_mul_of_mul_eq eq, mul_assoc]

end IsOrbifold

/-- The holes can be put in any order, in front of the handles. -/
theorem IsSystem.exists_sorted {l : List ι} (nodup : l.Nodup) {m : ι → G} {order : ι → ℕ} (h : IsSystem K (A ++ L) d)
    (has : HasHoles K L (l.map fun i => (m i, order i))) : ∃ (u : ι → G) (handles : List (Block G)),
      (∀ X ∈ handles, X.order = none) ∧ IsSystem K (A ++ l.map (fun i => ⟨some (order i), m i, u i⟩) ++ handles) d := by
  classical
  induction l generalizing A L with
  | nil => exact ⟨1, L, by simpa [holes] using has.perm, by simpa using h⟩
  | cons i l ih =>
    obtain ⟨v, -, L', has', h'⟩ := h.exists_front has
    rw [List.nodup_cons] at nodup
    rw [List.append_cons] at h'
    obtain ⟨u, handles, none, h''⟩ := ih nodup.2 h' has'
    refine ⟨Function.update u i v, handles, none, ?_⟩
    rw [List.map_cons, List.map_congr_left (g := fun i => ⟨some (order i), m i, u i⟩) fun j hj => by
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hj nodup.1)]]
    simpa using h''

end Moves

end MappingClasses
