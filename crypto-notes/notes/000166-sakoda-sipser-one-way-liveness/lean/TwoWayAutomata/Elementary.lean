import TwoWayAutomata.BoolMatrix

/-!
# Products of elementary matrices (Section 3.4)

The monoid `E_H` holds every matrix that the proof uses. It is well behaved under passing to fewer lanes, and the four
letters generate it.
-/

namespace TwoWayAutomata.BoolMatrix

open Equiv

variable {H : Type}

/-- The products of permutation matrices, matrices `I + E_uv` and matrices `I - E_zz`. -/
def elementary (H : Type) : Submonoid (BoolMatrix H) :=
  .closure {A | (∃ g, perm g = A) ∨ (∃ u v, u ≠ v ∧ addEdge u v = A) ∨ ∃ z, breakLane z = A}

theorem perm_mem (g : Perm H) : perm g ∈ elementary H := Submonoid.subset_closure (.inl ⟨g, rfl⟩)

theorem addEdge_mem {u v : H} (h : u ≠ v) : addEdge u v ∈ elementary H :=
  Submonoid.subset_closure (.inr (.inl ⟨u, v, h, rfl⟩))

theorem breakLane_mem (z : H) : breakLane z ∈ elementary H := Submonoid.subset_closure (.inr (.inr ⟨z, rfl⟩))

theorem diagonal_mem [Finite H] (S : Set H) : diagonal S ∈ elementary H := by
  classical
  have broken (T : Finset H) : diagonal {x | x ∉ T} ∈ elementary H := by
    induction T using Finset.induction with
    | empty => convert one_mem (elementary H); ext ⟨x, y⟩; simp
    | insert z T _ ih => convert mul_mem (breakLane_mem z) ih; ext ⟨x, y⟩; simp; grind
  simpa using broken Sᶜ.toFinite.toFinset

theorem extend_mem [Finite H] {S : Set H} {A : BoolMatrix S} (hA : A ∈ elementary S) : A.extend ∈ elementary H := by
  classical
  induction hA using Submonoid.closure_induction with
  | one => convert diagonal_mem S; ext ⟨x, y⟩; simp; grind
  | mul A B _ _ hA hB => exact extend_mul A B ▸ mul_mem hA hB
  | mem A hA =>
    obtain ⟨g, rfl⟩ | ⟨u, v, huv, rfl⟩ | ⟨z, rfl⟩ := hA
    · convert mul_mem (diagonal_mem S) (perm_mem (Perm.ofSubtype g))
      ext ⟨x, y⟩
      by_cases hx : x ∈ S
      · simp only [mem_extend, mem_perm, mem_mul, mem_diagonal, hx, and_true, exists_eq_left', exists_true_left,
          Perm.ofSubtype_apply_of_mem g hx, Subtype.ext_iff]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ (g _).2, h⟩⟩
      · simp [hx]
    · convert mul_mem (diagonal_mem S) (addEdge_mem (Subtype.coe_injective.ne huv))
      ext ⟨x, y⟩; simp only [mem_extend, mem_addEdge, mem_mul, mem_diagonal, Subtype.ext_iff]; grind
    · convert mul_mem (diagonal_mem S) (breakLane_mem z.1)
      ext ⟨x, y⟩; simp only [mem_extend, mem_breakLane, mem_mul, mem_diagonal, ne_eq, Subtype.ext_iff]; grind

/-! ## The four letters -/

/-- The rotation and a swap generate the symmetric group, even as a monoid. -/
theorem closure_rotation_swap {h : ℕ} [NeZero h] (hh : 2 ≤ h) : Submonoid.closure {finRotate h, swap 0 1} = ⊤ := by
  have := Perm.closure_cycle_adjacent_swap (isCycle_finRotate_of_le hh) (support_finRotate_of_le hh) 0
  rw [finRotate_apply, zero_add] at this
  rw [← Subgroup.closure_toSubmonoid_of_finite, this, Subgroup.top_toSubmonoid]

/-- A monoid that contains the four letters contains every product of elementary matrices. -/
theorem elementary_le {h : ℕ} [NeZero h] (hh : 2 ≤ h) {M : Submonoid (BoolMatrix (Fin h))} (hM : fourLetters h ⊆ M) :
    elementary (Fin h) ≤ M := by
  simp only [fourLetters, Set.insert_subset_iff, Set.singleton_subset_iff] at hM
  obtain ⟨hswap, hrot, hedge, hbreak⟩ := hM
  have hperm (g : Perm (Fin h)) : perm g ∈ M := by
    induction g using Submonoid.dense_induction _ (closure_rotation_swap hh) with
    | mem g hg => obtain rfl | rfl := hg <;> assumption
    | one => exact M.one_mem
    | mul g g' hg hg' => exact perm_mul g g' ▸ mul_mem hg' hg
  have hconj (g : Perm (Fin h)) {A} (hA : A ∈ M) : perm g⁻¹ * A * perm g ∈ M := mul_mem (mul_mem (hperm _) hA) (hperm _)
  refine Submonoid.closure_le.2 ?_
  rintro _ (⟨g, rfl⟩ | ⟨u, v, huv, rfl⟩ | ⟨z, rfl⟩)
  · exact hperm g
  · have : (0 : Fin h) ≠ 1 := by simp [Fin.ext_iff, Nat.mod_eq_of_lt hh]
    obtain ⟨g, hg⟩ := exists_conj_addEdge this huv
    exact hg ▸ hconj g hedge
  · have := hconj (swap 0 z) hbreak
    rwa [conj_breakLane, swap_apply_left] at this

/-- Over an alphabet that has the four letters, every product of elementary matrices is the product of a word. -/
theorem exists_word {α : Type} {h : ℕ} [NeZero h] (hh : 2 ≤ h) (layer : α → BoolMatrix (Fin h))
    (four : fourLetters h ⊆ Set.range layer) {A : BoolMatrix (Fin h)} (hA : A ∈ elementary (Fin h)) :
    ∃ w : List α, (w.map layer).prod = A := by
  obtain ⟨w, rfl⟩ := FreeMonoid.mrange_lift layer ▸ elementary_le hh (four.trans Submonoid.subset_closure) hA
  exact ⟨w.toList, (FreeMonoid.lift_apply layer w).symm⟩

end TwoWayAutomata.BoolMatrix
