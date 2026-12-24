import Shared.Algebra.Groups.Actions
import Shared.Algebra.Groups.Subgroups

/-!
# Bounds on the index of a subgroup

A preimage has no larger index, the index of the normal core divides a factorial, and a chain of subgroups of a finite group
has logarithmic length.
-/

namespace Subgroup

variable {G G' : Type*} [Group G] [Group G'] {H K L : Subgroup G}

theorem relIndex_mul_card (h : H ≤ K) : H.relIndex K * Nat.card H = Nat.card K := by
  rw [← Nat.card_congr (subgroupOfEquivOfLe h).toEquiv]; exact index_mul_card _

/-! ## Finite index -/

theorem index_pos [h : H.FiniteIndex] : 0 < H.index := Nat.pos_of_ne_zero h.1

theorem relIndex_le_index [H.FiniteIndex] : H.relIndex K ≤ H.index :=
  (relIndex_le_of_le_right le_top (H.relIndex_top_right.trans_ne index_pos.ne')).trans_eq H.relIndex_top_right

instance finiteIndex_comap [H.FiniteIndex] (f : G' →* G) : (H.comap f).FiniteIndex :=
  ⟨(H.index_comap f).trans_ne (index_pos (H := H.subgroupOf f.range)).ne'⟩

theorem index_comap_le [H.FiniteIndex] (f : G' →* G) : (H.comap f).index ≤ H.index :=
  (H.index_comap f).trans_le relIndex_le_index

theorem index_inf : (H ⊓ K).index = H.relIndex K * K.index := by
  rw [← relIndex_mul_index inf_le_right, inf_relIndex_right]

/-! ## The normal core -/

theorem mem_normalCore {x : G} : x ∈ H.normalCore ↔ ∀ g, g * x * g⁻¹ ∈ H := Iff.rfl

theorem index_normalCore_dvd_factorial [H.FiniteIndex] : H.normalCore.index ∣ H.index.factorial := by
  classical
  have := Fintype.ofFinite (G ⧸ H)
  rw [normalCore_eq_ker, index_ker, index, Nat.card_eq_fintype_card (α := G ⧸ H), ← Fintype.card_perm, ← Nat.card_eq_fintype_card]
  exact card_subgroup_dvd_card _

/-! ## Chains of subgroups -/

theorem two_mul_card_le_of_lt [Finite K] (h : H < K) : 2 * Nat.card H ≤ Nat.card K := by
  have e := relIndex_mul_card h.le
  have h0 : H.relIndex K ≠ 0 := left_ne_zero_of_mul (e.trans_ne Nat.card_pos.ne')
  have h1 : H.relIndex K ≠ 1 := mt relIndex_eq_one.1 h.not_ge
  exact e ▸ Nat.mul_le_mul_right _ (by omega)

/-- A strictly increasing chain of subgroups of `G` has at most `log₂ |G|` steps. -/
theorem two_pow_le_card_of_chain [Finite G] (H : ℕ → Subgroup G) (n : ℕ) (h : ∀ i < n, H i < H (i + 1)) :
    2 ^ n ≤ Nat.card (H n) := by
  induction n with
  | zero => exact Nat.card_pos
  | succ n ih =>
    have := ih fun i hi => h i (by omega)
    have := two_mul_card_le_of_lt (h n (by omega))
    omega

/-- Every generating set of a finite group `H` contains one of size at most `log₂ |H|`. -/
theorem exists_finset_closure_eq [Finite G] (S : Set G) :
    ∃ T : Finset G, ↑T ⊆ S ∧ closure (T : Set G) = closure S ∧ 2 ^ T.card ≤ Nat.card (closure S) := by
  classical
  obtain ⟨S, rfl⟩ := S.toFinite.exists_finset_coe
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, subset_rfl, rfl, Nat.card_pos⟩
  | insert g S hg ih =>
    obtain ⟨T, hT, e, hc⟩ := ih
    have hS : (S : Set G) ⊆ ↑(insert g S) := by simp
    rcases (closure_mono hS).eq_or_lt with h | h
    · exact h ▸ ⟨T, hT.trans hS, e, hc⟩
    refine ⟨insert g T, by simpa only [Finset.coe_insert] using Set.insert_subset_insert hT, ?_, ?_⟩
    · simp only [Finset.coe_insert, Set.insert_eq, closure_union, e]
    · have := two_mul_card_le_of_lt h
      rw [Finset.card_insert_of_notMem fun h => hg (hT h)]
      omega

end Subgroup
