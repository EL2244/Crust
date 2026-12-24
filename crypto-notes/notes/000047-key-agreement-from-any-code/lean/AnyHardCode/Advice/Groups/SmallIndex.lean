import AnyHardCode.Advice.Algorithms.Cosets
import AnyHardCode.Advice.Groups.Alternating

/-! # Subgroups of small index in an alternating group

**Lemma 11.5.** If no element of `Γ` rotates some three points, then dropping these points divides the index by at least three.
So after a few points are dropped, `Γ` rotates any three of the others. By Bochert's argument it also contains one of their
3-cycles, and then it contains them all. -/

namespace AnyHardCode.Advice
open Equiv Equiv.Perm Finset
open scoped Pointwise commutatorElement

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {Y : Finset Ω} {Γ : Subgroup (Perm Ω)} {σ : Perm Ω} {ω : ℕ}

/-- Some element of `Γ` agrees with `σ` on the points that `σ` moves. -/
def Imitates (Γ : Subgroup (Perm Ω)) (σ : Perm Ω) : Prop := ∃ γ ∈ Γ, ∀ p ∈ σ.support, γ p = σ p

/-- Let `S` be the cosets of `Γ` that contain an even permutation of the other points. If `Γ` does not imitate the 3-cycle `σ`,
then `S`, `σ S` and `σ² S` are disjoint. -/
theorem three_mul_relIndex_le (mem : σ ∈ altOn Y) (cycle : σ.IsThreeCycle) (missing : ¬Imitates Γ σ) :
    3 * Γ.relIndex (altOn (Y \ σ.support)) ≤ Γ.relIndex (altOn Y) := by
  classical
  simp only [← card_cosets]
  set S := cosets (altOn (Y \ σ.support)) Γ
  have fixes {τ p} (others : τ ∈ altOn (Y \ σ.support)) (moved : p ∈ σ.support) : τ p = p :=
    notMem_support.1 fun h => (mem_sdiff.1 ((mem_altOn.1 others).2 h)).2 moved
  have apart : _root_.Disjoint S (σ • S) := by
    simp only [Finset.disjoint_left, S, mem_smul_finset, mem_cosets]
    rintro _ ⟨τ, hτ, rfl⟩ ⟨_, ⟨τ', hτ', rfl⟩, same⟩
    refine missing ⟨τ⁻¹ * (σ * τ'), (leftCoset_eq_iff Γ).1 (by rw [mul_smul, same]), fun p moved => ?_⟩
    rw [mul_apply, mul_apply, fixes hτ' moved, fixes (inv_mem hτ) (apply_mem_support.2 moved)]
  have back : σ • σ • σ • S = S := by rw [smul_smul, smul_smul, ← pow_three', ← cycle.orderOf, pow_orderOf_eq_one, one_smul]
  have next {A B : Finset (Set (Perm Ω))} : _root_.Disjoint A B → _root_.Disjoint (σ • A) (σ • B) :=
    (disjoint_image (MulAction.injective σ)).2
  have inside : S ⊆ cosets (altOn Y) Γ := fun _ h =>
    mem_cosets.2 ((mem_cosets.1 h).imp fun _ => .imp_left (altOn_mono sdiff_subset ·))
  have stays {A} (subset : A ⊆ cosets (altOn Y) Γ) : σ • A ⊆ cosets (altOn Y) Γ := by grw [subset, invariant_cosets.smul_eq mem]
  grw [← union_subset inside (union_subset (stays inside) (stays (stays inside))),
    card_union_of_disjoint (disjoint_union_right.2 ⟨apart, by simpa only [back] using (next (next apart)).symm⟩),
    card_union_of_disjoint (next apart)]
  simp only [card_smul_finset]
  omega

/-- So `Γ` imitates all 3-cycles outside a set of logarithmic size. -/
theorem exists_imitates (Γ : Subgroup (Perm Ω)) (Y : Finset Ω) :
    ∃ Y' ⊆ Y, 2 ^ #(Y \ Y') ≤ Γ.relIndex (altOn Y) ^ 2 ∧ ∀ σ ∈ altOn Y', σ.IsThreeCycle → Imitates Γ σ := by
  induction Y using Finset.strongInduction with | _ Y ih
  by_cases! all : ∀ σ ∈ altOn Y, σ.IsThreeCycle → Imitates Γ σ
  · exact ⟨Y, subset_rfl, by simpa [Nat.one_le_iff_ne_zero] using! Subgroup.index_ne_zero_of_finite, all⟩
  obtain ⟨σ, mem, cycle, missing⟩ := all
  obtain ⟨Y', subset, few, all⟩ := ih _ (sdiff_ssubset (mem_altOn.1 mem).2 cycle.isCycle.nonempty_support)
  refine ⟨Y', subset.trans sdiff_subset, ?_, all⟩
  calc 2 ^ #(Y \ Y') ≤ 2 ^ (#((Y \ σ.support) \ Y') + #σ.support) :=
        Nat.pow_le_pow_right two_pos (sdiff_right_comm Y _ _ ▸ card_le_card_sdiff_add_card)
    _ ≤ (3 * Γ.relIndex (altOn (Y \ σ.support))) ^ 2 := by rw [cycle.card_support, pow_add, mul_pow]; omega
    _ ≤ _ := by grw [three_mul_relIndex_le mem cycle missing]

/-- **Bochert's argument.** Take a maximal set `B` that supports no element of `Γ` but the identity. It is small, so the rest
supports some `σ`. With one point that `σ` moves added to it, `B` supports some `τ`, and the commutator is a 3-cycle. -/
theorem exists_isThreeCycle (index : Γ.relIndex (altOn Y) < 2 ^ ω) (large : 2 * ω + 3 ≤ #Y) :
    ∃ σ ∈ Γ ⊓ altOn Y, σ.IsThreeCycle := by
  have small (B) (subset : B ⊆ Y) (none : Γ ⊓ altOn B = ⊥) : #B - 2 < ω := (Nat.pow_lt_pow_iff_right one_lt_two).1 <| by
    grw [two_pow_le_card_altOn, ← Subgroup.relIndex_bot_left, ← none, Subgroup.inf_relIndex_right, subset]
    exact index
  obtain ⟨B, maximal⟩ := (Set.toFinite {B | B ⊆ Y ∧ Γ ⊓ altOn B = ⊥}).exists_maximal
    ⟨∅, empty_subset _, eq_bot_iff.2 fun σ mem => by simpa using (mem_altOn.1 mem.2).2⟩
  obtain ⟨subset, none⟩ := maximal.1
  obtain ⟨σ, hσ, nontrivial⟩ := (Γ ⊓ altOn (Y \ B)).bot_or_exists_ne_one.resolve_left fun none' => by
    grind [small B subset none, small _ sdiff_subset none', card_sdiff_add_card_eq_card subset]
  obtain ⟨a, moved⟩ := nonempty_iff_ne_empty.2 (support_eq_empty_iff.not.2 nontrivial)
  have outside := (mem_altOn.1 hσ.2).2
  obtain ⟨inY, new⟩ := mem_sdiff.1 (outside moved)
  obtain ⟨τ, hτ, nontrivial'⟩ := (Γ ⊓ altOn (insert a B)).bot_or_exists_ne_one.resolve_left fun none' =>
    maximal.not_prop_of_gt (ssubset_insert new) ⟨insert_subset inY subset, none'⟩
  obtain ⟨even, inside⟩ := mem_altOn.1 hτ.2
  have moved' : a ∈ τ.support := by_contra fun fixed =>
    nontrivial' (none.le ⟨hτ.1, mem_altOn.2 ⟨even, (subset_insert_iff_of_notMem fixed).1 inside⟩⟩)
  exact ⟨⁅σ, τ⁆, Subgroup.commutator_le_self _ (Subgroup.commutator_mem_commutator ⟨hσ.1, altOn_mono sdiff_subset hσ.2⟩
    ⟨hτ.1, altOn_mono (insert_subset inY subset) hτ.2⟩), isThreeCycle_commutatorElement (a := a) (by grind)⟩

/-- If a 3-cycle links `a` to `b`, then a rotation of `a`, `b` and `c` takes it to one that links `b` to `c`. -/
theorem altOn_le_of_imitates (all : ∀ σ ∈ altOn Y, σ.IsThreeCycle → Imitates Γ σ) (mem : σ ∈ Γ ⊓ altOn Y)
    (cycle : σ.IsThreeCycle) : altOn Y ≤ Γ := by
  obtain ⟨a, ha, b, hb, ab⟩ := one_lt_card.1 (show 1 < #σ.support by simp [cycle.card_support])
  have inside := (mem_altOn.1 mem.2).2
  refine altOn_le_of_linked (a := b) fun c hc => .inr ?_
  by_cases moved : c ∈ σ.support
  · exact ⟨σ, mem.1, cycle, mem_support.1 hb, mem_support.1 moved⟩
  obtain ⟨ac, bc⟩ : a ≠ c ∧ b ≠ c := by grind
  obtain ⟨γ, hγ, agrees⟩ :=
    all _ (altOn_le_iff.1 le_rfl a (inside ha) b (inside hb) c hc ab ac bc) (isThreeCycle_threeCycle ab ac bc)
  obtain ⟨first, second⟩ : γ a = b ∧ γ b = c := by grind [support_threeCycle ab ac bc, threeCycle_apply ab ac bc]
  have conjugate {p} (moved : p ∈ σ.support) : (γ * σ * γ⁻¹) (γ p) ≠ γ p := by simpa using moved
  exact ⟨γ * σ * γ⁻¹, mul_mem (mul_mem hγ mem.1) (inv_mem hγ), cycle.conj γ, first ▸ conjugate ha, second ▸ conjugate hb⟩

/-- **Lemma 11.5.** -/
theorem subgroups_of_small_index (large : 6 * ω ≤ #Y) (index : Γ.relIndex (altOn Y) < 2 ^ ω) :
    ∃ Y' ⊆ Y, #(Y \ Y') < 2 * ω ∧ altOn Y' ≤ Γ := by
  obtain ⟨Y', subset, dropped, all⟩ := exists_imitates Γ Y
  have few : #(Y \ Y') < 2 * ω := (Nat.pow_lt_pow_iff_right one_lt_two).1 (dropped.trans_lt (by rw [pow_mul']; gcongr))
  obtain ⟨σ, mem, cycle⟩ := exists_isThreeCycle (Y := Y') (index.trans_le' (relIndex_mono le_rfl (altOn_mono subset)))
    (by grind [card_sdiff_add_card_eq_card subset])
  exact ⟨Y', subset, few, altOn_le_of_imitates all mem cycle⟩

/-- If `Y` is small, all its points can be dropped. So a subgroup of index at most `2 ^ k` always contains the even permutations
of all but `O(k)` points. -/
theorem exists_altOn_le {k : ℕ} (le : Γ ≤ altOn Y) (index : Nat.card (altOn Y) ≤ 2 ^ k * Nat.card Γ) :
    ∃ Y' ⊆ Y, #(Y \ Y') ≤ 11 * k ∧ altOn Y' ≤ Γ := by
  obtain rfl | pos := k.eq_zero_or_pos
  · exact ⟨Y, subset_rfl, by simp, (Subgroup.eq_of_le_of_card_ge le (by simpa using index)).ge⟩
  obtain small | large := lt_or_ge #Y (6 * (k + 1))
  · exact ⟨∅, empty_subset _, by rw [sdiff_empty]; omega, by simp [altOn_le_iff]⟩
  rw [← Subgroup.relIndex_mul_card le, Nat.mul_le_mul_right_iff Nat.card_pos] at index
  exact (subgroups_of_small_index large (index.trans_lt (Nat.pow_lt_pow_succ one_lt_two))).imp fun _ =>
    .imp_right (.imp_left (by omega))

end AnyHardCode.Advice
