import Lueck.Matrix
import Lueck.Nullity.Chains

/-!
# Ring covers

The field is split into any two parts with more than `d` elements each, and the ring of four blocks is unwound any
number of times. A solution that vanishes on one block vanishes all around the ring.
-/

noncomputable section

open Module Classical

namespace Lueck.Setting

variable {S : Setting} {A : Finset S.F} {n : ℕ} [NeZero n] {turns : S.H →* Multiplicative (ZMod n)}
  (counts : ∀ a b, (turns (S.γ a b)).toAdd = if a ∈ A ∧ b ∈ A then 1 else 0) (inside : S.d < A.card)

include counts inside

theorem index_ring : turns.ker.index = n := by
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt inside)
  have onto : Function.Surjective turns := fun j =>
    ⟨S.γ a a ^ j.toAdd.val, Multiplicative.toAdd.injective (by simp [counts, ha])⟩
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 onto, Subgroup.card_top]
  exact Nat.card_zmod n

variable (outside : S.d < Aᶜ.card) {N : Subgroup S.H} [N.Normal]

include outside

theorem eq_zero_of_vanishes_on_quarter {Z : S.Unknown → S.H ⧸ N → S.F} (hZ : Z ∈ kernel S.M N)
    (start : ∀ g ∈ turns.ker, ∀ a ∈ Aᶜ, ∀ b ∈ Aᶜ, line Z (.inr a) g b = 0) : Z = 0 := by
  -- The line `l` carries the zero polynomial on all the sheets that are `j` turns from the start.
  let Vanishes (l : S.F ⊕ S.F) (j : ZMod n) := ∀ g : S.H, (turns g).toAdd = j → ∀ t, line Z l g t = 0
  have column {j j' : ZMod n} (a : S.F) (s : Finset S.F) (large : S.d < s.card)
      (h : ∀ b ∈ s, Vanishes (.inl b) j' ∧ j + (turns (S.γ a b)).toAdd = j') : Vanishes (.inr a) j :=
    fun g hg => degreeAtMost.eq_zero (ofCoeffs_mem _) large fun b hb =>
      (mem_kernel_M.1 hZ a b g).trans ((h b hb).1 (g * S.γ a b) (by simp [hg, (h b hb).2]) a)
  have row {j j' : ZMod n} (b : S.F) (s : Finset S.F) (large : S.d < s.card)
      (h : ∀ a ∈ s, Vanishes (.inr a) j ∧ j + (turns (S.γ a b)).toAdd = j') : Vanishes (.inl b) j' :=
    fun g hg => degreeAtMost.eq_zero (ofCoeffs_mem _) large fun a ha => by
      simpa [mem_kernel_M.1 hZ] using (h a ha).1 (g * (S.γ a b)⁻¹) (by simp [hg, ← (h a ha).2]) b
  have rows {j : ZMod n} (h : ∀ a ∈ Aᶜ, Vanishes (.inr a) j) (b : S.F) : Vanishes (.inl b) j :=
    row b Aᶜ outside fun a ha => ⟨h a ha, by simp [counts, Finset.mem_compl.1 ha]⟩
  have columns {j : ZMod n} (h : ∀ a ∈ Aᶜ, Vanishes (.inr a) j) (a : S.F) : Vanishes (.inr a) j :=
    column a Aᶜ outside fun b hb => ⟨rows h b, by simp [counts, Finset.mem_compl.1 hb]⟩
  have around (j : ℕ) : ∀ a ∈ Aᶜ, Vanishes (.inr a) j := by
    induction j with
    | zero => exact fun a ha g hg =>
      degreeAtMost.eq_zero (ofCoeffs_mem _) outside (start g (hg.trans Nat.cast_zero) a ha)
    | succ j ih =>
      refine fun a ha => column (j' := j + 1) a A inside fun b hb => ⟨?_, by simp [counts, Finset.mem_compl.1 ha]⟩
      exact row b A inside fun a ha => ⟨columns ih a, by simp [counts, ha, hb]⟩
  refine eq_zero_of_line fun l => QuotientGroup.forall_mk.2 fun g => ?_
  obtain b | a := l
  exacts [rows (around (turns g).toAdd.val) b g (by simp), columns (around (turns g).toAdd.val) a g (by simp)]

variable (N) [N.FiniteIndex]

/-- There are no more independent solutions than points in a block. -/
theorem nullity_le_block : nullity S.M N ≤ Aᶜ.card ^ 2 * N.relIndex turns.ker := by
  let sheets := turns.ker.map (QuotientGroup.mk' N)
  let _ := Fintype.ofFinite sheets
  let restrict : kernel S.M N →ₗ[S.F] (↥Aᶜ × ↥Aᶜ) × sheets → S.F :=
    { toFun Z z := line Z.1 (.inr z.1.1) z.2 z.1.2
      map_add' _ _ := funext fun _ => congrFun (ofCoeffs.map_add _ _) _
      map_smul' _ _ := funext fun _ => congrFun (ofCoeffs.map_smul _ _) _ }
  have injective : Function.Injective restrict := (injective_iff_map_eq_zero _).2 fun Z h => Subtype.ext <|
    eq_zero_of_vanishes_on_quarter counts inside outside Z.2 fun g hg a ha b hb =>
      congrFun h ((⟨a, ha⟩, ⟨b, hb⟩), ⟨g, g, hg, rfl⟩)
  refine (LinearMap.finrank_le_finrank_of_injective injective).trans_eq ?_
  rw [finrank_pi, Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, ← Nat.card_eq_fintype_card, card_map_mk', sq]

/-- The ring persists in every further cover. -/
theorem normalizedNullity_le_of_ring (le : N ≤ turns.ker) : normalizedNullity S.M N ≤ (Aᶜ.card ^ 2 : ℕ) / n := by
  rw [normalizedNullity, div_le_div_iff₀ (index_cast_pos N) (Nat.cast_pos.2 (NeZero.pos n)),
    ← Subgroup.relIndex_mul_index le, index_ring counts inside]
  exact_mod_cast (Nat.mul_le_mul_right n (nullity_le_block counts inside outside N)).trans_eq (mul_assoc ..)

end Lueck.Setting
