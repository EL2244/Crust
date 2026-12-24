import Shared.Probability.Basic
import LongSecrets.Definitions
import LongSecrets.Korshunov.Cube
/-!
# Rules for "almost all"
-/
namespace LongSecrets
open Finset Filter Topology
variable {P Q : ∀ n, AccessStructure n → Prop} {n : ℕ}

theorem AlmostAll.mono (hP : AlmostAll P) (h : ∀ᶠ n in atTop, ∀ Γ, P n Γ → Q n Γ) : AlmostAll Q :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' hP tendsto_const_nhds (h.mono fun _ h => Law.pr_mono _ h)
    (.of_forall fun _ => Law.pr_le_one _ _)

/-- Every up-set but one is an access structure. -/
theorem card_upSets_le (n : ℕ) : #(upSets n) ≤ Nat.card (AccessStructure n) + 1 := by
  have := Fintype.ofFinite (AccessStructure n)
  have sub : upSets n ⊆ insert univ (univ.image AccessStructure.authorized) := fun Γ hΓ => by
    rw [mem_upSets] at hΓ
    by_cases h : ∅ ∈ Γ
    · exact mem_insert.2 (.inl (eq_univ_of_forall fun A => hΓ (empty_subset A) h))
    · exact mem_insert_of_mem (mem_image.2 ⟨⟨Γ, h, hΓ⟩, mem_univ _, rfl⟩)
  rw [Nat.card_eq_fintype_card]
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.succ_le_succ card_image_le))

/-- To show that almost all access structures have a property, list the exceptions, and compare their number with that of the
up-sets. -/
theorem AlmostAll.of_few_exceptions {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∃ 𝔈 : Finset (Family n), #𝔈 ≤ δ n * #(upSets n) ∧ ∀ Γ, Γ.authorized ∉ 𝔈 → P n Γ) : AlmostAll P := by
  classical
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n => 1 - 2 * δ n)
    (by simpa using (hδ.const_mul 2).const_sub 1) tendsto_const_nhds ?_ (.of_forall fun _ => Law.pr_le_one _ _)
  filter_upwards [h] with n ⟨𝔈, few, others⟩
  have := Fintype.ofFinite (AccessStructure n)
  have pos : 0 < Fintype.card (AccessStructure n) := Fintype.card_pos
  have total : (#(upSets n) : ℝ) ≤ 2 * Fintype.card (AccessStructure n) := by
    have := card_upSets_le n
    rw [Nat.card_eq_fintype_card] at this
    exact_mod_cast (by omega : #(upSets n) ≤ 2 * Fintype.card (AccessStructure n))
  have bad : #{Γ | ¬P n Γ} ≤ #𝔈 := card_le_card_of_injOn AccessStructure.authorized
    (fun Γ hΓ => not_imp_comm.1 (others Γ) (mem_filter.1 hΓ).2) fun _ _ _ _ => AccessStructure.ext
  have δ_nonneg : 0 ≤ δ n := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans few) (Nat.cast_pos.2 card_upSets_pos)
  rw [sub_le_comm, ← Law.pr_not, pr_unif, div_le_iff₀ (Nat.cast_pos.2 pos)]
  linarith [(Nat.cast_le (α := ℝ)).2 bad, mul_le_mul_of_nonneg_left total δ_nonneg]

end LongSecrets
