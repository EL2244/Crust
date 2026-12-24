import DualDistance.RankTests
import Shared.Algebra.Codes.Dual

/-!
# One space of multipliers is enough

Once the first space `B` of a rank test is fixed, the conditions on the second are linear, and there is one for each
dimension that `B` spans on a star. If these are at most `M / 2`, then the second space is large. If `B` is also not
concentrated on a part of the equations, then the two spaces are free on a common set of `Ω(M)` equations, and the rank
of a uniform word is `Ω(M)`.
-/

noncomputable section
namespace DualDistance.System
open Cryptography Finset Matrix

variable {F : Type} [Field F] (S : System) (B : LinearCode F (Fin S.M))

/-- The functions that are orthogonal, on every star, to all members of `B`. -/
def partner : LinearCode F (Fin S.M) :=
  LinearCode.dual (⨆ x, (B.restrict ((↑) : S.star x → Fin S.M)).map (Function.ExtendByZero.linearMap F Subtype.val))

theorem isRankTest_partner : S.IsRankTest B (S.partner B) := by
  intro β hβ β' hβ' x
  have orthogonal : Function.extend Subtype.val (fun e : S.star x => β e) 0 ⬝ᵥ β' = 0 :=
    hβ' _ (Submodule.mem_iSup_of_mem x ⟨_, ⟨β, hβ, rfl⟩, rfl⟩)
  rw [← orthogonal, dotProduct]
  exact sum_subset_zero_on_sdiff (subset_univ _)
    (fun e he => by simp [Function.extend_val_apply' (mem_sdiff.1 he).2])
    fun e he => by rw [Function.extend_val_apply he]

/-- Each dimension that `B` spans on a star costs the partner at most one dimension. -/
theorem le_dim_partner : S.M ≤ ∑ x, dimOn B (S.star x) + (S.partner B).dim := by
  refine ((LinearCode.dim_add_dim_dual _).trans (Fintype.card_fin S.M)).ge.trans (Nat.add_le_add_right ?_ _)
  exact (Submodule.finrank_iSup_le _).trans (sum_le_sum fun x _ => Submodule.finrank_map_le _ _)

variable {S B} {γ : ℝ} (hγ : 0 ≤ γ) (few : ∑ x, (dimOn B (S.star x) : ℝ) ≤ 1 / 2 * S.M)
  (spread : ∀ T, γ * #T ≤ dimOn B T)
include hγ few spread

/-- Both spaces take all possible values on some set of at least `γ M / 2` equations. -/
theorem exists_freeOn_partner : ∃ I, γ * S.M / 2 ≤ #I ∧ FreeOn B I ∧ FreeOn (S.partner B) I := by
  obtain ⟨T, -, card_T, partner_free⟩ := exists_freeOn (S.partner B) univ
  obtain ⟨I, subset, card_I, free⟩ := exists_freeOn B T
  have large := (Nat.cast_le (α := ℝ)).2 (S.le_dim_partner B)
  rw [← dimOn_univ, ← card_T] at large
  push_cast at large
  exact ⟨I, by rw [card_I]; linear_combination spread T + γ * (large + few), free, partner_free.subset subset⟩

/-- The rank of a uniform word is rarely as low as `γ M / 5`. -/
theorem pr_syndromeRank_partner_le [Finite F] [CharP F 2] :
    ((unif (Str S.M)).pr fun y => syndromeRank B (S.partner B) y ≤ γ / 5 * S.M) ≤ Real.exp (-(γ / 100) * S.M) := by
  obtain ⟨I, large, free, partner_free⟩ := exists_freeOn_partner hγ few spread
  exact (Law.pr_mono _ fun y low => by linarith).trans <|
    (pr_syndromeRank_le_of_freeOn free partner_free (ε := 1 / 10) (by norm_num)).trans (Real.exp_le_exp.2 (by linarith))

end DualDistance.System
