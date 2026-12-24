import QuantumLubyRackoff.FiveRounds.Decompression
import QuantumLubyRackoff.FiveRounds.Extending

/-! # Where the fifth round is needed

To erase the entry for f₄ alone, the attacker would have to forget d and remember c = u + f₅ d. That is, the amplitudes of
the ciphertexts with the same c would have to add up coherently. For a fixed f₅ they can. But the amplitudes do not depend on
f₅, and on average over f₅ only their sum over *all* ciphertexts survives, which is zero. -/

noncomputable section
namespace QuantumLubyRackoff.Five
open Matrix Finset Shared.Quantum IdealOracle

section
variable {Y C : Type} [Fintype Y] [Fintype C] [DecidableEq C]

/-- The squared norm that is left when the amplitudes with the same value of `g` are added. -/
def merged (g : Y → C) (α : Ket Y) : ℝ := ∑ c, ‖∑ y with g y = c, α y‖ ^ 2

theorem merged_nonneg (g : Y → C) (α : Ket Y) : 0 ≤ merged g α := sum_nonneg fun _ _ => sq_nonneg _

theorem merged_eq (g : Y → C) (α : Ket Y) :
    merged g α = ∑ y, ∑ y', (if g y = g y' then 1 else 0) * (star (α y) * α y').re := by
  have square (z : ℂ) : ‖z‖ ^ 2 = (star z * z).re := by simp [Complex.sq_norm, Complex.normSq_apply]
  rw [merged, ← sum_fiberwise univ g]
  refine sum_congr rfl fun c _ => ?_
  rw [square, star_sum, sum_mul, Complex.re_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [mul_sum, Complex.re_sum, sum_filter, (mem_filter.1 hy).2]
  simp only [ite_mul, one_mul, zero_mul, eq_comm (a := c)]

end

variable {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G] [Module (ZMod 2) G] {keys : Law (Key G)} {s : Bool} {x : G × G}
  {t : ℕ} {J : Finset (Entry G)} {φ : Ket (Finset (Entry G))}
local notation "N" => Fintype.card G

/-- Equation (11.7). -/
theorem Universal.ex_merged (universal : Universal keys) (s : Bool) (α : Ket (G × G)) :
    (keys.ex fun k => merged (mix k s) α) = normSq α + (‖∑ y, α y‖ ^ 2 - merged Prod.snd α) / N := by
  have finest : normSq α = merged id α := by simp [merged, normSq, sum_filter]
  have coarsest : ‖∑ y, α y‖ ^ 2 = merged (fun _ => ()) α := by simp [merged]
  simp only [finest, coarsest, merged_eq, Law.ex_sum, Law.ex_mul_const, ← Law.pr_eq, universal.pr_mix_eq, ← sum_sub_distrib,
    sum_div, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => sum_congr rfl fun y' _ => ?_
  generalize (star (α y) * α y').re = product
  by_cases right : y.2 = y'.2
  · simp [right]
  · simp [right, mt (congrArg Prod.snd) right, div_eq_inv_mul]

open Classical in
/-- The answers that close a cycle are missing from the sum, so it is no longer zero. But there are at most `t N` of them. -/
theorem Present.ex_merged_le (present : Present (ideal G) (s, x) t φ) (universal : Universal keys)
    (new : ¬(ideal G).Defined (s, x) J) :
    (keys.ex fun k => merged (mix k !s) fun y => (proj IsForest *ᵥ φ) (insert ((ideal G).entry (s, x) y) J)) ≤
      t * normSq fun y => φ (insert ((ideal G).entry (s, x) y) J) := by
  have pos : (0 : ℝ) < N := mod_cast Fintype.card_pos
  by_cases vanishes : ∀ y, (proj IsForest *ᵥ φ) (insert ((ideal G).entry (s, x) y) J) = 0
  · simpa [vanishes, merged] using mul_nonneg t.cast_nonneg (normSq_nonneg _)
  obtain ⟨y, hy⟩ := not_forall.1 vanishes
  have forest : IsForest J := Acyclic.mono (of_proj_mulVec_ne_zero hy).1 (subset_insert _ _)
  have size : (#J + 1 : ℝ) ≤ t := mod_cast (card_insert_entry new).ge.trans (present.card_le (of_proj_mulVec_ne_zero hy).2)
  have total := present.sum_eq_zero new
  have closing := card_closing_le forest s x
  rw [universal.ex_merged]
  refine (add_le_add le_rfl (div_le_div_of_nonneg_right (sub_le_self _ (merged_nonneg _ _)) pos.le)).trans ?_
  simp only [proj_mulVec]
  revert total closing
  suffices general : ∀ (α : Ket (G × G)) (P : G × G → Prop), ∑ y, α y = 0 → #{y | ¬P y} ≤ N * #J →
      (normSq fun y => if P y then α y else 0) + ‖∑ y, if P y then α y else 0‖ ^ 2 / N ≤ t * normSq α from general _ _
  intro α P total few
  have kept : (normSq fun y => if P y then α y else 0) ≤ normSq α := normSq_le_of_norm_le fun y => by split_ifs <;> simp
  have missing : ‖∑ y, if P y then α y else 0‖ ^ 2 / N ≤ #J * normSq α := by
    rw [← sum_filter, eq_neg_of_add_eq_zero_left ((sum_filter_add_sum_filter_not univ P α).trans total), norm_neg,
      div_le_iff₀' pos, ← mul_assoc]
    exact (norm_sum_sq_le _ _).trans
      (mul_le_mul (mod_cast few) (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _) (by positivity) (by positivity))
  linarith [mul_le_mul_of_nonneg_right size (normSq_nonneg α)]

end QuantumLubyRackoff.Five
