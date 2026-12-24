import Foundations.Prob.Isolation

/-! The image of a length-doubling map is distinguished from uniform by the parity of the number of isolated
preimages. -/

noncomputable section

namespace Pke

open Finset

/-- There are affine functions such that the number of preimages among their common zeros is more likely to be
odd at an image point than at a uniform point. -/
theorem exists_parity_gap {v : ℕ} (G : (Fin v → F2) → Fin (v + v) → F2) (hv : 16 * (v + 1) ≤ 2 ^ v) :
    ∃ h : Fin (len (Fin v → F2) + 1) → Option (Idx (Fin v → F2)) → F2, 1 / (16 * (v + 1) : ℝ) ≤
      ((law G).pr fun y => ∑ ι with G ι = y, zeroSet h ι = 1) -
        (law id).pr fun y => ∑ ι with G ι = y, zeroSet h ι = 1 := by
  obtain ⟨Ω, _, _, hash, isolates⟩ := exists_isolation (Fin v → F2)
  have real : 1 / (8 * (v + 1) : ℝ) ≤
      (unif Ω).ex fun ω => (law G).pr fun y => ∑ ι with G ι = y, zeroSet (hash ω) ι = 1 := by
    have swap := (unif _).bind_comm (law G) fun ω y => Law.pure (∑ ι with G ι = y, zeroSet (hash ω) ι)
    refine le_trans ?_ (congrArg (Law.pr · (· = 1)) swap).ge
    refine ((unif _).ex_const _).ge.trans ((unif _).ex_mono fun k => ?_)
    exact le_of_eq_of_le (by simp) (isolates {ι | G ι = G k} ⟨k, by simp⟩)
  have ideal (ω) : ((law id).pr fun y => ∑ ι with G ι = y, zeroSet (hash ω) ι = 1) ≤ 1 / 2 ^ v := by
    refine (Law.pr_mono _ fun y hy => ?_).trans (pr_mem_range_le (by simp [pow_add]) G)
    obtain ⟨k, hk⟩ := nonempty_of_sum_ne_zero (hy.trans_ne one_ne_zero)
    exact ⟨k, (mem_filter.1 hk).2.symm⟩
  obtain ⟨ω, best⟩ := (unif Ω).exists_le_ex fun ω => -(law G).pr fun y => ∑ ι with G ι = y, zeroSet (hash ω) ι = 1
  have rare : 1 / (2 : ℝ) ^ v ≤ 1 / (16 * (v + 1)) := one_div_le_one_div_of_le (by positivity) (mod_cast hv)
  have : 1 / (8 * (v + 1) : ℝ) = 2 * (1 / (16 * (v + 1))) := by field_simp; norm_num
  exact ⟨hash ω, by linarith [ideal ω, best.trans_eq (Law.ex_neg ..)]⟩

end Pke
