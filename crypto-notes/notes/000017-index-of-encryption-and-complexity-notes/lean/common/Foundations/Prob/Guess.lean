import Mathlib
import Foundations.Prob.Part

/-! Proves the birthday bound: a uniformly random family indexed by ι with entries in A has two equal entries
with probability at most |ι|²/|A|. -/

noncomputable section

namespace Pke

/-- The birthday bound on the probability that a uniform family has two equal entries. -/
theorem pr_not_injective {ι A : Type} [Fintype ι] [Fintype A] [Nonempty A] :
    ((unif (ι → A)).pr fun ν => ¬Function.Injective ν) ≤ Fintype.card ι ^ 2 / Fintype.card A := by
  classical
  have pair (p : ι × ι) : ((unif (ι → A)).pr fun ν => p.1 ≠ p.2 ∧ ν p.1 = ν p.2) ≤ 1 / Fintype.card A := by
    by_cases hp : p.1 = p.2
    · simp [hp, Law.pr_eq]
    · refine (isPart_update p.1).pr_le fun ν => ?_
      rw [← pr_unif_eq (ν p.2)]
      exact Law.pr_mono _ fun a ha => by simpa [Function.update_of_ne (Ne.symm hp)] using ha.2
  refine (Law.pr_mono _ fun ν hν => ?_).trans
    ((Law.pr_exists_le_card_mul_const _ pair).trans_eq (by simp [sq, div_eq_mul_inv]))
  obtain ⟨i, j, e, hij⟩ := Function.not_injective_iff.1 hν
  exact ⟨(i, j), hij, e⟩

end Pke
