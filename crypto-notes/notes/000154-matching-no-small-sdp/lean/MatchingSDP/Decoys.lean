import MatchingSDP.Definitions
import Shared.Probability.Fourier.Cube
import Shared.Probability.Part

/-!
# A bit among decoys (inequality (5.1))

No function of a table of random bits is strongly correlated with many of them. So if one real bit is planted at a
random position, the average of the function hardly depends on it. Both gadgets of the paper rest on this. -/

noncomputable section

namespace MatchingSDP

open Finset Cube

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A table with the real bit `s` at position `t`, and random decoys everywhere else. -/
def planted (t : ι) (s : Bool) : Law (ι → Bool) := law fun x => Function.update x t s

theorem ex_unif_eq_planted (t : ι) (F : (ι → Bool) → ℝ) :
    (unif (ι → Bool)).ex F = ((planted t false).ex F + (planted t true).ex F) / 2 := by
  rw [← ex_unif_comp (law_update (K := fun _ => Bool) t), ex_unif_pair, Law.ex_comm, ex_unif_bool]
  rfl

/-- **Inequality (5.1).** The differences are twice the Fourier coefficients of degree one, so Parseval's identity
applies. -/
theorem sum_planted_sub_sq_le (F : (ι → Bool) → ℝ) :
    ∑ t, ((planted t true).ex F - (planted t false).ex F) ^ 2 ≤ 4 * (unif (ι → Bool)).ex fun x => F x ^ 2 := by
  have difference (t : ι) : ((planted t true).ex F - (planted t false).ex F) ^ 2 = 4 * coeff F {t} ^ 2 := by
    rw [coeff, ex_unif_eq_planted t]
    simp [planted, ex_law, Law.ex_neg]
    ring
  simpa [difference, ← mul_sum] using sum_coeff_sq_le F (univ.map ⟨_, singleton_injective⟩)

/-- Permuting the table moves the real bit. -/
theorem ex_planted_perm (π : Equiv.Perm ι) (t : ι) (s : Bool) (F : (ι → Bool) → ℝ) :
    ((planted (π t) s).ex fun x => F (x ∘ π)) = (planted t s).ex F := by
  simp only [planted, ex_law, Function.update_comp_equiv, π.symm_apply_apply]
  exact ex_unif_comp (law_restrict π.injective) fun x => F (Function.update x t s)

end MatchingSDP
