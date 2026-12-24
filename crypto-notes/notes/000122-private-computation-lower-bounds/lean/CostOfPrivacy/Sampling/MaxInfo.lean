import CostOfPrivacy.Statements
import Shared.Probability.Basic
import Shared.LinearAlgebra.Logb

/-!
# Max-information counts equations (Definition 6.6 and Example 6.7)

A random OT and a multiplication triple each consist of uniform bits that satisfy one equation. So each is twice as
likely as it would be if the parties' strings were independent, and `m` of them have max-information `m`.
-/

namespace CostOfPrivacy

open Finset

variable {k : ℕ} {R : Type} {D : Correlation k R}

theorem mass_le_two_rpow_maxInfo (D : Correlation k R) (r : Fin k → R) :
    D.mass r ≤ 2 ^ maxInfo D * ∏ j, D.pr (· j = r j) := by
  by_cases hr : r ∈ D.support
  · have pos : 0 < ∏ j, D.pr (· j = r j) := prod_pos fun j _ => Law.pr_pos_iff.2 ⟨r, hr, rfl⟩
    rw [← div_le_iff₀ pos]
    exact Real.le_rpow_of_logb_le one_lt_two (le_sup' (fun r => Real.logb 2 (D.mass r / ∏ j, D.pr (· j = r j))) hr)
  · rw [Law.mass_eq_zero hr]
    positivity

theorem maxInfo_nonneg (D : Correlation k R) : 0 ≤ maxInfo D := by
  have := sum_le_sum fun r (_ : r ∈ D.support) => mass_le_two_rpow_maxInfo D r
  have total : ∑ r ∈ D.support, ∏ j, D.pr (· j = r j) ≤ 1 := by
    simpa only [Law.pr_mem, Law.mass_pi, Law.mass_map] using (Law.pi fun j => D.map (· j)).pr_le_one (· ∈ D.support)
  rw [D.sum_support_mass, ← mul_sum] at this
  simpa using Real.logb_nonneg one_lt_two (this.trans (mul_le_of_le_one_right (Real.rpow_nonneg zero_le_two _) total))

/-- Every possible tuple is `2ᵐ` times as likely as it would be if the strings were independent. -/
def HasEquations (D : Correlation k R) (m : ℕ) : Prop := ∀ r ∈ D.support, D.mass r = 2 ^ m * ∏ j, D.pr (· j = r j)

theorem HasEquations.maxInfo_eq {m : ℕ} (h : HasEquations D m) : maxInfo D = m := by
  refine (sup'_congr D.support_nonempty rfl fun r hr => ?_).trans (sup'_const D.support_nonempty (m : ℝ))
  have pos : 0 < ∏ j, D.pr (· j = r j) := prod_pos fun j _ => Law.pr_pos_iff.2 ⟨r, hr, rfl⟩
  rw [h r hr, mul_div_cancel_right₀ _ pos.ne', Real.logb_two_two_pow]

theorem HasEquations.copies (h : HasEquations D 1) (m : ℕ) : HasEquations (copies m D) m := by
  intro r hr
  obtain ⟨s, hs, rfl⟩ := Law.mem_support_map.1 hr
  have marginal (j) : (CostOfPrivacy.copies m D).pr (· j = fun i => s i j) = ∏ i, D.pr (· j = s i j) := by
    rw [← Law.pr_pi_forall]; exact Law.pr_congr _ fun _ => funext_iff
  simp only [marginal]
  rw [CostOfPrivacy.copies, Law.mass_map_of_injective _ (f := fun (s : Fin m → Fin k → R) j i => s i j)
      Function.swap_bijective.injective,
    Law.mass_pi, prod_congr rfl fun i _ => h (s i) (Law.mem_support_pi.1 hs i), prod_mul_distrib, prod_comm]
  simp

/-- Uniform strings, subject to one condition that any party can reverse by adding `g` to its string. -/
theorem hasEquations_cond [AddGroup R] [Fintype R] (hk : 2 ≤ k) {E : (Fin k → R) → Prop} (g : R)
    (flip : ∀ i r, E (r + Pi.single i g) ↔ ¬E r) : HasEquations ((unif (Fin k → R)).cond E) 1 := by
  classical
  have half (i) (F : (Fin k → R) → Prop) (same : ∀ r, F (r + Pi.single i g) ↔ F r) :
      (unif _).pr (fun r => E r ∧ F r) = (unif _).pr F / 2 := by
    have := pr_unif_comp (law_add_right (Pi.single i g : Fin k → R)) fun r => F r ∧ E r
    simp only [same, flip] at this
    rw [← Law.pr_and_add_pr_and_not _ F E, this, Law.pr_congr _ fun r => and_comm (a := E r)]; ring
  have likely : (unif _).pr E = 1 / 2 := by simpa using half ⟨0, by omega⟩ (fun _ => True) fun _ => Iff.rfl
  have pos : 0 < (unif _).pr E := likely ▸ one_half_pos
  have marginal (j a) : ((unif (Fin k → R)).cond E).pr (· j = a) = (unif R).mass a := by
    have := Fin.nontrivial_iff_two_le.2 hk
    obtain ⟨i, hi⟩ := exists_ne j
    rw [Law.pr_cond pos, half i _ fun r => by simp [hi.symm], likely, unif_fun,
      Law.pr_pi_apply (fun _ => unif R) j (· = a), Law.mass]
    ring
  intro r hr
  simp only [marginal]
  rw [Law.mass_cond pos, ite_eq_left ((Law.mem_support_cond pos).1 hr).2, likely, unif_fun, Law.mass_pi]; ring

theorem maxInfo_randomOTs (m : ℕ) : maxInfo (copies m randomOT) = m :=
  ((hasEquations_cond le_rfl (0, 1) (by decide)).copies m).maxInfo_eq

theorem maxInfo_triples (hk : 2 ≤ k) (m : ℕ) : maxInfo (copies m (triple k)) = m := by
  refine ((hasEquations_cond hk (0, 0, 1) fun i r => ?_).copies m).maxInfo_eq
  simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, sum_add_distrib, Pi.single_apply, apply_ite Prod.fst,
    apply_ite Prod.snd, Prod.fst_zero, Prod.snd_zero, sum_ite_eq', mem_univ, ite_true, add_zero]
  exact (by decide : ∀ a b : Bit, a + 1 = b ↔ ¬a = b) _ _

theorem max_info_counts : MaxInfoCounts := fun m => ⟨maxInfo_randomOTs m, fun _ hk => maxInfo_triples hk m⟩

end CostOfPrivacy
