import AverageThreeSum.Sums.Triples
import Shared.Probability.Basic
import Shared.Probability.Part

/-! # An entry about which nothing is known rarely completes a solution -/

namespace AverageThreeSum
open Function

theorem card_bounded (W : ℕ) : Fintype.card (Bounded W) = 2 * W + 1 := by
  rw [Fintype.card_of_subtype (Finset.Icc (-W : ℤ) W) fun _ => Finset.mem_Icc.trans abs_le.symm, Int.card_Icc]
  omega

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

/-- The event `E` ignores the entry at `u`. Given the other entries, at most one value of that entry makes `F` happen
too. -/
theorem pr_and_le_div {ι : Type} [Finite ι] [DecidableEq ι] (u : ι) {E F : (ι → Ω) → Prop}
    (ignores : ∀ h x, E h → E (update h u x)) (once : ∀ h x, E h → F h → F (update h u x) → x = h u) :
    ((unif (ι → Ω)).pr fun h => E h ∧ F h) ≤ (unif (ι → Ω)).pr E / Fintype.card Ω := by
  classical
  -- Draw the entry at `u` last.
  rw [← pr_unif_comp (law_update (K := fun _ => Ω) u), pr_unif_prod, Law.pr_eq _ E, ← Law.ex_div_const]
  refine Law.ex_mono _ fun h => ?_
  by_cases possible : ∃ y, E (update h u y) ∧ F (update h u y)
  · obtain ⟨y, first, second⟩ := possible
    have holds : E h := by simpa using ignores _ (h u) first
    rw [ite_eq_left holds, ← pr_unif_eq y]
    exact Law.pr_mono _ fun x both => by simpa using once _ x first second (by simpa using both.2)
  · exact (Law.pr_eq_zero _ (not_exists.1 possible)).trans_le
      (div_nonneg (ite_nonneg zero_le_one le_rfl) (Nat.cast_nonneg _))

/-- The case in which `F` says that a triple through that entry has the sum `σ`. -/
theorem pr_and_tripleSum_le {Γ : Type} [AddCommGroup Γ] {n : ℕ} {value : Ω → Γ} (distinct : Injective value)
    (I : Triple n) (t : Fin 3) (σ : Γ) {E : (Fin n → Ω) → Prop} (ignores : ∀ h x, E h → E (update h (I.val t) x)) :
    ((unif (Fin n → Ω)).pr fun h => E h ∧ tripleSum Γ n (fun u => value (h u)) I = σ) ≤
      (unif (Fin n → Ω)).pr E / Fintype.card Ω := by
  refine pr_and_le_div (I.val t) ignores fun h x _ before after => distinct ?_
  -- The two sums are equal, and they differ only in the term `t`.
  have same := sub_eq_zero.2 (after.trans before.symm)
  rw [tripleSum, tripleSum, ← Finset.sum_sub_distrib,
    Fintype.sum_eq_single t fun s other => by simp [update_of_ne (I.injective.ne other)]] at same
  simpa [sub_eq_zero] using same

end AverageThreeSum
