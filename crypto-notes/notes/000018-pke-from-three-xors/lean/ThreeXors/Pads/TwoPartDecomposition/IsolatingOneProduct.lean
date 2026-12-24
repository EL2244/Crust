import ThreeXors.Pads.TwoPartDecomposition.DecompositionAndItsSteps
import ThreeXors.Pads.TwoPartDecomposition.SeparatedSubsets

/-! # Isolating one product

A form of Step 2 in the proof of Lemma 17.7 (`stepSt`). The factors are summed over families of separated subsets.
Modulo good functions, the cross terms vanish and the diagonal terms of every family add up to the same single product,
to which the determinant of Step 1 then applies. -/

open scoped Classical

noncomputable section
namespace Pke.Halving
open Finset Pke.NormalForm Pke.Halving.Step

/-- Cross terms are good because the sets are separated. In the diagonal terms of a whole family, the terms of small
support cancel in pairs. So a family without its common set `P 0` leaves `A (P 0) * Γ (P 0)`, and `Served.step`
applies. -/
theorem stepSt : IsolatesOneProduct := by
  intro J T W R σ D _ _ _ _ _ B n o G O ho hO e he ρ hρ A hA Γ s supp M h₁ h₂ h₂' h₃
  -- The rows of the determinant are indexed by the disjoint classes Ξ: the common set, and each family without it.
  obtain ⟨P, hPO, hPP, hP⟩ := exists_separated_subsets (m := 2 * 2 ^ n - 2) (o := o) (by omega)
    (le_trans (Nat.sub_le _ _) (by rw [← pow_succ']; exact Nat.pow_le_pow_right two_pos ho)) O hO
  let Ξ (r : Option (Fin (2 * 2 ^ n - 2))) : Finset (Fin (2 * 2 ^ n - 2) × Fin o → F2) :=
    r.elim {0} fun g => (blockVectors o g).erase 0
  have h0 (g : Fin (2 * 2 ^ n - 2)) : (0 : Fin (2 * 2 ^ n - 2) × Fin o → F2) ∈ blockVectors o g :=
    mem_blockVectors.2 fun _ _ => rfl
  have hΞ : ∀ r r' χ, χ ∈ Ξ r → χ ∈ Ξ r' → r = r' := by
    rintro (_ | g) (_ | g') χ h h'
    · rfl
    · exact absurd (mem_singleton.1 h) (ne_of_mem_erase h')
    · exact absurd (mem_singleton.1 h') (ne_of_mem_erase h)
    · obtain ⟨x, hx⟩ := Function.ne_iff.1 (ne_of_mem_erase h)
      have hg {g} (h : χ ∈ Ξ (some g)) : x.1 = g :=
        by_contra fun hg => hx (mem_blockVectors.1 (mem_of_mem_erase h) x hg)
      rw [← hg h, ← hg h']
  -- Cross terms are good, because different sets are separated.
  have far : ∀ r r', ∀ χ ∈ Ξ r, ∀ χ' ∈ Ξ r', χ ≠ χ' → o ≤ #(P χ \ P χ') := by
    rintro (_ | g) (_ | g') χ h χ' h' ne
    · exact absurd ((mem_singleton.1 h).trans (mem_singleton.1 h').symm) ne
    · exact hPP g' g' χ (mem_singleton.1 h ▸ h0 g') χ' (mem_of_mem_erase h') ne
    · exact hPP g g χ (mem_of_mem_erase h) χ' (mem_singleton.1 h' ▸ h0 g) ne
    · exact hPP g g' χ (mem_of_mem_erase h) χ' (mem_of_mem_erase h') ne
  have hoff (r r') : Served B G fun t u => ∑ χ ∈ Ξ r, ∑ χ' ∈ (Ξ r').erase χ, A (P χ) u * Γ (P χ') t :=
    Served.sum _ fun χ hχ => Served.sum _ fun χ' h =>
      h₁ _ (hPO χ) _ (hPO χ') (far r r' χ hχ χ' (mem_of_mem_erase h) (ne_of_mem_erase h).symm)
  -- The diagonal terms of a whole family add up to a good function, since each term of small support occurs an even
  -- number of times.
  have hdiag (g) : Served B G fun t u => ∑ χ ∈ blockVectors o g, A (P χ) u * Γ (P χ) t := by
    have h (t u) : ∑ χ ∈ blockVectors o g, A (P χ) u * Γ (P χ) t =
        ∑ d ∈ s, (∑ χ ∈ blockVectors o g, if supp d ⊆ P χ then (1 : F2) else 0) • M d t u := by
      simp only [h₂ _ (hPO _), sum_filter, sum_smul, ite_smul, one_smul, zero_smul]
      exact sum_comm
    simp only [h]
    refine Served.sum _ fun d hd => ?_
    rcases le_or_gt o (supp d).card with hlarge | hsmall
    · exact (h₂' d hd hlarge).map (LinearMap.lsmul F2 R _)
    · simpa only [hP g _ hsmall, zero_smul] using Served.zero G
  -- Apply the determinant to the sums of the factors over the classes.
  refine ⟨P 0, hPO _, Served.step (ι := Option (Fin (2 * 2 ^ n - 2))) ?_ e he ρ hρ
    (fun r u => ∑ χ ∈ Ξ r, A (P χ) u) (fun r => .sum _ fun χ _ => hA _)
    (fun r t => ∑ χ ∈ Ξ r, Γ (P χ) t) _ (fun r r' => ?_) fun r => ?_⟩
  · have := Nat.one_le_two_pow (n := n)
    rw [Fintype.card_option, Fintype.card_fin]
    omega
  · simp only [sum_mul_sum]
    by_cases hr : r = r'
    · subst hr
      simp only [ite_true]
      rcases r with _ | g
      · simpa [Ξ, ZModModule.add_self] using Served.zero G
      · convert (hoff (some g) (some g)).add (hdiag g) using 3 with t u
        rw [← sum_erase_add _ _ (h0 g), ← add_assoc]
        exact congrArg (· + _) ((sum_congr rfl fun χ hχ => (sum_erase_add _ _ hχ).symm).trans sum_add_distrib)
    · simp only [ite_eq_right hr, add_zero]
      convert hoff r r' using 3 with t u
      exact sum_congr rfl fun χ hχ => by rw [erase_eq_of_notMem fun h => hr (hΞ _ _ χ hχ h)]
  · simp only [mul_sum]
    exact Served.sum _ fun χ _ => h₃ _ (hPO χ)

end Pke.Halving
