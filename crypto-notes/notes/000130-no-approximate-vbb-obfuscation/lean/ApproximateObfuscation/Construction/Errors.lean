import ApproximateObfuscation.Construction

/-! # The error rate is at most the distance from the family (Section 3.3) -/

set_option synthInstance.maxSize 2048

noncomputable section

namespace ApproximateObfuscation

open Complexity Cryptography

variable {n : ℕ} {K : Type} [AddCommGroup K] (s : Secrets n) (k : K)

/-- The members of the family have no errors. -/
theorem Secrets.errorRate_function (R : Point n → K) : s.errorRate k (s.function k R) = 0 := by
  refine Law.pr_eq_zero _ fun x => ?_
  unfold Errs
  split_ifs with key
  · simp +decide [function, Services.answer, partner, services, key]
  · exact fun ⟨mask, differs⟩ => differs (by simp only [function, Services.answer, services, ite_eq_right key, ite_eq_right mask])

/-- **Equation (3.4).** No value of `g` takes part in two tests, because each query to `Mask` is the partner of just one query
to `Key`. -/
theorem Secrets.errorRate_le (g g' : Query n → Answer n K) : s.errorRate k g ≤ s.errorRate k g' + distance g g' := by
  have pairing : Function.Bijective fun x : Query n => (x.1 + (0, 1, 1), (s.partner x).2) :=
    (Equiv.prodCongr (Equiv.addRight _)
      (.prodCongr (.refl _) (.prodCongr (.refl _) (.ofBijective _ s.matching_bijective)))).bijective
  rw [distance, ← Law.pr_and_add_pr_and_not _ (fun x => g x ≠ g' x) (·.1 = (1, 0, 1)),
    ← pr_unif_comp (law_bijective pairing) fun x => g x ≠ g' x ∧ x.1 = (1, 0, 1)]
  refine (Law.pr_le_add _ fun x errs => ?_).trans (add_le_add le_rfl (Law.pr_or_le ..))
  unfold Errs at errs ⊢
  split_ifs at errs ⊢ with key
  · have mask : x.1 + (0, 1, 1) = (1, 0, 1) := by rw [key]; decide
    have other : x.1 ≠ (1, 0, 1) := by rw [key]; decide
    rw [mask]
    by_contra! same
    exact errs (by rw [not_imp_comm.1 same.2.2 other, show g (s.partner x) = g' (s.partner x) from
      not_imp_not.1 same.2.1 rfl, same.1])
  · by_cases same : g x = g' x
    exacts [.inl (same ▸ errs), .inr (.inr ⟨same, errs.1⟩)]

end ApproximateObfuscation
