import OneUnknown.Rounding
import OneUnknown.FewMoreUnknowns.ErrorFree
import OneUnknown.FewMoreUnknowns.Corners

/-!
# A few more unknowns (Proposition 6.1)

Buy `J` error-free samples with `J` unknowns, use them to widen the errors into interval errors, and apply Theorem 3.4.
-/

namespace OneUnknown

/-- **Proposition 6.1.** -/
theorem few_more_unknowns : FewMoreUnknowns := by
  intro n m q k p J η _ _ _ o ψ hq some few narrow wide
  obtain ⟨J, rfl⟩ := Nat.exists_eq_add_of_le' some
  have chain := (error_free_samples few ((modulo q ψ).iid (Fin m)))
    |>.trans (widen_errors narrow wide (o / p) _)
    |>.trans (rename_unknowns _ (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin n) (Fin (J + 1)))))
    |>.trans (rounding_alone hq o)
  have smaller : ν q ^ (n + (J + 1)) ≤ ν q ^ (n - (J + 1) + 1) := pow_le_pow_of_le_one ν_nonneg ν_lt_one.le (by omega)
  have total := chain.mono (c' := 100 * (n + m) ^ 3) (by obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le few; cost) le_rfl
  simp only [LWE_eq, searchLWE_eq, LWR_eq hq, searchLWR_eq]
  exact ⟨total.decision.mono le_rfl fun ε => by linarith, total.search.mono le_rfl fun ε => by linarith⟩

end OneUnknown
