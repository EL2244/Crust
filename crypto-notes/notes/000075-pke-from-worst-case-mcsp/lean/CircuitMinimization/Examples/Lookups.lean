import CircuitMinimization.Definitions
import Shared.Complexity.Circuit.Boolean

/-! # A test of the definitions: sums of lookups -/

namespace CircuitMinimization
open Complexity Cryptography Finset

/-- **The products are needed.** A sum of ν single lookups at pointers of g bits stays in a space of dimension ν 2^g, while the functions
of size n span all tables. So with 2^g terms and g < n/2 such a sum cannot serve all circuits with n gates. -/
theorem LookupFormula.one_lookup_is_not_enough {n v ν g : ℕ} (F : LookupFormula n v ν 1 g)
    (covers : ∀ f : TruthTable n, HasCirc f n → ∃ d, F.value d = f) : 2 ^ n ≤ ν * 2 ^ g := by
  let entries (p : Fin ν × Str g) : TruthTable n := F.entry p.1 0 p.2
  have spans : ⊤ ≤ Submodule.span F2 (Set.range entries) := by
    rw [← (Pi.basisFun F2 (Str n)).span_eq, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    obtain ⟨d, same⟩ := covers (fun y => if y = x then 1 else 0) ((hasCirc_eq_const x).mono (by simp))
    have sum : Pi.basisFun F2 (Str n) x = ∑ i, entries (i, F.pointer i 0 d) := funext fun y => by
      simpa [LookupFormula.value, entries, Pi.single_apply] using (congrFun same y).symm
    exact sum ▸ Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨_, rfl⟩
  simpa using finrank_le_of_span_eq_top (top_le_iff.1 spans)

end CircuitMinimization
