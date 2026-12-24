import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
/-! Shared definitions for the coset-leaf bounds: leaf laws and chi-square divergence. -/
namespace HashProofs
open Finset
variable {M V K Z : Type*} [AddCommGroup M] [Fintype M] [Fintype V] [Fintype K] [Fintype Z]
  [DecidableEq Z]

/-- law of h(m + T_k s, s), s uniform in V -/
noncomputable def Pk (T : K → V → M) (h : M × V → Z) (k : K) (m : M) (z : Z) : ℝ :=
  ((univ.filter (fun s : V => h (m + T k s, s) = z)).card : ℝ) / (Fintype.card V : ℝ)

/-- law of h(U), U uniform in M × V -/
noncomputable def P0 (h : M × V → Z) (z : Z) : ℝ :=
  ((univ.filter (fun y : M × V => h y = z)).card : ℝ) / (Fintype.card (M × V) : ℝ)

/-- chi-square divergence (terms with q z = 0 are 0; see Pk_eq_zero_of_P0) -/
noncomputable def chi2 (p q : Z → ℝ) : ℝ := ∑ z, (p z - q z) ^ 2 / q z

/-- E_{k, m uniform} chi2(P_{k,m} || P) -/
noncomputable def avgChi2 (T : K → V → M) (h : M × V → Z) : ℝ :=
  (∑ k, ∑ m, chi2 (Pk T h k m) (P0 h)) / ((Fintype.card K : ℝ) * (Fintype.card M : ℝ))

omit [Fintype K] [Fintype Z] in
/-- absolute continuity, so the division convention in chi2 hides nothing -/
theorem Pk_eq_zero_of_P0 (T : K → V → M) (h : M × V → Z) (k : K) (m : M) (z : Z)
    (hz : P0 h z = 0) : Pk T h k m z = 0 := by
  unfold Pk
  by_cases he : (univ.filter (fun s : V => h (m + T k s, s) = z)) = ∅
  · simp [he]
  · exfalso
    obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr he
    have hs' := (Finset.mem_filter.mp hs).2
    haveI : Nonempty (M × V) := ⟨(m, s)⟩
    unfold P0 at hz
    rcases div_eq_zero_iff.mp hz with h1 | h1
    · have : (univ.filter (fun y : M × V => h y = z)) = ∅ := by
        exact Finset.card_eq_zero.mp (by exact_mod_cast h1)
      have hm : (m + T k s, s) ∈ (univ.filter (fun y : M × V => h y = z)) := by simp [hs']
      rw [this] at hm; simp at hm
    · exact Fintype.card_ne_zero (by exact_mod_cast h1)
end HashProofs
