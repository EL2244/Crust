import Shared.Probability.Fourier.Degree
import SparseSearchToDecision.Samples

/-!
# Resilient predicates (Section 4.1)

A predicate is resilient if and only if it is balanced and correlation immune. Indeed, once the inputs in `I` are fixed,
the mean of the predicate is the part of its Fourier expansion that lies within `I`.
-/

noncomputable section
namespace SparseSearchToDecision
open Complexity Cryptography Finset

variable {k r : ℕ} {P : Str k → F2}

theorem ex_fix_inputs (f : Str k → ℝ) (I : Finset (Fin k)) (fixed : Str k) :
    ((unif (Str k)).ex fun z => f (I.piecewise fixed z)) =
      ∑ J, (if J ⊆ I then Cube.coeff f J else 0) * Cube.chi J fixed := by
  have mean := Cube.coeff_restrict f Iᶜ ∅ fixed
  simp only [Cube.coeff_empty, piecewise_compl, sum_filter, ← sdiff_eq_inter_compl, sdiff_eq_empty_iff_subset] at mean
  refine mean.trans (sum_congr rfl fun J _ => ?_)
  split_ifs with sub
  · rw [sdiff_compl, inf_of_le_left sub]
  · rw [zero_mul]

theorem eq_unif_iff_pr_one {μ : Law F2} : μ = unif F2 ↔ μ.pr (· = 1) = 1 / 2 := by
  have fair : (unif F2).pr (· = 1) = 1 / 2 := by simp [pr_unif_eq]
  exact ⟨fun h => h ▸ fair, fun h => Law.ext' fun g => by rw [ex_bit, ex_bit, h, fair]⟩

theorem resilient_zero_iff : Resilient 0 P ↔ Balanced P := by
  refine ⟨fun resilient => by simpa using resilient ∅ 0 le_rfl, fun balanced I fixed empty => ?_⟩
  obtain rfl := card_eq_zero.1 (Nat.le_zero.1 empty)
  simpa using balanced

theorem Resilient.mono {r' : ℕ} (h : Resilient r P) (le : r' ≤ r) : Resilient r' P :=
  fun I fixed small => h I fixed (small.trans le)

theorem Resilient.balanced (h : Resilient r P) : nullLabel (deterministic P) = unif F2 :=
  eq_unif_iff_pr_one.2 (resilient_zero_iff.1 (h.mono r.zero_le))

theorem Resilient.correlationImmune (h : Resilient r P) : CorrelationImmune r (deterministic P) := by
  intro I nonempty small
  have constant (fixed : Str k) :=
    (ex_fix_inputs (fun z => (deterministic P z).pr (· = 1)) I fixed).symm.trans (h I fixed small)
  have coefficient := congrArg (Cube.coeff · I) (funext constant)
  simpa only [Cube.coeff_sum_mul_chi, Cube.coeff_const, ite_eq_left Subset.rfl, ite_eq_right nonempty.ne_empty] using coefficient

/-- Being `r`-resilient is the same as being balanced and correlation immune of order `r`. -/
theorem resilient_iff :
    Resilient r P ↔ nullLabel (deterministic P) = unif F2 ∧ CorrelationImmune r (deterministic P) := by
  refine ⟨fun h => ⟨h.balanced, h.correlationImmune⟩, fun ⟨balanced, immune⟩ I fixed small => ?_⟩
  refine (ex_fix_inputs (fun z => (deterministic P z).pr (· = 1)) I fixed).trans ?_
  rw [Fintype.sum_eq_single ∅, ite_eq_left (empty_subset I), Cube.coeff_empty, Cube.chi_empty, mul_one]
  · exact eq_unif_iff_pr_one.1 balanced
  · intro J nonempty
    split_ifs with sub
    · rw [immune J (nonempty_iff_ne_empty.2 nonempty) ((card_le_card sub).trans small), zero_mul]
    · exact zero_mul _

/-- A predicate cannot stay balanced when all its inputs are fixed. -/
theorem Resilient.lt_arity (h : Resilient r P) : r < k := by
  by_contra all
  have balanced := h univ 0 (by simpa using all)
  by_cases value : P 0 = 1 <;> norm_num [Balanced, value] at balanced

/-- A balanced predicate has a largest `t` for which it is `(t - 1)`-resilient. -/
theorem Balanced.exists_resilience (balanced : Balanced P) : ∃ t, Resilient (t - 1) P ∧ ¬Resilient t P := by
  classical
  have fails : ∃ t, ¬Resilient t P := ⟨k, fun h => h.lt_arity.false⟩
  have pos : Nat.find fails ≠ 0 := fun zero => (zero ▸ Nat.find_spec fails) (resilient_zero_iff.2 balanced)
  exact ⟨Nat.find fails, not_not.1 (Nat.find_min fails (by omega)), Nat.find_spec fails⟩

theorem Resilient.nonconstant (h : Resilient r P) : ∃ z z', deterministic P z ≠ deterministic P z' := by
  have balanced : ((unif (Str k)).pr fun z => P z = 1) = 1 / 2 := resilient_zero_iff.1 (h.mono r.zero_le)
  obtain ⟨z, one⟩ := Law.exists_of_pr_pos _ (one_half_pos.trans_eq balanced.symm)
  obtain ⟨z', -, zero⟩ := Law.exists_not_of_pr_lt_one _ (balanced.trans_lt one_half_lt_one)
  refine ⟨z, z', fun same => ?_⟩
  simpa [deterministic, Law.pr_pure, one, zero] using congrArg (·.pr (· = 1)) same

end SparseSearchToDecision
