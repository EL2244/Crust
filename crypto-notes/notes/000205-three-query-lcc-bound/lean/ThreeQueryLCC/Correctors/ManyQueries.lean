import ThreeQueryLCC.Statements
import ThreeQueryLCC.Correctors.Even
import ThreeQueryLCC.Linear.NormalForm
import Shared.Probability.Uniform

/-!
# Theorem 5.1

Part (a) is Theorem 8.3 after smoothing. For part (b), a linear code has a smooth corrector that never errs, and then
the exponential factor in Theorem 8.3 disappears.
-/

namespace ThreeQueryLCC

open Cryptography (QueryAlg)
open Finset hiding card
open Fintype (card)

namespace Correctors

variable {F ι : Type} [Field F] [Fintype F] [DecidableEq ι] {q : ℕ} {ρ ε : ℝ}

/-- **Theorem 8.3.** -/
theorem smoothBound (hq : 3 ≤ q) : SmoothBound q (if Odd q then 1 / 4 else 1 / 8) := by
  split_ifs with odd
  · obtain ⟨r, rfl⟩ := odd
    exact smoothBound_odd (by omega)
  · obtain ⟨r, rfl⟩ : ∃ r, q = 2 * r + 2 := ⟨q / 2 - 1, by rw [Nat.odd_iff] at odd; omega⟩
    exact smoothBound_even (by omega)

/-- A tree that reads the positions in `Q` can output any affine combination of the answers. -/
theorem exists_combination (Q : Finset ι) (c : ι → F) (a : F) :
    ∃ T : QueryAlg ι F F, T.AtMost #Q ∧ nodes T ⊆ Q ∧ ∀ x, T.run x = a + ∑ j ∈ Q, c j * x j := by
  induction Q using Finset.induction_on generalizing a with
  | empty => exact ⟨.ret a, by simp [nodes]⟩
  | insert p Q new ih =>
    choose next depth sub run using ih
    refine ⟨.ask p fun b => next (a + c p * b), ?_, insert_subset_insert _ (biUnion_subset.2 fun _ _ => sub _),
      fun x => by rw [QueryAlg.run, run, sum_insert new, add_assoc]⟩
    rw [card_insert_of_notMem new]
    exact fun b => depth _

/-- Querying a random one of the disjoint sets of Lemma 6.1 is smooth and never errs. -/
theorem isSmooth_of_linear [Fintype ι] [DecidableEq F] {C : LinearCode F ι} (h : IsLCC q ρ ε (C : Set (ι → F)))
    (hε : BeatsGuessing F ε) (hρ : 0 < ρ) (hq : 0 < q) : IsSmooth q (ρ / q) 0 (C : Set (ι → F)) := by
  intro i
  have hn : (0 : ℝ) < card ι := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨i⟩)
  by_cases zero : ∀ x ∈ C, x i = 0
  · exact ⟨.pure (.ret 0), by simp [Law.support_pure],
      fun p => by rw [Law.pr_pure, nodes, ite_eq_right (notMem_empty p)]; positivity,
      fun x hx => by simp [Law.pr_pure, zero x hx]⟩
  obtain ⟨M, many, disjoint, recovers⟩ := h.exists_recovery_sets hε (i := i) (by simpa using zero)
  choose! small c combination using recovers
  choose tree depth sub run using fun Q => exists_combination Q (c Q) 0
  have nonempty : M.Nonempty := nonempty_iff_ne_empty.2 fun e => (mul_pos hρ hn).not_gt (by simpa [e] using many)
  refine ⟨(unifOn M nonempty).map tree, fun T hT => ?_, fun p => ?_, fun x hx => ?_⟩
  · obtain ⟨Q, hQ, rfl⟩ := Law.mem_support_map.1 hT
    exact (depth Q).mono (small Q (support_unifOn M nonempty ▸ hQ))
  · rw [Law.pr_map, pr_unifOn]
    gcongr
    · refine Nat.cast_le_one.2 (card_le_one.2 fun Q hQ Q' hQ' => ?_)
      rw [mem_filter] at hQ hQ'
      by_contra ne
      exact disjoint_left.1 (disjoint Q hQ.1 Q' hQ'.1 ne) (sub Q hQ.2) (sub Q' hQ'.2)
    · rw [div_mul_eq_mul_div, div_le_iff₀' (by positivity)]
      exact many.le
  · rw [Law.pr_map, sub_zero]
    refine (Law.pr_eq_one_iff.2 fun Q hQ => ?_).ge
    rw [run, zero_add, combination Q (support_unifOn M nonempty ▸ hQ) x hx]

end Correctors

open Correctors

/-- **Theorem 5.1(a).** -/
theorem manyQueryBound : ManyQueryBound := fun _ hq =>
  (smoothBound hq).bits_le (by omega) (by positivity) (by split_ifs <;> norm_num)

/-- **Theorem 5.1(b).** -/
theorem manyQueryLinearBound : ManyQueryLinearBound := by
  intro q hq
  obtain ⟨K, bound⟩ := smoothBound hq
  refine ⟨(q + 1) * K, fun F _ _ _ n ρ ε C hn hρ hρ1 hε lcc => ?_⟩
  have hq' : (1 : ℝ) ≤ q := Nat.one_le_cast.2 (by omega)
  refine (bound hn (by positivity) ((div_le_self hρ.le hq').trans hρ1) le_rfl (by positivity)
    (isSmooth_of_linear lcc hε hρ (by omega))).trans ?_
  rw [zero_mul, Real.exp_zero, mul_one, pow_mul, pow_succ' _ q, ← div_mul]
  gcongr
  grw [← two_le_card_div (A := F) hρ hρ1]
  exact_mod_cast Nat.lt_two_pow_self.le

end ThreeQueryLCC
