import Mathlib.Tactic.NormNum.Prime
import Standards.Sec1.Requirements
import Theorems.Sec1.Conversions

/-! What the text asserts of its requirements. -/
namespace Standards.Sec1

/-- 5.1.1, 8: `EM ‖ SharedInfo₂` can be uniquely parsed. -/
theorem suffixFree_iff (values : List Bytes) :
    SuffixFree values ↔ ∀ x ∈ values, ∀ y ∈ values, ∀ EM EM', EM ++ x = EM' ++ y → EM = EM' ∧ x = y := by
  refine ⟨fun h x hx y hy EM EM' e => ?_, fun h x hx y hy ne ⟨EM, e⟩ => ne (h x hx y hy EM [] e).2⟩
  obtain rfl : x = y := by_contra fun ne =>
    (List.suffix_or_suffix_of_suffix ⟨EM, e⟩ ⟨EM', rfl⟩).elim (h x hx y hy ne) (h y hy x hx (Ne.symm ne))
  exact ⟨List.append_cancel_right e, rfl⟩

/-- 5.1.1, 8: values that end in a counter of `l` octets giving their length. -/
theorem suffixFree_of_counter (l : ℕ) {values : List Bytes}
    (h : ∀ x ∈ values, ∃ C, C <:+ x ∧ C.length = l ∧ octetsToInteger C = x.length) : SuffixFree values := by
  intro x hx y hy ne s
  obtain ⟨C, c, hC, e⟩ := h x hx
  obtain ⟨D, d, hD, e'⟩ := h y hy
  obtain rfl : C = D := (List.suffix_of_suffix_length_le (c.trans s) d (by omega)).eq_of_length (by omega)
  exact ne (s.eq_of_length (by omega))

/-- B.1: the degrees are not composite. -/
theorem table1_prime : ∀ x ∈ table1, x.1.Prime := by
  simp only [table1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; norm_num

/-- B.2.11: the last column of Table 3 gives the conditions of 3.11. -/
theorem table3_year (t : Level) {year : ℕ} (h : year ≤ 2120) : PermittedLevel year t ∧ RecommendedLevel year t ↔
    ∃ x ∈ table3, x.1 = t.val ∧ year ≤ x.2.2.2.2 := by
  obtain ⟨t, ht⟩ := t
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> simp [PermittedLevel, RecommendedLevel, table3] <;> omega

end Standards.Sec1
