import ShiftedNormRelations

/-! Kernel-checked error terms: a computable form of pinError. -/
open Finset
namespace LigeroProximity

def ch (n t : ℕ) : ℕ := n.descFactorial t / t.factorial

/-- pinError with binomials as quotients and j restricted to j ≤ s0/e (computable quickly) -/
def pinErrorC (n r k e s0 : ℕ) (Q : ℚ) : ℚ :=
  (ch n (k + e - 1 + s0 + 1)) / Q ^ (s0 + 1) + 1 / Q ^ (r * e) +
  ∑ js ∈ (Ico 1 (s0 / e + 1) ×ˢ range (s0 + 1)).filter (fun js => js.1 * e + js.2 ≤ s0),
    (ch n (k - 1 + (js.1 + 1) * (min js.2 (e - 1) + 1) + js.2)) / Q ^ (js.1 * e + js.2)

theorem pinError_le_C (n r k e s0 : ℕ) (he : 1 ≤ e) (Q : ℚ) (hQ : 0 ≤ Q) :
    pinError n r k e s0 Q ≤ pinErrorC n r k e s0 Q := by
  unfold pinError pinErrorC ch
  simp only [← Nat.choose_eq_descFactorial_div_factorial]
  refine add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity)
  intro js h
  simp only [mem_filter, mem_product, mem_Ico, mem_range] at h ⊢
  exact ⟨⟨⟨h.1.1.1, Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le he).2 (by omega))⟩, h.1.2⟩, h.2⟩
end LigeroProximity
