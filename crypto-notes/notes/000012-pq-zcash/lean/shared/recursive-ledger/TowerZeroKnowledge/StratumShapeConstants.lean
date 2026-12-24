import TowerZeroKnowledge.ClosedZkTheorems
open TowerProofs TowerProofs.CellTableRel
set_option exponentiation.threshold 6000
set_option synthInstance.maxSize 4000
/-- (cb, NI, ZN, H, nr, t, r, As, gq, mx), 2^11 points a stratum; margin 4 + mx -/
def shpOK (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Prop := let (cb, NI, ZN, H, nr, t, r, As, gq, mx) := s
  nlX mx (t * 2 ^ 11) (8 * (nr * 2 ^ cb) + 4 + 16) H (r + 1) As t gq ∧ hzOK cb NI ZN H nr t ∧ 16 * H + max r 127 ≤ 2048
/-- at margin 8: the V and S leaves of the graded files (H = 99, 107) and a smaller shape of each (H = 81, 87); controls: none holds at margin 9, and two margin-4 shapes fail at margin 5 -/
theorem shp_strata : (∀ s ∈ [(1, 12, 32, 81, 39, 25, 176, 1879, 17, 4), (1, 12, 32, 87, 36, 26, 187, 2008, 14, 4), (1, 12, 32, 99, 39, 26, 208, 2225, 17, 4), (1, 12, 32, 107, 36, 27, 218, 2441, 15, 4)], shpOK s) ∧
    ∀ s ∈ [(1, 12, 32, 81, 39, 25, 176, 1879, 17, 5), (1, 12, 32, 87, 36, 26, 187, 2008, 14, 5), (1, 12, 32, 99, 39, 26, 208, 2225, 17, 5), (1, 12, 32, 107, 36, 27, 218, 2441, 15, 5), (1, 12, 32, 81, 39, 25, 176, 1878, 13, 1), (1, 12, 32, 87, 36, 25, 186, 1985, 15, 1)], ¬ shpOK s := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, shpOK, nlX, Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
#print axioms shp_strata
