import TowerZeroKnowledge.BuiltShapes
import TowerZeroKnowledge.LiftListPhase
open TowerProofs TowerProofs.CellTableRel TowerProofs.ReferenceVerifier
set_option exponentiation.threshold 6000
/-- shape conditions (nlOK, sizes, hzOK) for the leaves V and S -/
theorem leaf_shapes : ∀ s ∈ [(81, 39, 176, 1878, 13), (87, 36, 186, 1985, 15)], let (H, nr, r, As, gq) := s
    nlOK (25 * 2 ^ 11) (8 * (nr * 2 ^ 1) + 4 + 16) H (r + 1) As 25 gq ∧ (0 < 25 ∧ 25 ≤ 32 ∧ 11 ≤ 16 ∧ gq ≤ 128 ∧ 16 * H + r + 127 ≤ 2048) ∧ hzOK 1 12 32 H nr 25 := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, nlOK, Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
/-- lzOK and hideS's size test at the chosen numbers (C 14, H 29, sp 20, nu 30, lb 11, la 13) -/
theorem top_sizes (f : Fmt) (c : f.C = 14) (h : f.H = 29) (s : f.sp = 20) (u : f.nu = 30) (p : Fin (2 ^ 20)) : ∀ x ∈ [(0, 90, 23040), (1, 88, 44800), (2, 87, 88320), (3, 87, 176384), (4, 87, 354304), (5, 87, 708608), (6, 87, 1413120)],
    f.gg = x.1 → f.nU = x.2.1 → lzOK f x.2.2 p ∧ 11 + 4 ≤ f.sp ∧ TowerProofs.ReferenceVerifier.lg (f.gg + max f.sp (19 + f.gg + 11)) ≤ 6 := by
  intro x m g n; have := p.2; simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [lzOK, bmT, shU, g, n, c, h, s, u, this, and_true] <;> decide
#print axioms leaf_shapes
#print axioms top_sizes
