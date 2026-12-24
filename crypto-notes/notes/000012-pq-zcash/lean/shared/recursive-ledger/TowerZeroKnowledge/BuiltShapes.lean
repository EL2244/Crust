import TowerZeroKnowledge.ClosedZkTheorems
/-! The shape hypotheses hold for the three built shapes, with the least and with the built mask set; what is left is the size of a coin cell and the columns that the circuit names. -/
namespace TowerProofs.CellTableRel
variable {Cell : Type} [Fintype Cell] {c c' : Coin Cell} {G : ℕ → ℕ → ℕ → TowerField.Lc} {o cb NI ZN H nr t nb r As gq mx j2 : ℕ}
theorem shp (k : nlX mx (t * 2 ^ nb) (8 * (nr * 2 ^ cb) + 4 + 16) H (r + 1) As t gq ∧ (0 < t ∧ t ≤ 32 ∧ nb ≤ 16 ∧ gq ≤ 128 ∧ 16 * H + max r 127 ≤ 2048) ∧ hzOK cb NI ZN H nr t) (j : j2 ≤ 24) (m : 8 ≤ c.n ∧ r < c'.n) (x : mx ≤ 8)
    (col : ∀ c, (∃ k s I, c ∈ (G k s I).map (·.1)) ∨ (o ≤ c ∧ c < o + 16) → c % 256 < 122 + 2 * nr) :
    Shp c c' cb NI ZN H nr G o t nb r As gq mx j2 (mkMin j2 (np cb NI) ZN t (8 * (nr * 2 ^ cb))) ∧ Shp c c' cb NI ZN H nr G o t nb r As gq mx j2 (mkAll ZN (8 * (nr * 2 ^ cb))) :=
  ⟨⟨k.1, m, k.2.1, k.2.2, col, j, fun _ _ => id, min_all k.2.2 _, x⟩, ⟨k.1, m, k.2.1, k.2.2, col, j, min_all k.2.2 _, fun _ _ => id, x⟩⟩
/-- (cb, NI, H, nr, t, r, As, gq), ZN = 32, nb = 11: one shape, and two more with two values of NI each (NI 11, 12 and NI 12, 13) -/
theorem menu : ∀ s ∈ [(0, 11, 98, 39, 26, 192, 2347, 15), (1, 11, 58, 37, 23, 138, 1343, 14), (1, 12, 58, 37, 23, 138, 1343, 14), (1, 12, 90, 37, 25, 191, 2044, 16), (1, 13, 90, 37, 25, 191, 2044, 16)],
    let (cb, NI, H, nr, t, r, As, gq) := s
    nlX 0 (t * 2 ^ 11) (8 * (nr * 2 ^ cb) + 4 + 16) H (r + 1) As t gq ∧ (0 < t ∧ t ≤ 32 ∧ 11 ≤ 16 ∧ gq ≤ 128 ∧ 16 * H + max r 127 ≤ 2048) ∧ hzOK cb NI 32 H nr t := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, nlX0, nlOK, Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
#print axioms shp
#print axioms menu
end TowerProofs.CellTableRel
