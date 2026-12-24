import UnpinnedLevels.WidthLemma
/-! The four Johnson shapes of Appendix A pass the tests that know_shape assumes, the Seal needs all 16 ground bits, and the assumed coding fact holds for them by the proved count. -/
open RecursiveVerifier RecursiveGate TowerProofs
namespace JohnsonShapes
def pool : Array ℕ := #[13, 52, 1, 1, 8, 1, 1 * 2 ^ 32 + 168, 3, 6, 13, 55, 19, 4, 12, 35, 19, 3, 12, 26, 17]
def sealG (g : ℕ) : Array ℕ := #[12, 50, 1, 0, 0, 1 + 256 * g, 3 * 2 ^ 32 + 167, 3, 6, 17, 27, 22, 3, 16, 23, 18, 3, 15, 19, 22]
def big : Array ℕ := #[18, 106, 1, 0, 0, 1, 2 * 2 ^ 32 + 640, 3, 7, 12, 204, 18, 5, 10, 81, 16, 4, 9, 46, 16]
def mid : Array ℕ := #[14, 106, 1, 0, 0, 1, 4 * 2 ^ 32 + 640, 2, 7, 11, 81, 17, 5, 10, 40, 16]
def shapes := [pool, sealG 16, big, mid]
/-- certificates (m, B, H) for the eleven levels -/
def certs : List (ℕ × ℕ × ℕ) := [(5, 24, 138), (6, 67, 389), (4, 117, 363), (8, 156, 1178), (8, 289, 2211), (7, 473, 2233), (2, 3, 21), (8, 23, 184), (11, 69, 529), (7, 20, 136), (9, 76, 490)]
def wi (n : Ln) (c : ℕ × ℕ × ℕ) : Ln := { n with B := 2 ^ 40, cm := c.1, cb := c.2.1, cH := c.2.2 }
instance (w : Shw) : Decidable w.okZ := by unfold Shw.okZ; dsimp only; infer_instance
theorem pass : ∀ e ∈ shapes, countB e = true ∧ (shU e).okZ ∧ ∀ n ∈ (shU e).l0 :: (shU e).ls, 2 ^ 40 ≤ (reSeven n).B ∧ ∃ c ∈ certs, (wi n c).ok 0 := by decide +kernel
section
set_option maxRecDepth 100000
/-! the remaining test of know_K on a shape (about 100 s in the kernel for the four) -/
theorem gate_pool : shB pool = true := by decide +kernel
theorem gate_seal : shB (sealG 16) = true := by decide +kernel
theorem gate_big : shB big = true := by decide +kernel
theorem gate_mid : shB mid = true := by decide +kernel
end
-- countK itself on a registry of the four shapes with empty circuit files, run as compiled code
#guard let S : Array LedgerRules.BackendDecider.Sp := (shapes.map fun e => ⟨0, 0, 0, 0, 0, e, .empty⟩).toArray
  let w := LedgerRules.BackendDecider.regKeyWide .empty S; countK ⟨w[0]!, w[1]!, w[2]!, w[3]!⟩ .empty S
theorem seal_needs_16 : countB (sealG 15) = false ∧ countB (sealG 0) = false := by decide +kernel
/-- The hypothesis of know_K on the code holds for the four shapes. -/
theorem row_fact {e} (m : e ∈ shapes) : ∀ x ∈ (shSeven e).l0 :: (shSeven e).ls, x.MutualRow ∧ 0 < x.k := fun x v => by
  obtain ⟨n, q, rfl⟩ := (List.mem_map (l := (shU e).l0 :: (shU e).ls) (f := reSeven)).1 v
  obtain ⟨l, c, -, k⟩ := (pass e m).2.2 n q
  exact ⟨mutual_row_of (n := wi n c) (m := (reSeven n).cm) k l, k.2.2.2.1⟩
/-- 132 bits a round for the four shapes, with no assumption on the code. -/
theorem know [Fintype HiddenFolds.Cl] {e} (m : e ∈ shapes) : ∃ M h z, type_of% (@know_shape _ e M h z) :=
  have M : ∀ x ∈ (shSeven e).l0 :: (shSeven e).ls, x.M := fun x v => (row_fact m x v).1.all (row_fact m x v).2
  ⟨M, (pass e m).1, (pass e m).2.1, know_shape M (pass e m).1 (pass e m).2.1⟩
example : Finite HiddenFolds.Cl := inferInstance
#print axioms pass
#print axioms row_fact
#print axioms know
end JohnsonShapes
