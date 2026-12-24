import BranchLedger.ByteEncoding
/-! Any rules run on bytes; a seam at work. -/
namespace BranchLedgers
open LoggedLedger.Frame Real
theorem Real.side_exists (L : Type) [Field L] (R : Rules) (d : ∀ b, R.dT b ≤ 32) : ∃ V : Side L, V.R = R :=
  ⟨⟨⟨zero 31, zero_len _⟩, 2, 0, fun _ => z64, 0, fun _ => ⟨zero 48, zero_len _⟩, 0, 0, R, d, fun _ => ⟨2 ^ 14 - 1, by decide⟩, fun _ _ => z64,
    fun _ _ _ _ _ => wd_ne _ _, fun _ => [], fun _ => List.not_mem_nil, fun _ _ => some 256, fun _ _ _ _ _ => true⟩, rfl⟩
/-- Life falls to 1,000 and the tree grows at t0 = 40,000: an old root is held to t0 + 100, then dropped; only new anchors are cited. -/
theorem Rules.seam : let R := two 40000 100 1000 26 (by decide)
    R.cites 0 37000 39999 ∧ R.KeepR 100 40099 37000 ∧ ¬ R.KeepR 100 40100 37000 ∧ ¬ R.cites 1 39999 40000 ∧ R.cites 1 40000 40000 := by
  intro R
  have s : ∀ u, R.Seam u ↔ u = 39999 := fun u => by simp only [R, two, Seam, tm, Ne, Prod.mk.injEq]; split_ifs <;> first | omega | contradiction
  simp only [cites, KeepR, s, decide_eq_true_eq]
  refine ⟨⟨by decide, by omega⟩, .inr ⟨_, by decide, rfl, by decide⟩, fun h => h.elim (by decide) (by omega), fun h => ?_, by decide, ?_⟩
  · exact absurd (h.2 _ (by decide) rfl).2 (by decide)
  · rintro _ _ rfl; decide
end BranchLedgers
