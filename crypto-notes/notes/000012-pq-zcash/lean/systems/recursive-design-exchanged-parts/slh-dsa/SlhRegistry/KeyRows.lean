import SlhRegistry.RegistryTests
import LedgerRules.SpanWideAsNarrow
/-! The SLH-DSA registry: rows under the key (block matrices of k, narrow or wide, and the file's matrices, for sl the region's rows) give Rows, at a named reading. -/
namespace CompiledCircuits.SlhRegistry
variable [S : CompiledCircuits.SlhRegistry.Shp]
open LedgerRules.BackendDecider List
open CompiledCircuits.Cfg (Asg)
variable (k : ByteArray) (b : ℕ → ByteArray) (xb : ℕ → ℕ → Bool) (ct : ℕ → CarryBlocks.Ct)
/-- the test on wide blocks and wide files; ct is advice -/
def blkW : Bool := (CarryBlocks.wideEq k && CarryBlocks.wideLt k) && [16, 17, 18].all fun i => CarryBlocks.wideOk (xb i) (ct i) (b i) (cap i)
def Real (i : ℕ) (w : Asg) : Prop := w 168 = 1#64 ∧ (∀ j < cap i, ¬ (i = 14 ∧ reg j) → if wide i then CarryBlocks.SatW k (RowChecker.blk w j) else SatK k (RowChecker.blk w j)) ∧ (glueC (b i)).Sat w ∧ (i = 14 → SlhRows.RegH (b 0) (cap 14 / 512) w)
/-- the reading of sl: region columns move up, a copy of block 511 stands in their place -/
def rdM (w : Asg) (x : ℕ) := if 2 ^ 22 ≤ x then w (x - 2 ^ 22) else if reg (x / 256) then w (256 * 511 + x % 256) else w x
omit S in
theorem bk_lo {L z y} (h : Leaf.BK L z) (e : ∀ x < 256, y x = z x) : Leaf.BK L y := by
  simp (disch := omega) only [Leaf.BK, Leaf.Gate, Block.SelRel, Block.AluRel, Block.cin, Leaf.d4, e] at h ⊢
  exact ⟨h.1, fun u l b => (h.2.1 u l b).trans (e _ (by unfold Block.inW; split <;> omega)).symm, h.2.2⟩
omit S in
theorem rd_mv (w x) : rdM w (mvc x) = w x := by
  unfold mvc rdM; split
  · rw [if_pos (by omega), Nat.add_sub_cancel]
  · next h => rw [not_or] at h; rw [if_neg h.2, if_neg h.1]
omit S in
theorem mv_holds {w r} (h : RowChecker.Row.Holds w r) : (mvL r).Holds (rdM w) := by
  have a : ∀ l : List (ℕ × TowerField.T), TowerField.lcv (rdM w) (l.map fun e => (mvc e.1, e.2)) = TowerField.lcv w l := fun l => by induction l <;> simp_all [TowerField.lcv, rd_mv]
  rw [mvL, RowChecker.holds_norm, RowChecker.Row.Holds, a, ← h]; generalize r.ps = l; induction l <;> simp_all [TowerField.dotv]
def rdR (i : ℕ) (w : Asg) : Asg := if i = 14 then rdM w else if wide i then CarryBlocks.rdW (xb i) (ct i) w else w
variable {k b xb ct}
attribute [local irreducible] CarryBlocks.wideEq CarryBlocks.wideLt CarryBlocks.wideOk blkEq blkOk regKey glueC tableC CarryBlocks.rdW SlhRows.RegH in
theorem Real.rows {key i w} (e : keyOk k b key = true) (o : blkW k b xb ct = true) (r : Real k b i w) : RowsS b xb i (rdR xb ct i w) := by
  simp only [keyOk, blkW, Bool.and_eq_true, all_eq_true] at e o; obtain ⟨a, s, g, x⟩ := r; unfold RowsS rdR; split
  · next u =>
    subst u; have c := S.ok.2.2.2.2.2.2.1; have v : up (rdM w) = w := funext fun y => by rw [up, rdM, if_pos (by omega), Nat.add_sub_cancel]
    refine ⟨⟨a, fun j l => ?_, fun r m => by obtain ⟨q, n, rfl⟩ := Array.mem_map.1 m; exact mv_holds (tableC_holds g q n)⟩, v.symm ▸ ⟨a, g, x rfl⟩, fun y l => by rw [v, rdM, if_neg (by omega), show (256 * 1023 + y) / 256 = 1023 by omega]; rfl⟩
    refine bk_lo (blk_bk e.1.2 (s (if reg j then 511 else j) (by split <;> omega) (by split; decide; simp [*]))) fun x y => ?_
    unfold RowChecker.blk rdM; rw [if_neg (by omega), show (256 * j + x) / 256 = j by omega, show (256 * j + x) % 256 = x by omega]; split <;> rfl
  replace s := fun j l => s j l (by simp [*]); unfold Rows
  by_cases u : wide i = true
  · simp only [u, ite_true] at s ⊢; exact CarryBlocks.wide_read o.1.1 (o.2 i (by simp only [wide, decide_eq_true_eq] at u; simp only [mem_cons, not_mem_nil]; omega)) a s g
  · simp only [u, Bool.false_eq_true, ite_false] at s ⊢; exact ⟨a, fun j l => blk_bk e.1.2 (s j l), g⟩
/-- public words are kept -/
theorem rdR_pub {i w j} (l : 168 ≤ j ∧ j < 180) : rdR xb ct i w j = w j := by
  unfold rdR; split; (unfold rdM; rw [if_neg (by omega), show j / 256 = 0 by omega]; rfl)
  split; exacts [CarryBlocks.rdW_same (by omega), rfl]
#print axioms Real.rows
#print axioms rdR_pub
end CompiledCircuits.SlhRegistry
