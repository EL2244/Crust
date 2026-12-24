import LedgerRules.RegistryTestsLemmas
import LedgerRules.SpanWideAsNarrow
/-! The row registry: rows under the key (block matrices of k, narrow or wide, and the file's matrices) give Rows, at a named reading. -/
namespace CompiledCircuits.PaymentCircuits
variable [S : CompiledCircuits.PaymentCircuits.Shp]
open LedgerRules.BackendDecider List
open CompiledCircuits.Cfg (Asg)
variable (k : ByteArray) (b : ℕ → ByteArray) (xb : ℕ → ℕ → Bool) (ct : ℕ → CarryBlocks.Ct)
/-- the test on wide blocks and wide files; ct is advice -/
def blkW : Bool := (CarryBlocks.wideEq k && CarryBlocks.wideLt k) && [16, 17, 18].all fun i => CarryBlocks.wideOk (xb i) (ct i) (b i) (cap i)
def Real (i : ℕ) (w : Asg) : Prop := w 168 = 1#64 ∧ (∀ j < cap i, if wide i then CarryBlocks.SatW k (RowChecker.blk w j) else SatK k (RowChecker.blk w j)) ∧ (glueC (b i)).Sat w
def rdR (i : ℕ) (w : Asg) : Asg := if wide i then CarryBlocks.rdW (xb i) (ct i) w else w
variable {k b xb ct}
attribute [local irreducible] CarryBlocks.wideEq CarryBlocks.wideLt CarryBlocks.wideOk blkEq blkOk regKeyWide glueC tableC CarryBlocks.rdW in
theorem Real.rows {key i w} (e : keyOk k b key = true) (o : blkW k b xb ct = true) (r : Real k b i w) : Rows b xb i (rdR xb ct i w) := by
  simp only [keyOk, blkW, Bool.and_eq_true, all_eq_true] at e o; obtain ⟨a, s, g⟩ := r; unfold Rows rdR
  by_cases u : wide i = true
  · simp only [u, ite_true] at s ⊢; exact CarryBlocks.wide_read o.1.1 (o.2 i (by simp only [wide, decide_eq_true_eq] at u; simp only [mem_cons, not_mem_nil]; omega)) a s g
  · simp only [u, Bool.false_eq_true, ite_false] at s ⊢; exact ⟨a, fun j l => blk_bk e.1.2 (s j l), g⟩
/-- public words are kept -/
theorem rdR_pub {i w j} (l : 168 ≤ j ∧ j < 180) : rdR xb ct i w j = w j := by
  unfold rdR; split; exacts [CarryBlocks.rdW_same (by omega), rfl]
#print axioms Real.rows
#print axioms rdR_pub
end CompiledCircuits.PaymentCircuits
