import NodeStrings.Proofs.StringCuts
import NextBlock.Proofs.NextBlockCalls
import NextBlock.Proofs.StateInvariant
import NextBlock.Proofs.FormReadBack
/-! Widths. -/
set_option linter.deprecated false
namespace ByteValidator.NodeStrings
open LedgerBytes ExecLedger
theorem rise_wf : ∀ fr h t (z : Str), z.length = 64 → (∀ x ∈ fr, x.length = 64) → (rise h t z fr).1.length = 64 ∧ ∀ x ∈ (rise h t z fr).2, x.length = 64
  | [], _, _, _, l, _ => ⟨l, nofun⟩
  | _ :: fr, _, _, _, l, k => by
    rw [rise]; split <;> refine (rise_wf fr _ _ _ (H_len _) fun x m => k x (.tail _ m)).imp_right (List.forall_mem_cons.2 ⟨?_, ·⟩)
    exacts [k _ (.head _), l]
theorem rec_le (f) (k : List ℕ) : ntops (record f k) ≤ k.length / 3 / 2 ^ 19 + 1 := by
  rw [← ups_size 25 (padT.getD · []) (fls_size (k.length / 3 + 1) (0 :: k)) 19, record, ntops, List.append_assoc, List.append_assoc, List.drop_left' (by simp),
    List.take_left' (by simp), val_le]
  exact Nat.mod_le ..
end ByteValidator.NodeStrings
