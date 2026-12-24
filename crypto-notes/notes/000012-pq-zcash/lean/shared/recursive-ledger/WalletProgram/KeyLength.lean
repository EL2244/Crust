import WalletProgram.Instances
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane List
theorem ofLE_lt : ∀ (l : Bytes) n, l.length ≤ n → Codec.ofLE l < 256 ^ n
  | [], _, _ => Nat.pow_pos (by decide)
  | a :: l, n + 1, h => by have := ofLE_lt l n (Nat.le_of_succ_le_succ h); have := a.toNat_lt; show a.toNat + 256 * Codec.ofLE l < _; rw [Nat.pow_succ]; omega
theorem keygen_len (s p) : (StatelessSigner.keygen s p).length ≤ p.length + 16 := by
  by_cases h : s.length = 16 ∧ p.length = 16
  · rw [StatelessSigner.len_key h.1 h.2, h.2]; decide
  · rw [StatelessSigner.keygen_eq_fast, StatelessSigner.Fast.keygen, if_neg h]; exact Nat.zero_le _
/-- a lane key is a word -/
theorem key_lt (a b) : pkOf FixedLane.prim a b < 2 ^ 256 := ofLE_lt _ 32 (Nat.le_trans (keygen_len (sec FixedLane.prim a b 0) (sec FixedLane.prim a b 2)) (Nat.add_le_add_right (length_take_le 16 _) 16))
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.key_lt
