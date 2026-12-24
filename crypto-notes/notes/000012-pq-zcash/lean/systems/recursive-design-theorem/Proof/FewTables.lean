import Proof.FoldLevel
import Proof.NodeInterfaces
import Proof.InnerInterfaces
import Validator.Validator
/-! Outer codes are small and list few tables. -/
set_option linter.deprecated false
namespace ReadStatement
theorem codeK : CodeK := fun i m _ => by
  have e : (kd i).1 = i := Nat.mod_eq_of_lt ((by decide : ∀ i ∈ CompiledCircuits.DerivationTables.ids, i < 512) i m); have h := (fit i).1
  rw [codeN, e, if_pos ⟨m, Nat.zero_le _⟩, ← pow_k0 h]; simp only [codeU, rs, rw, lv, List.getD_cons_zero, h.2.1.2.2.2, if_true]; nlinarith [Nat.zero_le (2 ^ (8 - (shw i).s.k0) * (2 ^ (shw i).s.k0 * (shw i).s.zb + 3 * (shw i).s.zk.toNat * (capR i + (shw i).s.zb)))]
theorem fewR (pk) (n : InFew) : Few (mkR pk) := fun i l => by
  unfold mkR; dsimp only; split; swap; exact n i l
  unfold codeN; split; swap
  · exact ⟨by simp [nil], fun _ => (Set.encard_le_one_iff.2 fun a b x y => (List.length_eq_zero_iff.1 x.1).trans (List.length_eq_zero_iff.1 y.1).symm).trans (by norm_num)⟩
  have u := And.right ‹_›; have h := (fit i).1; have z := h.2.2.2 l u; have ⟨_, o⟩ := lv_ok h u
  exact ⟨⟨z.1.trans (by norm_num), z.2.2.1, z.2.2.2, by simp [codeU, rs, pre, ← List.length_eq_zero_iff]⟩, fun s => (rs_few (lv_z h u) (ix_on h u) o.2.2.1 s).trans (by exact_mod_cast z.2.1)⟩
#print axioms fewR
end ReadStatement
