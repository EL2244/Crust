import Authority.AuthorityProofs.DeviceCoordinates
import Validator.Aes
/-! The matrix that makes pc the link of blind 0 and word 1. -/
set_option linter.deprecated false
namespace ByteValidator
open ApprovalWords
theorem val_zip : ∀ s t : Str, s.length = t.length → val (.zipWith (· ^^^ ·) s t) = val s ^^^ val t
  | [], [], _ => rfl
  | a :: s, b :: t, h => by
    rw [List.zipWith_cons_cons, val, val_zip s t (Nat.succ.inj h), ← Nat.mod_add_div (val (a :: s) ^^^ _) (2 ^ 8), Nat.xor_div_two_pow, Fin.xor_val, Nat.xor_mod_two_pow, val, val]
    exact congrArg₂ _ ((Nat.xor_mod_two_pow (n := 8)).trans (congrArg₂ _ (by omega) (by omega))) (congrArg _ (congrArg₂ _ (by omega) (by omega)))
theorem word_zip {s t : Str} (h : s.length = t.length) (j) : F.word (.zipWith (· ^^^ ·) s t) j = F.word s j + F.word t j := F.ext_bit fun z l => by
  rw [F.bit_add, bit_word _ _ l, bit_word _ _ l, bit_word _ _ l, val_zip _ _ h, Nat.testBit_xor]
theorem flat_word (s : Str) : ∀ n, 16 * n ≤ s.length → ((List.range n).flatMap fun j => (F.word s j).bytes) = s.take (16 * n)
  | 0, _ => rfl
  | n + 1, h => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, flat_word s n (by omega), Nat.mul_succ, List.take_add, word_take]
    exact congrArg _ (congrArg Subtype.val (wordEquiv.left_inv ⟨_, by simp; omega⟩))
theorem lk_pc {pc : Str} (l : pc.length = 112) : lk (.zipWith (· ^^^ ·) pc (lk [] (zero 32) [])) (zero 32) [1] = pc := by
  have z : phi 0 = 0 := (phiE_apply 0).symm.trans (map_zero _)
  have n : ∀ i, F.word [] i = 0 := fun i => by simp only [F.word, lane, List.drop_nil]; rfl
  refine (List.flatMap_congr fun j m => congrArg _ ?_).trans ((flat_word pc 7 l.ge).trans (List.take_of_length_le l.le))
  have w : F.word (lk [] (zero 32) []) j = F.word (aes (zero 32) (blk j)) 0 := by
    rw [word_take, ← sl, lk, ← List.append_nil (List.flatMap _ _), sl_flat (fun _ => bytes_len _) _ _ (List.mem_range.1 m)]
    refine (wordEquiv.right_inv _).trans ?_
    simp [sum_eq, n, z, ← phiE_symm]
  simp only [sum_eq, Finset.sum_range_succ, Finset.sum_range_zero, show F.word [1] 1 = 0 from rfl, show F.word [1] 2 = 0 from rfl, z, mul_zero, add_zero, zero_add,
    show phi (F.word [1] 0) = 1 from (linMap_xb ZE (i := 0) (by decide)).trans ze_zero, mul_one]
  rw [← phiE_apply, ← phiE_symm, LinearEquiv.symm_apply_apply, word_zip (t := lk [] _ _) (l.trans (ApprovalWords.flat_len (fun _ => bytes_len _) 7).symm), w, add_left_comm, CharTwo.add_self_eq_zero, add_zero]
end ByteValidator
