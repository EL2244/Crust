import LedgerRules.StepBounds
import TowerBytes.SetupLogs
import TowerBytes.ProofFileChecker
import TowerProofs.BodyAgreement
import TowerProofs.IdealOracleImages
import TowerProofs.KeyVerifierSpec
import TowerProofs.LiftProgramChange
import TowerProofs.NlVerifier
/-! The same for the verifiers and checks of the branches that use a tower of proofs. -/
namespace StepBounds
open TowerProofs ReferenceVerifier
theorem cipher_tree {k key a h t rt m} (f : m.length ≤ 128 * 2 ^ a) (l : a ≤ h) : BlakeCipher.tree k key h t rt m = BlakeCipher.tree k key a t rt m :=
  settle (T := (BlakeCipher.tree k key · t rt m)) (fun h l => by have := pow_le l; rw [BlakeCipher.tree, if_pos (by omega)]) l
theorem image_tree {b a h t rt lim} (f : lim ≤ 1024 * (t + 2 ^ a)) (l : a ≤ h) : ByteImages.treeB b h t rt lim = ByteImages.treeB b a t rt lim :=
  settle (T := (ByteImages.treeB b · t rt lim)) (fun h l => by have := pow_le l; rw [ByteImages.treeB, if_pos (by omega)]) l
theorem image_calls {α b a h t rt lim} {k : _ → OP _ _ α} (f : lim ≤ 1024 * (t + 2 ^ a)) (l : a ≤ h) : ByteImages.treeP b h t rt lim k = ByteImages.treeP b a t rt lim k :=
  settle (T := (ByteImages.treeP b · t rt lim k)) (fun h l => by have := pow_le l; rw [ByteImages.treeP, if_pos (by omega)]) l
/-- The digest of an image below 2^37 bytes, the size that okBase admits, does not depend on the height. -/
theorem image_hash {b : ByteArray} (f : b.size < 2 ^ 37) {h} (l : 32 ≤ h) : ByteImages.treeB b h 0 true b.size = ByteImages.hash b := image_tree (by omega) l
/-- The height lg n of an image's tree holds its n pieces, and every piece is read. -/
theorem pieces_fit (n : ℕ) : n ≤ 2 ^ lg n := by unfold lg; split; omega; have := @Nat.lt_log2_self (n - 1); omega
open GSeal.ImagePinning in
theorem pieces_read (n b) : ∀ h i j, j < n → i * 2 ^ h ≤ j → j < (i + 1) * 2 ^ h → lz n b 0 j <:+: lz n b h i
  | 0, i, j, _, u, v => by obtain rfl : i = j := by omega
                           exact List.infix_refl _
  | h + 1, i, j, m, u, v => by
    show _ <:+: lz n b h (2 * i) ++ if (2 * i + 1) * 2 ^ h < n then lz n b h (2 * i + 1) else []
    rw [Nat.pow_succ] at u v
    by_cases c : j < (2 * i + 1) * 2 ^ h
    · exact (pieces_read n b h _ j m (by nlinarith) c).trans (List.prefix_append _ _).isInfix
    · rw [if_pos (by omega)]; exact (pieces_read n b h _ j m (by omega) (by nlinarith)).trans (List.suffix_append _ _).isInfix
theorem eq_count : ∀ n m (r : LV) c, r.length ≤ n → r.length ≤ m → eqtF n r c = eqtF m r c
  | n, m, [], _, _, _ => by cases n <;> cases m <;> rfl
  | 0, _, _ :: _, _, f, _ | _ + 1, 0, _ :: _, _, _, f => by simp at f
  | _ + 1, _ + 1, [_], _, _, _ => rfl
  | n + 1, m + 1, a :: b :: r, c, f, g => by
    simp only [List.length_cons] at f g
    simp only [eqtF]
    rw [eq_count n m (List.take _ _) _ (by simp; omega) (by simp; omega), eq_count n m (List.drop _ _) _ (by simp; omega) (by simp; omega)]
theorem halves_count : ∀ n m e, e ≤ 2 ^ n → n ≤ m → Vk.halves m e = Vk.halves n e
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, _, h, _ => if_neg (by omega)
  | n + 1, m + 1, e, h, l => by rw [Vk.halves, Vk.halves, halves_count n m _ (by omega) (by omega)]
theorem tensor_count (f) : ∀ n m a b, b ≤ a + 2 ^ n → n ≤ m → btF (m + 1) f a b = btF (n + 1) f a b
  | n, m, a, b, h, l => by
    rw [btF, btF]; split; rfl; split; rfl
    match n, m with
    | 0, _ => omega
    | n + 1, m + 1 => rw [tensor_count f n m _ _ (by omega) (by omega), tensor_count f n m _ _ (by omega) (by omega)]
/-- split and mon give none when the count runs out, and an answer does not change at a larger count. -/
theorem split_more (k) : ∀ n m r s, split k n r = some s → n ≤ m → split k m r = some s
  | n + 1, m + 1, r, s, h, l => by
    simp only [ReferenceVerifier.split] at h ⊢; split at h
    · next c => obtain ⟨q, u, v⟩ := Option.bind_eq_some_iff.1 h; rw [if_pos c, u]; exact split_more k n m _ _ v (by omega)
    · next c => rw [if_neg c, h]
theorem mon_more (U : KeccakPrograms.Prog) (x) : ∀ n m i s, U.mon x n i = some s → n ≤ m → U.mon x m i = some s
  | n + 1, m + 1, i, s, h, l => by
    have ih := fun i s h => mon_more U x n m i s h (by omega)
    rw [KeccakPrograms.Prog.mon] at h ⊢; split at h
    · exact h
    · split at h
      · next e => rw [ih _ _ e]; exact h
      · cases h
    · split at h
      · next p q => rw [ih _ _ p, ih _ _ q]; exact h
      · cases h
    · cases h
/-- The reader of operations meets the refused code 3 at the end of its section, so a larger count gives the same list. -/
theorem ops_count (co u z) (e : ∀ i, z ≤ i → u i = 3) : ∀ n m i a, z ≤ i + n → z ≤ i + m → ByteImages.ops co u n i a = ByteImages.ops co u m i a
  | 0, 0, _, _, _, _ => rfl
  | 0, _ + 1, i, _, f, _ => by rw [ByteImages.ops, ByteImages.ops, e i f]; rfl
  | _ + 1, 0, i, _, _, f => by rw [ByteImages.ops, ByteImages.ops, e i f]; rfl
  | n + 1, m + 1, i, a, f, g => by
    rw [ByteImages.ops, ByteImages.ops]; split <;> first | rfl | exact ops_count co u z e n m _ _ (by omega) (by omega)
#print axioms cipher_tree
#print axioms image_tree
#print axioms image_calls
#print axioms image_hash
#print axioms pieces_read
#print axioms eq_count
#print axioms halves_count
#print axioms tensor_count
#print axioms split_more
#print axioms mon_more
#print axioms ops_count
end StepBounds
