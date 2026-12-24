import WalletProgram.IssuedCards
import LedgerRules.LaneDeviceAddresses
import LedgerRules.CoreLeak
import LedgerRules.SigBytesPairs
import HostLayer.HostCore
import ByteInstance.TransportCodec
import RowVerifier.LimbArithmetic
/-! The counts on which wallets, hosts, signers and the row verifier recurse do not run out, or running out refuses. -/
namespace StepBounds
open LedgerRules LedgerRules.ChainCircuits

/-! Counts taken from the length of the input. -/
theorem leak_chunks {α} {C} (c : 0 < C) : ∀ n (l : List α), l.length ≤ n → (CoreLeakView.chunks C n l).flatten = l
  | 0, [], _ => rfl
  | n + 1, l, f => by rw [CoreLeakView.chunks, List.flatten_cons, leak_chunks c n _ (by simp; omega), List.take_append_drop]
/-- With pieces of c, a count n is enough for c · n items: the length itself, or 8 pieces of 64 for a table of 512 rows. -/
theorem row_cut {α} {c} : ∀ n m (l : List α), l.length ≤ c * n → l.length ≤ c * m →
    CompiledCircuits.BlakeRowVerifier.cut c n l = CompiledCircuits.BlakeRowVerifier.cut c m l
  | n, m, [], _, _ => by cases n <;> cases m <;> rfl
  | 0, _, _ :: _, f, _ | _ + 1, 0, _ :: _, _, f => by simp at f
  | n + 1, m + 1, a :: l, f, g => by
    rw [Nat.mul_succ] at f g
    simp only [CompiledCircuits.BlakeRowVerifier.cut]; rw [row_cut n m _ (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)]
theorem host_merge {α} (k : α → Nat) : ∀ n m x y, x.length + y.length ≤ n → x.length + y.length ≤ m → HostCore.mrg k n x y = HostCore.mrg k m x y
  | n, m, [], _, _, _ => by cases n <;> cases m <;> rfl
  | n, m, _ :: _, [], _, _ => by cases n <;> cases m <;> rfl
  | 0, _, _ :: _, _ :: _, f, _ | _ + 1, 0, _ :: _, _ :: _, _, f => by simp at f
  | n + 1, m + 1, a :: x, b :: y, f, g => by
    simp only [List.length_cons] at f g
    simp only [HostCore.mrg]
    rw [host_merge k n m x (b :: y) (by simp; omega) (by simp; omega), host_merge k n m (a :: x) y (by simp; omega) (by simp; omega)]
theorem merge_length {α} (k : α → Nat) : ∀ n x y, (HostCore.mrg k n x y).length = x.length + y.length
  | 0, x, y => by simp [HostCore.mrg]
  | _ + 1, [], y => by simp [HostCore.mrg]
  | _ + 1, _ :: _, [] => by simp [HostCore.mrg]
  | n + 1, a :: x, b :: y => by simp only [HostCore.mrg]; split <;> simp [merge_length k n] <;> omega
/-- The two halves that srt merges have the length that it passes to mrg. -/
theorem sort_length {α} (k : α → Nat) : ∀ n l, (HostCore.srt k n l).length = l.length
  | 0, l => by simp [HostCore.srt]
  | _ + 1, [] | _ + 1, [_] => rfl
  | n + 1, a :: b :: l => by simp only [HostCore.srt, merge_length, sort_length k n, List.length_take, List.length_drop]; omega
theorem host_sort {α} (k : α → Nat) : ∀ n m l, l.length ≤ n + 1 → l.length ≤ m + 1 → HostCore.srt k n l = HostCore.srt k m l
  | n, m, [], _, _ | n, m, [_], _, _ => by cases n <;> cases m <;> rfl
  | 0, _, _ :: _ :: _, f, _ | _ + 1, 0, _ :: _ :: _, _, f => by simp at f
  | n + 1, m + 1, a :: b :: l, f, g => by
    simp only [List.length_cons] at f g
    simp only [HostCore.srt]
    rw [host_sort k n m _ (by simp; omega) (by simp; omega), host_sort k n m (List.drop _ _) (by simp; omega) (by simp; omega)]
open HushGames.OnceLinks in
theorem makers_first (S) : ∀ n m l, l.length ≤ n → l.length ≤ m → order S n l = order S m l
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, [], _, _ | _ + 1, 0, [], _, _ => rfl
  | n + 1, m + 1, l, f, g => by
    simp only [order]; split
    · rename_i y h; have : y.2.length + 1 = l.length := (Lane.pick_perm h).length_eq
      rw [makers_first S n m _ (by omega) (by omega)]
    · rfl

/-! Trees over the keys and leaves of a transparent account: the height 7 holds 128 words, and 4 holds 16. -/
theorem halved {a n : Nat} (f : n + 2 ≤ 2 ^ (a + 1)) : min ((n + 2 + 1) / 2) (n + 2) ≤ 2 ^ a ∧ n + 2 - (n + 2 + 1) / 2 ≤ 2 ^ a := by
  rw [Nat.pow_succ] at f; omega
open TransparentLane in
theorem keys_root (net t) : ∀ a h l, l.length ≤ 2 ^ a → a ≤ h → troot net t h l = troot net t a l
  | a, h, [], _, _ | a, h, [_], _, _ => by cases a <;> cases h <;> rfl
  | 0, _, _ :: _ :: _, f, _ => by simp at f
  | a + 1, h + 1, x :: y :: l, f, g => by
    have ⟨p, q⟩ := halved f
    simp only [troot]; rw [keys_root net t a h _ (by simpa using p) (by omega), keys_root net t a h (List.drop _ _) (by simpa using q) (by omega)]
open TransparentLane in
theorem keys_path (net t) : ∀ a h l i, l.length ≤ 2 ^ a → a ≤ h → tpath net t h l i = tpath net t a l i
  | a, h, [], _, _, _ | a, h, [_], _, _, _ => by cases a <;> cases h <;> rfl
  | 0, _, _ :: _ :: _, _, f, _ => by simp at f
  | a + 1, h + 1, x :: y :: l, i, f, g => by
    have ⟨p, q⟩ := halved f
    simp only [tpath]
    rw [keys_root net t a h _ (by simpa using q) (by omega), keys_root net t a h (List.take _ _) (by simpa using p) (by omega),
      keys_path net t a h _ i (by simpa using p) (by omega), keys_path net t a h (List.drop _ _) _ (by simpa using q) (by omega)]
open HushGames.OnceLinks in
theorem keys_calls (net) : ∀ a h l, l.length ≤ 2 ^ a → a ≤ h → trC net h l = trC net a l
  | a, h, [], _, _ | a, h, [_], _, _ => by cases a <;> cases h <;> rfl
  | 0, _, _ :: _ :: _, f, _ => by simp at f
  | a + 1, h + 1, x :: y :: l, f, g => by
    have ⟨p, q⟩ := halved f
    simp only [trC]
    rw [keys_root net 5 a h _ (by simpa using p) (by omega), keys_root net 5 a h (List.drop _ _) (by simpa using q) (by omega),
      keys_calls net a h _ (by simpa using p) (by omega), keys_calls net a h (List.drop _ _) (by simpa using q) (by omega)]
theorem keys_tree : ∀ a h l, l.length ≤ 2 ^ a → a ≤ h → Safe.tb h l = Safe.tb a l
  | a, h, [], _, _ | a, h, [_], _, _ => by cases a <;> cases h <;> rfl
  | 0, _, _ :: _ :: _, f, _ => by simp at f
  | a + 1, h + 1, x :: y :: l, f, g => by
    have ⟨p, q⟩ := halved f
    simp only [Safe.tb]; rw [keys_tree a h _ (by simpa using p) (by omega), keys_tree a h (List.drop _ _) (by simpa using q) (by omega)]

/-! Running out gives none, and an answer does not change at a larger count. -/
theorem nonce_more (p) : ∀ n m t k, ChainSigSet.grind p n t = some k → n ≤ m → ChainSigSet.grind p m t = some k
  | n + 1, m + 1, t, k, h, l => by
    simp only [ChainSigSet.grind] at h ⊢; split at h
    · rwa [if_pos ‹_›]
    · rw [if_neg ‹_›]; exact nonce_more p n m _ k h (by omega)
theorem number_more : ∀ n m b i z, WalletNet.getN n b i = some z → n ≤ m → WalletNet.getN m b i = some z
  | 0, _, _, _, _, h, _ => by cases h
  | n + 1, m + 1, b, i, z, h, l => by
    simp only [WalletNet.getN] at h ⊢; split at h; cases h
    rw [if_neg ‹_›]; split at h; rwa [if_pos ‹_›]
    rw [if_neg ‹_›]; split at h
    · rename_i e; rw [number_more n m b _ _ e (by omega)]; exact h
    · cases h
end StepBounds
