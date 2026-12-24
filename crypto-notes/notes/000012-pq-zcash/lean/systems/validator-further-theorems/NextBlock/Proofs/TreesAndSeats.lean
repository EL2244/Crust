import NextBlock.Proofs.LedgerInterface
import Acceptance.AcceptanceProofs.WalletWitness
/-! Trees, gaps, sums, seats. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option exponentiation.threshold 300
set_option maxRecDepth 4000
namespace ByteValidator.LedgerBytes
open ExecLedger
attribute [local irreducible] H name fmd lk aes sw fldB cat le
theorem po_two {y0 y1 y2 y3 B B' nu pc : Str} {p x P : ℕ} (e : P = cat [(512, val (H y0)), (512, val (H y1)), (512, p * val (H y2)), (512, p * val (H y3)), (512, val (H B)), (512, val (H B')),
    (256, val nu), (10176, x), (64, 0), (896, val pc)]) (l : nu.length = 32 ∧ pc.length = 112) : let q := portsOf P
    (q.y0 0 = H y0 ∧ q.y0 1 = H y1) ∧ (p = 1 → q.y1 0 = H y2 ∧ q.y1 1 = H y3) ∧ (p = 0 → P / 2 ^ 1024 % 2 ^ 1024 = 0) ∧ (q.B = H B ∧ q.B' = H B') ∧ le 112 (P / 2 ^ 13568) = pc ∧
    le 32 (P / 2 ^ 3072) = nu ∧ P / 2 ^ 13504 % 2 ^ 64 = 0 ∧ (∀ n < 10176, P.testBit (3328 + n) = x.testBit n) ∧ P < 2 ^ 14464 := by
  have d := fun i n => cat_at i n e
  have a : ∀ y l, le 64 (cat ((512, val (H y)) :: l)) = H y := fun y l => cat_le (H_len _) l
  simp only [portsOf]
  rw [d 0 (512 * 0) (by simp), d 1 (512 * 1) (by simp), d 2 (1024 + 512 * 0) (by simp), d 3 (1024 + 512 * 1) (by simp), d 4 2048 (by simp), d 5 2560 (by simp), d 9 13568 (by simp), d 6 3072 (by simp), d 8 13504 (by simp)]
  simp only [List.drop_succ_cons, List.drop_zero, a]
  refine ⟨⟨trivial, trivial⟩, fun h => by simp only [h, one_mul, a, and_self], fun h => ?_, ⟨trivial, trivial⟩, cat_le l.2 _, cat_le l.1 _, cat_mod _ _ _, fun n m => ?_,
    e.trans_lt ((cat_lt _).trans_eq (congrArg (2 ^ ·) (by simp)))⟩
  · rw [h, zero_mul, zero_mul, cat, cat, Nat.zero_mod, zero_add, zero_add, ← mul_assoc, ← pow_add, show (512, 0).1 + (512, 0).1 = 1024 from rfl, Nat.mul_mod_right]
  · have := congrArg (·.testBit n) (cat_mod 10176 x [(64, 0), (896, val pc)])
    simp only [Nat.testBit_mod_two_pow, m, decide_true, Bool.true_and] at this
    rw [add_comm, ← Nat.testBit_div_two_pow, d 7 3328 (by simp)]; exact this
theorem tnS_eq {t lf pad} {z : ℕ → ℕ → Bool} (h : ∀ d q, z d q → tn t lf d q = pad d) : ∀ d q, tnS t lf pad z d q = tn t lf d q
  | 0, _ => rfl
  | d + 1, q => by rw [tnS, tnS_eq h d, tnS_eq h d]; split; exacts [(h _ _ ‹_›).symm, rfl]
theorem climb_side (t lf p) : ∀ n, climb t (side (tn t lf) p) (lf p) n = tn t lf n (p / 2 ^ n)
  | 0 => by simp [climb, tn]
  | n + 1 => by
    simp only [climb, climb_side t lf p n, side, pairOf, tn, Nat.testBit_eq_decide_div_mod_eq, pow_succ, ← Nat.div_div_eq_div_mul]
    rcases Nat.even_or_odd' (p / 2 ^ n) with ⟨y, e | e⟩ <;> rw [e]
    · rw [Nat.xor_one_of_even (even_two_mul y), show 2 * y / 2 = y by omega, if_neg (by simp)]
    · rw [Nat.xor_one_of_odd (odd_two_mul_add_one y), show (2 * y + 1) / 2 = y by omega, if_pos (by simp)]; rfl
theorem gap_ex {x top : ℕ} (u : x < top) : ∀ (L : List ℕ) a, a < x → x ∉ L → let j := (L.takeWhile (· < x)).length
    j ≤ L.length ∧ (a :: L).getD j top < x ∧ x < (a :: L).getD (j + 1) top
  | [], _, h, _ => ⟨le_rfl, h, u⟩
  | b :: L, _, h, n => by
    by_cases l : b < x
    · simpa [List.takeWhile_cons, l] using gap_ex u L b l fun m => n (.tail _ m)
    · simpa [List.takeWhile_cons, l, h] using lt_of_le_of_ne (not_lt.1 l) fun e => n (e ▸ .head _)
theorem tot_take {α : Type} (f : α → ℕ) (l : List α) : ∀ n, Ord.tot (fun i => l[i]?.elim 0 f) n = ((l.take n).map f).sum
  | 0 => rfl
  | n + 1 => by
    have := tot_take f l n
    rw [Ord.tot] at this ⊢
    rw [List.range_succ, List.map_append, List.sum_append, this, List.take_add_one]
    cases e : l[n]? <;> simp [e]
theorem tot_two (f g) : Ord.tot f (2 * g + 2) = Ord.tot f (2 * g) + f (2 * g + 0) + f (2 * g + 1) := by simp [Ord.tot, List.range_succ, Nat.add_assoc]
theorem node_bl (a : Acct) (b) : ∀ d p, Acct.node {a with bl := b} d p = a.node d p
  | 0, _ => rfl
  | d + 1, _ => by rw [Acct.node, Acct.node, node_bl a b d, node_bl a b d]
theorem vk_len (z : Str) : (vk z).length = 48 := by
  have : ∀ x, (aes z x).length = 16 := aes_len z
  simp [vk, List.range_succ, this]
theorem acc_bit {O : Ord} (l : O.seats.length = O.a.t) (n : O.seats.Nodup) (i) : ∀ g, (O.acc g).testBit i = decide (i ∈ O.seats.take g)
  | 0 => by simp [Ord.acc]
  | g + 1 => by
    rw [Ord.acc, Nat.testBit_xor, acc_bit l n i g, List.take_add_one, ← l]
    split
    · rename_i u
      have : O.seats[g] ∉ O.seats.take g := fun m => by
        obtain ⟨k, v, e⟩ := List.mem_take_iff_getElem.1 m
        have := (List.Nodup.getElem_inj_iff n).1 e; omega
      rw [List.getD_eq_getElem _ _ u, List.getElem?_eq_getElem u]
      generalize O.seats[g] = y at this
      by_cases e : y = i
      · subst e; simp [this]
      · simp [Nat.testBit_two_pow_of_ne e, Ne.symm e]
    · simp [List.getElem?_eq_none (not_lt.1 ‹_›)]
theorem least_ok {p : ℕ → Bool} : ∀ n j, (∃ i < j + n, j ≤ i ∧ p i) → p (least p n j)
  | 0, _, ⟨_, _, _, _⟩ => by omega
  | n + 1, j, ⟨i, a, b, c⟩ => by
    rw [least]; split
    exacts [‹_›, least_ok n _ ⟨i, by omega, lt_of_le_of_ne b (by rintro rfl; contradiction), c⟩]
theorem avoid {N} {f g : ℕ → Str} (hf : Set.InjOn f (Finset.range N)) (hg : Set.InjOn g (Finset.range N)) {a b : List Str} (l : a.length + b.length < N) :
    ∃ i < N, f i ∉ a ∧ g i ∉ b := by_contra fun n => by
  have k : ∀ {f : ℕ → Str} (a : List Str), Set.InjOn f (Finset.range N) → ((Finset.range N).filter (f · ∈ a)).card ≤ a.length := fun a h =>
    (Finset.card_le_card_of_injOn _ (fun _ m => by simp at m ⊢; exact m.2) (h.mono (Finset.filter_subset _ _))).trans a.toFinset_card_le
  have := (Finset.card_le_card fun i m => Finset.mem_union.2 ((not_and_or.1 fun y => n ⟨i, Finset.mem_range.1 m, y⟩).imp (fun y => Finset.mem_filter.2 ⟨m, not_not.1 y⟩)
    fun y => Finset.mem_filter.2 ⟨m, not_not.1 y⟩)).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add (k a hf) (k b hg)))
  rw [Finset.card_range] at this; omega
end ByteValidator.LedgerBytes
