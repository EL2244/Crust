import Acceptance.WalletRows.LoadTests
import Acceptance.WalletRows.Calls
import Authority.AuthorityProofs.ApprovalReference
/-! Framed strings laid on calls; what rows read of them. -/
open Finset
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 4000
namespace ByteValidator.LaidStrings
open ReferenceRows
/-- Some calls in S at the sites lo .. hi - 1 give P, whatever the other calls are. -/
def Can (S : St → Prop) (lo hi : ℕ) (P : (ℕ → St) → Prop) : Prop :=
  lo ≤ hi ∧ ∃ a : ℕ → St, (∀ m, lo ≤ m → m < hi → S (a m)) ∧ ∀ a', (∀ m, lo ≤ m → m < hi → a' m = a m) → P a'
variable {S : St → Prop}
section
variable {l m m' h : ℕ} {P Q : (ℕ → St) → Prop}
theorem Can.and (p : Can S l m P) (q : Can S m' h Q) (e : m = m') : Can S l h fun a => P a ∧ Q a := by
  obtain ⟨x, a, s, p⟩ := p
  obtain ⟨y, b, t, q⟩ := q
  exact ⟨by omega, fun i => if i < m then a i else b i, fun i u v => by dsimp only; split; exacts [s i u ‹_›, t i (by omega) v],
    fun c t => ⟨p c fun i u v => (t i u (by omega)).trans (if_pos v), q c fun i u v => (t i (by omega) v).trans (if_neg (by omega))⟩⟩
theorem Can.imp (p : Can S l m P) (e : m = h) (t : ∀ a, P a → Q a) : Can S l h Q := e ▸ ⟨p.1, p.2.imp fun _ x => ⟨x.1, fun c y => t c (x.2 c y)⟩⟩
theorem Can.all (f : ℕ → ℕ) {P : ℕ → (ℕ → St) → Prop} : ∀ n, (∀ i < n, Can S (f i) (f (i + 1)) (P i)) → Can S (f 0) (f n) fun a => ∀ i < n, P i a
  | 0, _ => ⟨le_rfl, default, fun _ _ _ => by omega, fun _ _ => nofun⟩
  | n + 1, x => ((all f n fun i l => x i (by omega)).and (x n (by omega)) rfl).imp rfl fun _ y i l =>
    (Nat.lt_succ_iff_lt_or_eq.1 l).elim (y.1 i) (· ▸ y.2)
end
def blk (n t i : ℕ) (d : Str) (k l : ℕ) : UInt64 := if l < 17 then if k = n ∧ l = 16 then PAD t i else lane d (17 * k + l) else 0
/-- Calls s .. s + n absorb frame t i d. -/
def At (s n t i : ℕ) (d : Str) (a : ℕ → St) : Prop := (d.length + 7) / 136 = n ∧ ∀ k ≤ n, ∀ l < 25, X a (io s k l) = blk n t i d k l
def sts (b : ℕ → ℕ → UInt64) : ℕ → St
  | 0 => .ofFn (b 0 ·)
  | k + 1 => .ofFn fun l => (perm (sts b k))[l.1]! ^^^ b (k + 1) l
def Ins (S : St → Prop) (u : Str) : Prop := ∀ z ∈ (sponge u).1, S z
theorem can_at (s t i) {n} {d : Str} (h : (d.length + 7) / 136 = n) (z : Ins S (frame t i d)) : Can S s (s + n + 1) (At s n t i d) :=
  ⟨by omega, fun m => sts (blk n t i d) (m - s), fun m u v => z _ (by
    rw [frame_of t i d (sts (blk n t i d)) h fun k _ l v => by cases k <;> rw [sts, St_get v]; exacts [UInt64.zero_xor.symm, rfl]]
    exact List.mem_map_of_mem (List.mem_range.2 (by omega))), fun a e => ⟨h, fun k u l v => by
    have := X_io a s k v
    rw [e _ (by omega) (by omega), e _ (by omega) (by omega)] at this
    simp only [Nat.add_sub_cancel_left] at this
    cases k <;> rw [sts, St_get v] at this
    exacts [by simpa using this.symm, ((UInt64.xor_right_inj _).1 this).symm]⟩⟩
theorem can_raw (s n) (f : ℕ → UInt64) (z : ∀ m < n, S (.ofFn fun l => f (25 * m + l))) : Can S s (s + n) fun a => ∀ j < 25 * n, lnOf a (il s j) = f j :=
  ⟨by omega, fun m => .ofFn fun l => f (25 * (m - s) + l), fun m u v => z _ (by omega), fun a e j l => by
    rw [lnOf, il, if_neg (by omega), e _ (by omega) (by omega), St_get (by omega)]; congr 1; dsimp only; omega⟩
def tw (A B : Str) : Str := A ++ zero (64 - A.length) ++ B
variable {a : ℕ → St} {s n t i j c : ℕ} {d y A B : Str} {W : ℕ → F}
theorem tw_n (x : A.length = 64) (y : B.length ≤ 64) : ((tw A B).length + 7) / 136 = 0 := by simp [tw, x]; omega
theorem tw_le (x : A.length = 64) (y : B.length = 64) : (tw A B).length ≤ 8 * 16 := by simp [tw, x, y]
theorem tw_l (x : A.length = 64) (l) (m : l < 8) : lane (tw A B) (0 + l) = lane A l := by rw [tw, List.append_assoc, lane_left _ (by omega), Nat.zero_add]
theorem tw_r (x : A.length = 64) (l) : lane (tw A B) (8 + l) = lane B l := lane_right _ (by simp [x]) l
theorem sl_frame {o k} (h : o + k ≤ d.length) : sl (frame t i d) o k = sl d o k := by
  rw [frame, List.append_assoc, sl, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega), sl]
theorem lane_sl {k l} (h : 8 * l + 8 ≤ k) : lane (sl d (8 * j) k) l = lane d (j + l) := by rw [sl, lane_take _ h, lane_drop]
theorem lane_flat {f : ℕ → Str} (h : ∀ p, (f p).length = 64) : ∀ n, ((List.range n).flatMap f).length = 8 * (8 * n) ∧
    ∀ p < n, ∀ l < 8, lane ((List.range n).flatMap f) (8 * p + l) = lane (f p) l
  | 0 => ⟨rfl, nofun⟩
  | n + 1 => by
    obtain ⟨x, y⟩ := lane_flat h n
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine ⟨by rw [List.length_append, x, h]; omega, fun p u l v => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 u with u | rfl
    exacts [by rw [lane_left _ (by omega), y p u l v], lane_right _ x l]
variable (a) in
/-- y is Out of call c. -/
def Out (c : ℕ) (y : Str) : Prop := ∀ l < 8, lane y l = (perm (a c))[l]!
theorem Out.ev (o : Out a c y) (im) {k} (h : k < 4) : (out im c k).ev (xOf a) W = linMap im (F.word y k) := by
  simp only [out, ev_view, F.word, X_cons, X_nil, UInt64.xor_zero]
  rw [ln_ol _ _ (by omega), ln_ol _ _ (by omega), o _ (by omega), o _ (by omega)]
namespace At
variable (h : At s n t i d a)
include h
theorem bl (l : j < 17 * n + 16) : X a (bl s j) = lane d j := by
  rw [ByteValidator.bl, h.2 _ (by omega) _ (by omega), blk, if_pos (by omega), if_neg (by omega), Nat.div_add_mod]
theorem pad : X a (io s n 16) = PAD t i := by rw [h.2 _ le_rfl _ (by omega), blk, if_pos (by omega), if_pos ⟨rfl, rfl⟩]
theorem il (l : j < 16) : lnOf a (il s j) = lane d j := by
  rw [← h.bl (by omega), ByteValidator.bl, show j / 17 = 0 by omega, show j % 17 = j by omega]; exact UInt64.xor_zero.symm
theorem out : Out a (s + n) (H (frame t i d)) := fun l m => by
  rw [lane_H _ m, frame_of t i d (fun k => a (s + k)) h.1 fun k u l v => (X_io a s k v).trans (congrArg _ (h.2 k u l v))]
theorem str : str a s n = frame t i d := by
  have l := frame_len t i d
  have p : ByteValidator.pad (frame t i d) = frame t i d ++ [0x9F] := pad_eq_fast ▸ if_pos (by omega)
  rw [h.1] at l
  rw [ReferenceRows.str, lanes, List.flatMap_congr (g := fun j => le 8 (lane (ByteValidator.pad (frame t i d)) j).toNat) fun j m => ?_, ← lanes, lanes_lane (by simp [p, l]; omega), p,
    List.take_left' l]
  rw [lane_frame, h.1]
  split
  · subst j; rw [← h.pad, ByteValidator.bl, show (17 * n + 16) / 17 = n by omega, show (17 * n + 16) % 17 = 16 by omega]
  · rw [h.bl (by have := List.mem_range.1 m; omega)]
theorem caps : Lks a (caps s n) := Lks_rng.2 fun b u => Lks_rng.2 fun l v => List.forall_mem_singleton.2 (by
  rw [UInt64.shiftRight_zero, h.2 _ (by omega) _ (by omega), blk, if_neg (by omega)])
theorem fr {k} (e : n = k / 17) (l : d.length ≤ 8 * k) : Lks a (fr s k t i) := by
  rw [LaidStrings.fr, ← e]
  exact Lks_app.2 ⟨h.caps, List.forall_mem_cons.2 ⟨UInt64.shiftRight_zero.trans h.pad, Lks_rng.2 fun j m => List.forall_mem_singleton.2 (by
    rw [UInt64.shiftRight_zero, h.2 _ le_rfl _ (by omega), blk, if_pos (by omega), if_neg (by omega), lane_ge (by omega)])⟩⟩
theorem link (o : Out a c y) (l : j + 8 ≤ 17 * n + 16) (e : ∀ l < 8, lane d (j + l) = lane y l) : Lks a (link s j c) :=
  Lks_rng.2 fun l m => List.forall_mem_singleton.2 (by
    rw [UInt64.shiftRight_zero, X_app, X_cons, X_nil, UInt64.xor_zero, ln_ol _ _ (by omega), h.bl (by omega), e l m, o l m, UInt64.xor_self])
theorem copy {s' n' t' i' d' k} (g : At s' n' t' i' d' a) (l : j + k ≤ 16) (e : ∀ l < k, lane d l = lane d' (j + l)) : Lks a (ApprovalRefRows.copy s s' j k) :=
  Lks_rng.2 fun l m => List.forall_mem_singleton.2 (by
    rw [UInt64.shiftRight_zero, X_cons, X_cons, X_nil, UInt64.xor_zero, h.il (by omega), g.il (by omega), e l m, UInt64.xor_self])
theorem wd (im) (l : 2 * j + 1 < 17 * n + 16) : (ReferenceRows.wd im s j).ev (xOf a) W = linMap im (F.word d j) := by
  rw [ReferenceRows.wd, ev_view, F.word, h.bl l, h.bl (by omega)]
end At
theorem lin_zero {im : V} {z : F} (h : ∀ b < 128, z.bit b → im[b]! = 0) : linMap im z = 0 := by
  rw [lin_sum]; exact sum_eq_zero fun b m => by split; exacts [h b (mem_range.1 m) ‹_›, rfl]
theorem At.cut (h : At s n t i d a) (l : j < 17 * n + 16) {lo} (z : ∀ b, lo ≤ b → b < 64 → (val d).testBit (64 * j + b) = false) :
    (Ex.view (msk fun b => lo ≤ b && b < 64) (ByteValidator.bl s j) []).ev (xOf a) W = 0 := by
  rw [ev_view, h.bl l]
  refine lin_zero fun b m x => (tab_get _ m).trans (if_neg fun y => ?_)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at y
  rw [F.bit, if_pos y.2, ubit_lane _ _ y.2, z b y.1 y.2] at x; cases x
theorem bit_zero {o k b} (h : sl d o k = zero k) (u : 8 * o ≤ b) (v : b < 8 * (o + k)) : (val d).testBit b = false := by
  have := bit_sl d o k (b - 8 * o)
  rw [h, val_zero, Nat.zero_testBit, decide_eq_true (by omega), Bool.true_and, Nat.add_sub_cancel' u] at this
  exact this.symm
def pr1 (c : ℕ) (e : Ex) (k : ℕ) : Ex := .view XB [ol c (2 * k), il (c + 1) (2 * k)] [ol c (2 * k + 1), il (c + 1) (2 * k + 1)] +
  e * .view XB [il (c + 1) (2 * k), il (c + 1) (8 + 2 * k)] [il (c + 1) (2 * k + 1), il (c + 1) (8 + (2 * k + 1))]
theorem prow1 {b : Bool} {e : Ex} (o : Out a c y) (g : At (c + 1) 0 t i (tw A B) a) (x : A.length = 64) (z : (if b then B else A) = y)
    (v : e.ev (xOf a) W = .ofBool b) (k) (l : k < 4) : (pr1 c e k).ev (xOf a) W = 0 := by
  have q : ∀ j < 8, lnOf a (ol c j) ^^^ lnOf a (il (c + 1) j) = if b then lnOf a (il (c + 1) j) ^^^ lnOf a (il (c + 1) (8 + j)) else 0 := fun j m => by
    rw [ln_ol _ _ (by omega), ← o j m, g.il (by omega), g.il (by omega), tw_r x, ← j.zero_add, tw_l x j m, j.zero_add, ← z]
    cases b; exacts [UInt64.xor_self, UInt64.xor_comm _ _]
  simp only [pr1, ev_add, ev_mul, v, ev_view, lin_XB, X_cons, X_nil, UInt64.xor_zero, CharTwo.add_eq_zero, mul_comm (F.ofBool b), mul_ofBool,
    q (2 * k) (by omega), q (2 * k + 1) (by omega)]
  cases b <;> rfl
/-! A column and its path. -/
def nd (lf : ℕ → Str) (p l : ℕ) : Str := tw (tn 29 lf l (2 * (p / 2 ^ (l + 1)))) (tn 29 lf l (2 * (p / 2 ^ (l + 1)) + 1))
def Tree (s n D : ℕ) (col : ℕ → Str) (p : ℕ) (a : ℕ → St) : Prop :=
  At s n 28 0 (col p) a ∧ ∀ l < D, At (s + n + l + 1) 0 29 (l + 1) (nd (fun p => H (frame 28 0 (col p))) p l) a
variable {D p : ℕ} {col : ℕ → Str}
theorem tn_len (f : ℕ → Str) (l p) : (tn 29 (fun p => H (f p)) l p).length = 64 := by cases l <;> exact H_len _
theorem can_tree (s D) (h : ((col p).length + 7) / 136 = n) (z : ∀ u ∈ colStrs (fun p => frame 28 0 (col p)) D p, Ins S u) : Can S s (s + n + D + 1) (Tree s n D col p) :=
  (can_at s 28 0 h (z _ (.head _))).and (Can.all (s + n + · + 1) D fun l m => can_at _ _ _ (tw_n (tn_len ..) (tn_len ..).le)
    (mem_rng.1 (List.forall_mem_cons.1 z).2 l m _ (.head _))) rfl
namespace Tree
variable (h : Tree s n D col p a)
include h
theorem out : ∀ l ≤ D, Out a (s + n + l) (tn 29 (fun p => H (frame 28 0 (col p))) l (p / 2 ^ l))
  | 0, _ => by rw [pow_zero, Nat.div_one]; exact h.1.out
  | l + 1, m => (h.2 l m).out
theorem lks {k} (e : n = k / 17) (l : (col p).length ≤ 8 * k) : Lks a (fr s k 28 0 ++ rng D fun l => fr (s + n + l + 1) 16 29 (l + 1)) :=
  Lks_app.2 ⟨h.1.fr e l, Lks_rng.2 fun l m => (h.2 l m).fr rfl (tw_le (tn_len ..) (tn_len ..))⟩
theorem prow {l} (m : l < D) {e : Ex} (v : e.ev (xOf a) W = .ofBool (p.testBit l)) : ∀ k < 4, (pr1 (s + n + l) e k).ev (xOf a) W = 0 :=
  prow1 (h.out l m.le) (h.2 l m) (tn_len ..) (by rw [Nat.testBit_eq_decide_div_mod_eq, pow_succ, ← Nat.div_div_eq_div_mul]; split <;> congr 1 <;> simp at * <;> omega) v
theorem top {r q N k} {pc : Str} {e : ℕ → Ex} (g : At r 30 t i (pc ++ (List.range 64).flatMap (tn 29 (fun p => H (frame 28 0 (col p))) D)) a) (x : pc.length = 112)
    (u : q ≤ p / 2 ^ D ∧ p / 2 ^ D < q + N ∧ q + N ≤ 64) (v : ∀ j < N, (e j).ev (xOf a) W = if q + j = p / 2 ^ D then 1 else 0) (l : k < 4) :
    (ReferenceRows.out XB (s + n + D) k + .sum N fun j => e j * ReferenceRows.wd XB r (7 + 4 * (q + j) + k)).ev (xOf a) W = 0 := by
  have o := h.out D le_rfl
  generalize p / 2 ^ D = P at *
  have f := (lane_flat (tn_len (fun p => frame 28 0 (col p)) D) 64).2 P (by omega)
  rw [ev_add, o.ev _ l, ev_sum, sum_eq_single_of_mem (P - q) (mem_range.2 (by omega)) fun j u ne => by rw [ev_mul, v j (mem_range.1 u), if_neg (by omega), zero_mul],
    ev_mul, v _ (by omega), if_pos (by omega), one_mul, g.wd _ (by omega), F.word, F.word, ← f _ (by omega), ← f _ (by omega), ← lane_right (k := 14) _ x,
    ← lane_right (k := 14) _ x (_ + (_ + 1)), CharTwo.add_eq_zero]
  congr 3 <;> omega
end Tree
theorem dig_back (y : Str) {k} (l : k < 4) : linMap (msk (· < 480 - 128 * k)) (F.word y k) = F.word (y.take 60) k := F.ext_bit fun b m => by
  rw [msk_bit _ _ m, bit_word _ _ m, bit_word _ _ m, show y.take 60 = sl y 0 60 from rfl, bit_sl, Nat.zero_add]
  congr 1; exact decide_eq_decide.2 (by omega)
theorem pad_back (l : i < 7) (u : n < 2 ^ 32) : linMap (msk fun b => 32 ≤ b && b < 64) ⟨PAD 31 (tSh i 2 + n), 0⟩ = .ofNat ((0x9ff80703 + 4 * (i + 1)) * 2 ^ 32) :=
  F.ext_bit fun b m => by
    have e : (PAD 31 (tSh i 2 + n)).toNat = 2 ^ 32 * (0x9ff80703 + 4 * (i + 1)) + n := by rw [PAD, UInt64.toNat_ofNat', tSh]; omega
    rw [msk_bit _ _ m, F.bit_ofNat, Nat.testBit_mul_two_pow, F.bit]
    split
    · rw [ubit, e, Nat.testBit_two_pow_mul_add _ u]; by_cases 32 ≤ b <;> simp [*]
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show _ < 2 ^ 32 by omega) (Nat.pow_le_pow_right two_pos (by omega)))]; simp [*]
theorem name_back (y : Str) : linMap (msk (· ≠ 0)) (F.word y 0) + linMap (bitm 1) (F.word y 0) + 1 = F.word (nmf y) 0 ∧ F.word y 1 = F.word (nmf y) 1 := by
  have w : ∀ u v : F, u = F.word (u.bytes ++ v.bytes) 0 ∧ v = F.word (u.bytes ++ v.bytes) 1 := fun u v => ⟨(wordEquiv.right_inv u).symm.trans (by
    rw [F.word, lane_left _ (by simp), lane_left _ (by simp)]; rfl), (wordEquiv.right_inv v).symm.trans (by
    rw [F.word, lane_right (k := 2) _ (by simp) 0, lane_right (k := 2) _ (by simp) 1]; rfl)⟩
  exact name_of (by simp) (w _ _).1 (w _ _).2 ▸ w _ _
theorem covered_ok {P : PFile} {L} (h : P.covered L) (k : Lks a L) (j) (l : j < P.fx.size) : P.fxv (xOf a) j = 0 := by
  have e : ∀ u < 2 * P.fx.size, X a (P.half u).1 = (P.half u).2 := fun u m => by
    have := List.all_eq_true.1 h u (List.mem_range.2 m)
    simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Option.any_eq_true, Bool.and_eq_true, List.isPerm_iff] at this
    obtain z | ⟨_, -, t, x, y, z⟩ := this
    · rw [z]; rfl
    · have := k t (by simpa using Array.mem_of_getElem? x)
      rwa [z, UInt64.shiftRight_zero, ← X_perm a y] at this
  have x := e (2 * j) (by omega)
  have y := e (2 * j + 1) (by omega)
  simp only [PFile.half, show 2 * j / 2 = j by omega, show (2 * j + 1) / 2 = j by omega, show 2 * j % 2 = 0 by omega, show ¬ (2 * j + 1) % 2 = 0 by omega,
    if_true, if_false] at x y
  simp only [PFile.fxv, viewOf, lsum_lbit]
  exact CharTwo.add_eq_zero.2 (((view_eq a XB _ _).trans (lin_XB _)).trans (by rw [x, y]))
end ByteValidator.LaidStrings
