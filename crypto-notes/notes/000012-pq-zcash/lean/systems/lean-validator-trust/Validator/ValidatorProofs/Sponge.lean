import Validator.ValidatorProofs.Base
/-! Lanes of strings; the sponge from chained calls; calls of G are apart (Apart.lean). -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator
theorem St_get {f : Fin 25 → UInt64} {i} (h : i < 25) : (Vector.ofFn f)[i]! = f ⟨i, h⟩ := by simp [h]
theorem St_ext {a b : St} (h : ∀ i < 25, a[i]! = b[i]!) : a = b := Vector.ext fun i l => by simpa [l] using h i l
theorem lane_eq (s : Str) (i) : lane s i = .ofNat (val s / 2 ^ (64 * i)) := ubit_ext fun z h => by
  rw [ubit_lane _ _ h, ubit_ofNat, Nat.testBit_div_two_pow, add_comm]; simp [h]
theorem lane_ext {s t : Str} (l : s.length = t.length) (h : ∀ i, 8 * i < s.length → lane s i = lane t i) : s = t :=
  val_inj l (Nat.eq_of_testBit_eq fun n => by
    rcases lt_or_ge n (8 * s.length) with k | k
    · rw [← Nat.div_add_mod n 64, ← ubit_lane _ _ (Nat.mod_lt _ (by decide)), ← ubit_lane _ _ (Nat.mod_lt _ (by decide)), h _ (by omega)]
    · have b : ∀ u : Str, u.length = s.length → (val u).testBit n = false := fun u e => Nat.testBit_lt_two_pow ((val_lt u).trans_le (by
        rw [e, show 256 = 2 ^ 8 from rfl, ← pow_mul]; exact Nat.pow_le_pow_right two_pos k))
      rw [b s rfl, b t l.symm])
theorem lane_ge {s : Str} {i} (h : s.length ≤ 8 * i) : lane s i = 0 := by rw [lane, List.drop_of_length_le h]; rfl
theorem lane_drop (s : Str) (k i) : lane (s.drop (8 * k)) i = lane s (k + i) := by rw [lane, lane, List.drop_drop, mul_add]
theorem lane_left {s : Str} (t) {i} (h : 8 * i + 8 ≤ s.length) : lane (s ++ t) i = lane s i := by
  rw [lane, lane, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
theorem lane_right {s : Str} (t) {k} (h : s.length = 8 * k) (i) : lane (s ++ t) (k + i) = lane t i := by
  rw [← lane_drop, ← h, List.drop_left]
theorem lane_append {s : Str} (t) {k} (h : s.length = 8 * k) (i) : lane (s ++ t) i = if i < k then lane s i else lane t (i - k) := by
  split
  · exact lane_left t (by omega)
  · rw [← lane_right t h]; congr 1; omega
theorem lane_take (s : Str) {k i} (h : 8 * i + 8 ≤ k) : lane (s.take k) i = lane s i := by
  rw [lane, lane, List.drop_take, List.take_take, min_eq_left (by omega)]
theorem lane_fill (s : Str) (n i) : lane (s ++ zero n) i = lane s i := by simp [lane_eq, val_append]
@[simp] theorem lane_zero (n i) : lane (zero n) i = 0 := by simp [lane_eq]
theorem lane_le (x : UInt64) : lane (le 8 x.toNat) 0 = x := by
  rw [lane_eq, val_le, Nat.mod_eq_of_lt (b := 256 ^ 8) x.toNat_lt]; simp
/-- The string of n lanes. -/
def lanes (n : ℕ) (f : ℕ → UInt64) : Str := (List.range n).flatMap fun i => le 8 (f i).toNat
@[simp] theorem lanes_len (n f) : (lanes n f).length = 8 * n := by simp [lanes, List.length_flatMap, mul_comm]
theorem lane_lanes {n i} (f) (h : i < n) : lane (lanes n f) i = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [lanes, List.range_succ, List.flatMap_append, ← lanes, lane_append _ (lanes_len n f)]
    split
    · exact ih ‹_›
    · obtain rfl : i = n := by omega
      simp [lane_le]
theorem lanes_lane {s : Str} {n} (h : s.length = 8 * n) : lanes n (lane s) = s :=
  lane_ext (by simp [h]) fun i l => lane_lanes _ (by simpa using l)
theorem H_eq (s : Str) : H s = lanes 8 ((sponge s).2[·]!) := H_lanes s
theorem lane_H (s : Str) {i} (h : i < 8) : lane (H s) i = (sponge s).2[i]! := H_eq s ▸ lane_lanes _ h
theorem absorb_get (a s) {i} (h : i < 25) : (absorb a s)[i]! = a[i]! ^^^ if i < 17 then lane s i else 0 := by simp [absorb, h]
theorem chain_of (a : ℕ → St) : ∀ n o (z : St) (s : Str), (∀ k < n, ∀ i < 25, (a (o + k))[i]! =
    (if k = 0 then z else perm (a (o + k - 1)))[i]! ^^^ if i < 17 then lane s (17 * k + i) else 0) →
    chain n z s = ((List.range' o n).map a, if n = 0 then z else perm (a (o + n - 1)))
  | 0, _, _, _, _ => rfl
  | n + 1, o, z, s, h => by
    have e : absorb z s = a o := St_ext fun i l => by simpa [absorb_get _ _ l] using (h 0 n.succ_pos i l).symm
    rw [chain, e, chain_of a n (o + 1) _ _ fun k l i m => by
      rw [show o + 1 + k = o + (k + 1) by omega, h _ (by omega) i m, lane_drop s 17, show 17 + (17 * k + i) = 17 * (k + 1) + i by omega]
      cases k <;> simp]
    rw [List.range'_succ]
    cases n <;> simp [add_assoc, add_comm]
/-- Chained calls a 0 .. a n on the padded string are the sponge. -/
theorem sponge_of (s : Str) (a : ℕ → St) {n} (hn : s.length / 136 = n) (h : ∀ k ≤ n, ∀ i < 25, (a k)[i]! =
    (if k = 0 then (0 : UInt64) else (perm (a (k - 1)))[i]!) ^^^ if i < 17 then lane (pad s) (17 * k + i) else 0) :
    sponge s = ((List.range (n + 1)).map a, perm (a n)) := by
  rw [sponge, hn, chain_of a _ 0 _ _ fun k l i m => by rw [zero_add, h k (by omega) i m]; split <;> simp [m], List.range_eq_range']
  simp
theorem frame_len (t i d) : (frame t i d).length = 136 * ((d.length + 7) / 136) + 135 := by simp [frame]; omega
/-- The last lane of a framed call. -/
def PAD (t i : ℕ) : UInt64 := .ofNat ((i + 2 ^ 51 * t) % 2 ^ 56 + 2 ^ 56 * 0x9F)
theorem lane_frame (t i d j) : lane (pad (frame t i d)) j = if j = 17 * ((d.length + 7) / 136) + 16 then PAD t i else lane d j := by
  rw [pad_eq_fast, Fast.pad, if_pos (by rw [frame_len]; omega), frame, List.append_assoc,
    lane_append (k := 17 * ((d.length + 7) / 136) + 16) _ (by simp; omega), lane_fill]
  rcases lt_trichotomy j (17 * ((d.length + 7) / 136) + 16) with h | h | h
  · rw [if_pos h, if_neg h.ne]
  · rw [if_neg h.not_lt, if_pos h, h, Nat.sub_self, lane_eq, val_append, val_le, le_len, PAD]; simp [val]
  · rw [if_neg h.not_gt, if_neg h.ne', lane_ge (by simp; omega), lane_ge (by omega)]
/-- Chained calls on framed data of n + 1 blocks. -/
theorem frame_of (t i : ℕ) (d : Str) (a : ℕ → St) {n} (hn : (d.length + 7) / 136 = n) (h : ∀ k ≤ n, ∀ l < 25, (a k)[l]! =
    (if k = 0 then (0 : UInt64) else (perm (a (k - 1)))[l]!) ^^^ if l < 17 then if k = n ∧ l = 16 then PAD t i else lane d (17 * k + l) else 0) :
    sponge (frame t i d) = ((List.range (n + 1)).map a, perm (a n)) :=
  sponge_of _ a (by rw [frame_len]; omega) fun k g l m => by
    rw [h k g l m, lane_frame, hn]; congr 1; exact ite_congr rfl (fun _ => if_congr (by omega) rfl rfl) fun _ => rfl
/-- One call. -/
theorem frame_one (t i : ℕ) {d : Str} (hd : d.length ≤ 128) (a : St)
    (h : ∀ l < 25, a[l]! = if l < 16 then lane d l else if l = 16 then PAD t i else 0) : sponge (frame t i d) = ([a], perm a) :=
  frame_of t i d (fun _ => a) (n := 0) (by omega) fun k g l m => by
    obtain rfl : k = 0 := by omega
    rw [h l m]; rcases lt_trichotomy l 16 with e | rfl | e
    · simp [e, e.ne, e.trans]
    · simp
    · simp [e.not_gt, e.ne', show ¬ l < 17 by omega]
end ByteValidator
