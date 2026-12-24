import Rust.Std.Spec
import Vrf.Math.GF
/-! # Bits of numbers, for the crates that hold bits in words -/
namespace VrfRefine.Vole
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust ControlFlow
open Vrf.Math (bit bit_xor bit_of_lt)

@[simp] theorem bit_zero (i : ℕ) : bit 0 i = 0 := by simp [bit]
theorem bit_and (a b i : ℕ) : bit (a &&& b) i = bit a i * bit b i := by
  unfold bit; rw [Nat.testBit_and]; cases a.testBit i <;> cases b.testBit i <;> rfl
theorem bit_or (a b i : ℕ) : bit (a ||| b) i = bit a i + bit b i + bit a i * bit b i := by
  unfold bit; rw [Nat.testBit_or]; cases a.testBit i <;> cases b.testBit i <;> rfl
theorem bit_shr (a k i : ℕ) : bit (a >>> k) i = bit a (k + i) := by simp [bit]
theorem bit_shl (a k i : ℕ) : bit (a <<< k) i = if k ≤ i then bit a (i - k) else 0 := by
  unfold bit; rw [Nat.testBit_shiftLeft]; by_cases h : k ≤ i <;> simp [h]
theorem bit_mod (a n i : ℕ) : bit (a % 2 ^ n) i = if i < n then bit a i else 0 := by
  unfold bit; rw [Nat.testBit_mod_two_pow]; by_cases h : i < n <;> simp [h]
theorem bit_div (a n i : ℕ) : bit (a / 2 ^ n) i = bit a (n + i) := by rw [← Nat.shiftRight_eq_div_pow, bit_shr]
theorem bit_ones (n i : ℕ) : bit (2 ^ n - 1) i = if i < n then 1 else 0 := by simp [bit]
theorem bit_two_pow (n i : ℕ) : bit (2 ^ n) i = if n = i then 1 else 0 := by simp [bit, Nat.testBit_two_pow]
theorem bit_inj {a b i j : ℕ} : bit a i = bit b j ↔ a.testBit i = b.testBit j := by
  unfold bit; cases a.testBit i <;> cases b.testBit j <;> simp
theorem ext_bit {a b : ℕ} (h : ∀ i, bit a i = bit b i) : a = b := Nat.eq_of_testBit_eq fun i => bit_inj.1 (h i)
theorem lt_of_bit {a n : ℕ} (h : ∀ i, n ≤ i → bit a i = 0) : a < 2 ^ n :=
  Nat.lt_pow_two_of_testBit _ fun i l => by simpa using bit_inj.1 ((h i l).trans (bit_zero 0).symm)
theorem size128 : U128.size = 2 ^ 128 := by simp [U128.size, U128.numBits]
theorem size16 : U16.size = 2 ^ 16 := by simp [U16.size, U16.numBits]
theorem bit_high {ty} (a : UScalar ty) {i : ℕ} (h : ty.numBits ≤ i) : bit a.val i = 0 := bit_of_lt a.hBounds h
theorem word_ext {ty} {a b : UScalar ty} (h : ∀ i < ty.numBits, bit a.val i = bit b.val i) : a = b := by
  refine UScalar.eq_of_val_eq (ext_bit fun i => ?_)
  by_cases l : i < ty.numBits
  · exact h i l
  · rw [bit_high a (by omega), bit_high b (by omega)]
/-- A left shift of a word of n bits. -/
theorem bit_shl_mod (a k n i : ℕ) : bit (a <<< k % 2 ^ n) i = if k ≤ i ∧ i < n then bit a (i - k) else 0 := by
  rw [bit_mod, bit_shl]; by_cases h : k ≤ i <;> by_cases l : i < n <;> simp [h, l]

/-- The parity of a count. -/
theorem count_sum (p : ℕ → Bool) (n : ℕ) :
    (((List.range n).filter p).length : ZMod 2) = ∑ i ∈ Finset.range n, if p i then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.filter_append, List.length_append, Nat.cast_add, ih, Finset.sum_range_succ]
                 cases h : p n <;> simp [h]
theorem parity (n : ℕ) : (if n % 2 = 1 then 1 else 0 : ZMod 2) = n := by
  rw [← ZMod.natCast_mod n 2]; rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
/-- The place of the lowest set bit. -/
theorem lowest {w n : ℕ} (h : w ≠ 0) (l : w < 2 ^ n) : let t := (List.range n).findIdx w.testBit
    t < n ∧ w.testBit t ∧ ∀ i < t, w.testBit i = false := by
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero h
  have : i < n := by
    by_contra c; rw [Nat.testBit_lt_two_pow (l.trans_le (Nat.pow_le_pow_right two_pos (by omega)))] at hi; cases hi
  have a : (List.range n).findIdx w.testBit < (List.range n).length := List.findIdx_lt_length_of_exists ⟨i, by simpa, hi⟩
  refine ⟨by simpa using a, by simpa using List.findIdx_getElem (w := a), fun j hj => ?_⟩
  simpa using List.not_of_lt_findIdx hj
/-- w and w - 1 clears the lowest set bit. -/
theorem clear_lowest {w t : ℕ} (h : w.testBit t) (l : ∀ i < t, w.testBit i = false) (i : ℕ) :
    bit (w &&& (w - 1)) i = if i = t then 0 else bit w i := by
  have e : w % 2 ^ (t + 1) = 2 ^ t := Nat.eq_of_testBit_eq fun j => by
    rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
    rcases lt_trichotomy j t with c | rfl | c
    · simp [l j c]; omega
    · simp [h]
    · simp [show ¬ j < t + 1 by omega, c.ne]
  have p : 0 < 2 ^ t := by positivity
  have q : 2 ^ t < 2 ^ (t + 1) := Nat.pow_lt_pow_right one_lt_two (by omega)
  have d := Nat.div_add_mod w (2 ^ (t + 1))
  have e1 : w - 1 = 2 ^ (t + 1) * (w / 2 ^ (t + 1)) + (2 ^ t - 1) := by omega
  unfold bit
  rw [Nat.testBit_and, e1, Nat.testBit_two_pow_mul_add _ (by omega), Nat.testBit_div_two_pow]
  rcases lt_trichotomy i t with c | rfl | c
  · simp [l i c]
  · simp
  · rw [if_neg (show ¬ i < t + 1 by omega), if_neg c.ne', show i - (t + 1) + (t + 1) = i by omega, Bool.and_self]

/-! ## The transpose of a square of 128 bits by butterflies -/
def Width (w : ℕ) : Prop := w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64
/-- The columns whose place has the bit of value w clear. -/
def Left (w L : ℕ) : Prop := ∀ j < 128, bit L j = if j % (2 * w) < w then 1 else 0
theorem Left.next {w L : ℕ} (hw : Width w) (h : Left (2 * w) L) : Left w (L ^^^ L <<< w % 2 ^ 128) := fun j hj => by
  rw [bit_xor, bit_shl_mod, h j hj, h (j - w) (by omega)]
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> split_ifs <;> first | rfl | omega
theorem butterfly {w L : ℕ} (hw : Width w) (h : Left w L) (u l : ℕ) {j : ℕ} (hj : j < 128) :
    bit (u ^^^ (((u >>> w) ^^^ l) &&& L) <<< w % 2 ^ 128) j = (if j % (2 * w) < w then bit u j else bit l (j - w)) ∧
    bit (l ^^^ (((u >>> w) ^^^ l) &&& L)) j = if j % (2 * w) < w then bit u (j + w) else bit l j := by
  have two (a b : ZMod 2) : a + (a + b) * 1 = b ∧ b + (a + b) * 1 = a := by revert a b; decide
  simp only [bit_xor, bit_shl_mod, bit_and, bit_shr, h j hj, h (j - w) (by omega)]
  by_cases c : j % (2 * w) < w
  · have : ¬ (w ≤ j ∧ (j - w) % (2 * w) < w) := by rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rw [if_pos c, if_pos c, if_pos c, (two _ _).2, Nat.add_comm j w]
    refine ⟨?_, rfl⟩
    split_ifs <;> first | omega | simp
  · have : w ≤ j ∧ (j - w) % (2 * w) < w := by rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rw [if_neg c, if_neg c, if_neg c, if_pos ⟨this.1, hj⟩, if_pos this.2, show w + (j - w) = j by omega, (two _ _).1]
    simp
/-- i, with the bit of value w taken from j. -/
def mix (w i j : ℕ) : ℕ := i / (2 * w) * (2 * w) + j % (2 * w) / w * w + i % w
/-- The bits of i below w, and those of j from w on. -/
def took (w i j : ℕ) : ℕ := j / w * w + i % w
theorem took_mix {w : ℕ} (hw : Width w) (i j : ℕ) : took (2 * w) (mix w i j) (mix w j i) = took w i j := by
  unfold took mix; rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
theorem mix_lt {w i : ℕ} (hw : Width w) (h : i < 128) (j : ℕ) : mix w i j < 128 := by
  unfold mix; rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
/-- The turn that treats row i. -/
def turn (w i : ℕ) : ℕ := i / (2 * w) * w + i % w
theorem pair_places {w p : ℕ} (hw : Width w) (hp : p < 64) : let u := 2 * p - p % w
    0 < w ∧ w ≤ 64 ∧ p % w ≤ p ∧ u + w < 128 ∧ (∀ i, turn w i = p ↔ i = u ∨ i = u + w) ∧ ∀ j,
      (j % (2 * w) < w → mix w u j = u ∧ mix w j u = j ∧ mix w (u + w) j = u ∧ mix w j (u + w) = j + w) ∧
      (¬ j % (2 * w) < w → mix w u j = u + w ∧ mix w j u = j - w ∧ mix w (u + w) j = u + w ∧ mix w j (u + w) = j) := by
  unfold turn mix
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by omega, by omega, by omega, by omega, fun i => by omega, fun j => by omega⟩
theorem turn_lt {w i : ℕ} (hw : Width w) (h : i < 128) : turn w i < 64 := by
  unfold turn; rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-! ## Reads in the form l[i]! -/
theorem sget {T : Type} [Inhabited T] (s : Slice T) (i : Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i ⦃ x => x = s.val[i.val]! ⦄ := by step as ⟨x, hx⟩; rw [hx, getElem!_pos]
theorem aget {T : Type} [Inhabited T] {N : Usize} (s : Array T N) (i : Usize) (h : i.val < N.val) :
    Array.index_usize s i ⦃ x => x = s.val[i.val]! ⦄ := by step as ⟨x, hx⟩; rw [hx, getElem!_pos]

/-! ## Loops on a range of i32 from zero (after Refine.GlazeJoined.Prover.signed_loop of note 000001) -/
abbrev Span32 := core.ops.range.Range I32
abbrev next32 (it : Span32) := core.iter.range.IteratorRange.next core.iter.range.StepI32 it
theorem next32_some (r : Span32) (h : r.start.val < r.end.val) :
    ∃ s : I32, s.val = r.start.val + 1 ∧ next32 r = ok (some r.start, ⟨s, r.end⟩) := by
  have h2 : r.start.val + (1#usize : Usize).val ≤ IScalar.max .I32 := by
    have := r.end.hBounds; simp only [IScalar.max, IScalarTy.numBits] at *; scalar_tac
  refine ⟨IScalar.ofIntCore (r.start.val + (1#usize : Usize).val) (by scalar_tac), by simp, ?_⟩
  simp only [core.iter.range.IteratorRange.next, core.iter.range.StepI32, core.iter.range.IScalarStep,
    core.cmp.PartialOrdI32, core.clone.CloneI32, liftFun2, liftFun1, bind_tc_ok, core.cmp.impls.PartialOrdI32.lt,
    core.clone.impls.CloneI32.clone, core.iter.range.IScalarStep.forward_checked, dif_pos h2]
  simp [h]
theorem next32_none (r : Span32) (h : ¬ r.start.val < r.end.val) : next32 r = ok (none, r) := by
  simp only [core.iter.range.IteratorRange.next, core.iter.range.StepI32, core.iter.range.IScalarStep,
    core.cmp.PartialOrdI32, core.clone.CloneI32, liftFun2, liftFun1, bind_tc_ok, core.cmp.impls.PartialOrdI32.lt]
  simp [h]
theorem signed_loop {σ β : Type} (body : Span32 × σ → Result (ControlFlow (Span32 × σ) β)) (I : ℕ → σ → Prop)
    (post : β → Prop) (a b : I32) (n : ℕ) (ha : a.val = 0) (hb : b.val = n) (s : σ) (h0 : I 0 s)
    (hs : ∀ (i : I32) (k : ℕ) it it' s, i.val = k → k < n → next32 it = ok (some i, it') → I k s →
      body (it, s) ⦃ r => ∃ s', r = cont (it', s') ∧ I (k + 1) s' ⦄)
    (hd : ∀ it it' s, next32 it = ok (none, it') → I n s → body (it, s) ⦃ r => ∃ y, r = done y ∧ post y ⦄) :
    loop body (⟨a, b⟩, s) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => ((n : ℤ) - x.1.start.val).toNat)
    (fun x => x.1.end = b ∧ ∃ k : ℕ, x.1.start.val = (k : ℤ) ∧ k ≤ n ∧ I k x.2) _ _ _ ?_ ⟨rfl, 0, ha, Nat.zero_le _, h0⟩
  rintro ⟨it, s⟩ ⟨h1, k, h2, h3, h4⟩
  dsimp only at h1 h2 h4
  by_cases c : it.start.val < it.end.val
  · obtain ⟨t, e1, e⟩ := next32_some it c
    rw [h1] at c
    refine spec_mono (hs _ k it _ s h2 (by omega) e h4) ?_
    rintro _ ⟨s', rfl, h⟩
    exact ⟨⟨h1, k + 1, by dsimp only; omega, by omega, h⟩, by dsimp only; omega⟩
  · have e := next32_none it c
    rw [h1] at c
    refine spec_mono (hd it it s e (by rwa [show n = k by omega])) ?_
    rintro _ ⟨y, rfl, h⟩; exact h
end VrfRefine.Vole
