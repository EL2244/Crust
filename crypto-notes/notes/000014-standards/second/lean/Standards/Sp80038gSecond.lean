import Standards.Basic

/-!
# SP 800-38G, Methods for Format-Preserving Encryption (March 2016, updated August 2016), second text

Section 6 allows any equivalent set of steps. Here strings become numbers once, by positional notation in one
of the two orders of 4.1, and both modes are instances of the one Feistel structure of 4.5, a recurrence on
numbers. A concatenation of fields is written as the number that it represents. `Theorems/Sp80038gSecond`
states the same with real logarithms, residue classes and strings of bytes.
-/
namespace Standards.Sp80038gSecond

variable {radix m n s t : Nat}

/-! ## 4 Preliminaries -/

/-- 4.1: a string of `m` numerals. -/
abbrev Numerals (radix m : Nat) := Vector (Fin radix) m

/-- 4.1: the order of significance, decreasing for FF1 and increasing for FF3. -/
inductive Order
  | decreasing
  | increasing

/-- 4.1: the exponent that belongs to a position, and also the position that belongs to an exponent. -/
def Order.place : Order → Fin m → Fin m
  | decreasing => Fin.rev
  | increasing => id

theorem sum_lt (digit : Fin m → Fin radix) :
    (List.ofFn fun e : Fin m => (digit e).val * radix ^ e.val).sum < radix ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have := ih fun e => digit e.castSucc
    have := Nat.mul_le_mul_right (radix ^ m) (digit (.last m)).isLt
    simp [List.ofFn_succ_last, Nat.pow_succ, Nat.succ_mul, Nat.mul_comm (radix ^ m), -List.ofFn_succ] at *
    omega

/-- 4.1: the number that a string represents, the sum of its numerals times powers of the base. -/
def Order.number (o : Order) (X : Numerals radix m) : Fin (radix ^ m) :=
  ⟨(List.ofFn fun e : Fin m => X[o.place e].val * radix ^ e.val).sum, sum_lt _⟩

/-- 4.1: the string that represents a number. The numeral with exponent `e` is `⌊x / radix^e⌋ mod radix`. -/
def Order.numerals [NeZero radix] (o : Order) (m : Nat) (x : Fin (radix ^ m)) : Numerals radix m :=
  .ofFn fun j => .ofNat radix (x.val / radix ^ (o.place j).val)

/-- 4.2: a byte is a numeral in base 256. -/
def Order.ofBytes (o : Order) (X : Vector Byte s) : Fin (256 ^ s) := o.number (X.map (·.toFin))
def Order.bytes (o : Order) (s : Nat) (x : Fin (256 ^ s)) : Vector Byte s := (o.numerals s x).map .ofFin

/-- 4.3: a block, as the 16 bytes of Section 5. -/
abbrev Block := Vector Byte 16

/-- 4.5: the choices that make a mode. `F` takes the round and the number that one part represents, and has
the key, `n` and the tweak built in. -/
structure Feistel (radix n : Nat) where
  order : Order
  rounds : Nat
  u : Fin (n + 1)
  F : (i : Fin rounds) → Fin (radix ^ if i.val % 2 = 0 then n - u else u) → Nat

namespace Feistel
variable [NeZero radix] (S : Feistel radix n)

/-- 4.5: the length of `A_i`. That of `B_i` is `len (i + 1)`. -/
def len (i : Nat) : Nat := if i % 2 = 0 then S.u else n - S.u

omit [NeZero radix] in
theorem len_add (i : Nat) : S.len i + S.len (i + 1) = n := by unfold len; split <;> split <;> omega

omit [NeZero radix] in
theorem len_succ (i : Nat) : S.len (i + 1) = if i % 2 = 0 then n - S.u else S.u := by
  unfold len; split <;> split <;> omega

/-- Figure 1: the numbers that `A_i` and `B_i` represent. -/
structure State (i : Nat) where
  A : Fin (radix ^ S.len i)
  B : Fin (radix ^ S.len (i + 1))

/-- 4.5: a string as `A_i` followed by `B_i`, and back. -/
def split (i : Nat) (X : Numerals radix n) : S.State i :=
  have := S.len_add i
  ⟨S.order.number (.ofFn fun j => X[j.val]), S.order.number (.ofFn fun j => X[S.len i + j.val])⟩

def join {i : Nat} (x : S.State i) : Numerals radix n :=
  (S.order.numerals _ x.A ++ S.order.numerals _ x.B).cast (S.len_add i)

/-- 4.5: the output of the round function on `B_i`, which is `A_(i+1)`. -/
def output (i : Nat) (h : i < S.rounds) (B : Fin (radix ^ S.len (i + 1))) : Nat :=
  S.F ⟨i, h⟩ (B.cast (by rw [len_succ]))

/-- Figure 1, left: row `i` from row 0. -/
def forward (x : S.State 0) : (i : Nat) → i ≤ S.rounds → S.State i
  | 0, _ => x
  | i + 1, h =>
    let ⟨A, B⟩ := forward x i (by omega)
    ⟨B, (A.val + S.output i h B) mod radix ^ S.len (i + 2)⟩

/-- Figure 1, right: row 0 from row `i`. -/
def backward : (i : Nat) → i ≤ S.rounds → S.State i → S.State 0
  | 0, _, x => x
  | i + 1, h, ⟨A, B⟩ => backward i (by omega) ⟨(B.val - S.output i h A) mod radix ^ S.len i, A⟩

/-- 4.4. -/
def encrypt (X : Numerals radix n) : Numerals radix n := S.join (S.forward (S.split 0 X) S.rounds (by omega))
def decrypt (X : Numerals radix n) : Numerals radix n := S.join (S.backward S.rounds (by omega) (S.split _ X))

end Feistel

/-- Algorithm 1. -/
def NUM_radix (X : Numerals radix m) : Fin (radix ^ m) :=
  -- 1., 2., 3.
  Order.decreasing.number X

/-- Algorithm 2. -/
def NUM (X : Vector Byte s) : Fin (256 ^ s) :=
  -- 1., 2., 3.
  Order.decreasing.ofBytes X

/-- Algorithm 3. -/
def STR [NeZero radix] (m : Nat) (x : Fin (radix ^ m)) : Numerals radix m :=
  -- 1i., 1ii., 2.
  Order.decreasing.numerals m x

/-- Algorithm 4. -/
def REV (X : Numerals radix m) : Numerals radix m :=
  -- 1., 2.
  X.reverse

/-- Algorithm 5. -/
def REVB (X : Vector Byte s) : Vector Byte s :=
  -- 1., 2.
  X.reverse

/-- Algorithm 6, on the sequence of blocks. -/
def PRF (CIPH_K : Block → Block) (X : List Block) : Block :=
  -- 1., 2., 3., 4.
  X.foldl (fun Y X_j => CIPH_K (Y ^^^ X_j)) (.replicate 16 0)

/-! ## 5 Mode specifications -/

/-- 5: the prerequisites that both modes have, with the requirements that 5.1 and 5.2 share. -/
structure Format where
  radix : Nat
  minlen : Nat
  maxlen : Nat
  base : 2 ≤ radix ∧ radix ≤ 2 ^ 16
  domain : 100 ≤ radix ^ minlen
  range : 2 ≤ minlen ∧ minlen ≤ maxlen

instance (f : Format) : NeZero f.radix := ⟨by have := f.base; omega⟩

/-- 5: a supported length of numeral strings. -/
def Format.Supports (f : Format) (n : Nat) : Prop := f.minlen ≤ n ∧ n ≤ f.maxlen

/-- A.: the recommended size of the smallest domain. -/
def Format.Recommended (f : Format) : Prop := 1000000 ≤ f.radix ^ f.minlen

namespace FF1

/-- 5.1. -/
structure Parameters extends Format where
  maxTlen : Nat
  short : maxlen < 2 ^ 32

/-- 5.1: the lengths of the inputs of Algorithms 7 and 8. -/
def Parameters.Accepts (p : Parameters) (n t : Nat) : Prop := p.Supports n ∧ t ≤ p.maxTlen ∧ t < 2 ^ 32

/-- Algorithm 7: the number of bytes in `radix^v - 1`, the greatest number that a part represents. -/
def b (radix v : Nat) : Nat :=
  -- 3.
  (radix ^ v - 1).log2 / 8 + 1

theorem le_b (radix v : Nat) : radix ^ v ≤ 256 ^ b radix v := by
  have := Nat.lt_log2_self (n := radix ^ v - 1)
  have : 2 ^ ((radix ^ v - 1).log2 + 1) ≤ 2 ^ (8 * b radix v) := Nat.pow_le_pow_right (by decide) (by unfold b; omega)
  rw [Nat.pow_mul, show 2 ^ 8 = 256 from rfl] at this; omega

/-- Algorithm 7: the multiple of four from `b + 4` to `b + 7`. -/
def d (b : Nat) : Nat :=
  -- 4.
  (b + 7) / 4 * 4

/-- Algorithm 7: the fixed block, whose fields have 1, 1, 1, 3, 1, 1, 4 and 4 bytes. -/
def P (radix n t : Nat) (h : radix ≤ 2 ^ 16 ∧ n < 2 ^ 32 ∧ t < 2 ^ 32) : Block :=
  -- 5.
  Order.decreasing.bytes 16 ⟨1 * 256 ^ 15 + 2 * 256 ^ 14 + 1 * 256 ^ 13 + radix * 256 ^ 10 + 10 * 256 ^ 9
    + n / 2 % 256 * 256 ^ 8 + n * 256 ^ 4 + t, by omega⟩

theorem fields_lt {k b T i x : Nat} (fits : t + 1 + b ≤ k * 16) (hT : T < 256 ^ t) (hi : i < 256) (hx : x < 256 ^ b) :
    T * 256 ^ (16 * k - t) + i * 256 ^ b + x < (256 ^ 16) ^ k := by
  have room : 256 ^ (b + 1) ≤ 256 ^ (16 * k - t) := Nat.pow_le_pow_right (by decide) (by omega)
  have low := Nat.mul_le_mul_right (256 ^ b) (Nat.succ_le_of_lt hi)
  have high := Nat.mul_le_mul_right (256 ^ (16 * k - t)) (Nat.succ_le_of_lt hT)
  rw [← Nat.pow_add, show t + (16 * k - t) = 16 * k by omega, Nat.succ_mul] at high
  rw [Nat.succ_mul] at low; rw [Nat.pow_succ] at room; rw [← Nat.pow_mul]; omega

/-- Algorithm 7: the fewest blocks that hold the tweak at the left end, and the round number and `b` bytes for
`x` at the right end. A block is a numeral in base `256^16`. -/
def Q (T : Vector Byte t) (b : Nat) (i : Fin 256) (x : Fin (256 ^ b)) : Vector Block (ceilDiv (t + 1 + b) 16) :=
  let k := ceilDiv (t + 1 + b) 16
  -- 6i.
  (STR k ⟨(NUM T).val * 256 ^ (16 * k - t) + i.val * 256 ^ b + x.val,
    fields_lt (le_ceilDiv_mul ..) (NUM T).isLt i.isLt x.isLt⟩).map (Order.decreasing.bytes 16)

/-- Algorithm 7: the number in the leading `d` bytes of the expansion of `R`. -/
def y (CIPH_K : Block → Block) (R : Block) (d : Nat) (h : ceilDiv d 16 ≤ 256 ^ 16) : Nat :=
  let k := ceilDiv d 16
  -- 6iii.
  let blocks : Vector Block k := .ofFn fun j =>
    if j.val = 0 then R else CIPH_K (R ^^^ Order.decreasing.bytes 16 (j.castLE h))
  -- 6iv.
  (NUM_radix (blocks.map NUM)).val / 256 ^ (16 * k - d)

theorem d_le {v : Nat} (h : radix ≤ 2 ^ 16 ∧ v < 2 ^ 32) : ceilDiv (d (b radix v)) 16 ≤ 256 ^ 16 := by
  have : radix ^ v ≤ 2 ^ (16 * v) := Nat.pow_mul .. ▸ Nat.pow_le_pow_left h.1 v
  have : (radix ^ v - 1).log2 ≤ 16 * v := by
    by_cases zero : radix ^ v - 1 = 0
    · simp [zero]
    · exact Nat.le_of_lt ((Nat.log2_lt zero).2 (by omega))
  unfold ceilDiv d b; omega

/-- Algorithm 7 and Algorithm 8, as far as they agree. -/
def feistel (CIPH_K : Block → Block) (p : Parameters) (T : Vector Byte t) (n : Nat) (h : p.Accepts n t) :
    Feistel p.radix n :=
  have limits : p.radix ≤ 2 ^ 16 ∧ n < 2 ^ 32 ∧ t < 2 ^ 32 :=
    ⟨p.base.2, Nat.lt_of_le_of_lt h.1.2 p.short, h.2.2⟩
  let b := b p.radix (n - n / 2)
  { order := .decreasing
    rounds := 10
    -- 1.
    u := ⟨n / 2, by omega⟩
    F i x :=
      have : (p.radix ^ if i.val % 2 = 0 then n - n / 2 else n / 2) ≤ 256 ^ b :=
        Nat.le_trans (Nat.pow_le_pow_right (Nat.pos_of_neZero _) (by split <;> omega)) (le_b ..)
      -- 6ii.
      let R := PRF CIPH_K (P p.radix n t limits :: Q T b (i.castLE (by decide)) (x.castLE this))
      y CIPH_K R (d b) (d_le (by omega)) }

/-- Algorithm 7. -/
def Encrypt (CIPH_K : Block → Block) (p : Parameters) (T : Vector Byte t) (X : Numerals p.radix n)
    (h : p.Accepts n t := by bound) : Numerals p.radix n :=
  -- 2., 6v., 6vi., 6vii., 6viii., 6ix., 7.
  (feistel CIPH_K p T n h).encrypt X

/-- Algorithm 8. -/
def Decrypt (CIPH_K : Block → Block) (p : Parameters) (T : Vector Byte t) (X : Numerals p.radix n)
    (h : p.Accepts n t := by bound) : Numerals p.radix n :=
  -- 1., 2., 3., 4., 5., 6i., 6ii., 6iii., 6iv., 6v., 6vi., 6vii., 6viii., 6ix., 7.
  (feistel CIPH_K p T n h).decrypt X

end FF1

namespace FF3

/-- 5.2. The longer part of the longest string represents numbers below `2^96`. -/
structure Parameters extends Format where
  short : radix ^ ceilDiv maxlen 2 ≤ 2 ^ 96

/-- Algorithm 9: the left half of the tweak in odd rounds and the right half in even rounds. -/
def W (T : Vector Byte 8) (i : Nat) : Fin (2 ^ 32) :=
  -- 3., 4i.
  if i % 2 = 0 then .ofNat _ (NUM T).val else ⟨(NUM T).val / 2 ^ 32, by omega⟩

/-- Algorithm 9: the number that the block `P` represents. -/
def P (W i : Fin (2 ^ 32)) (x : Fin (2 ^ 96)) : Fin (256 ^ 16) :=
  -- 4ii.
  ⟨(W.val ^^^ i.val) * 2 ^ 96 + x.val, by have := Nat.xor_lt_two_pow W.isLt i.isLt; omega⟩

/-- Algorithm 9 and Algorithm 10, as far as they agree. Both the numerals and the bytes of the key and the
blocks are in increasing order of significance (4.6). -/
def feistel (CIPH : Vector Byte s → Block → Block) (K : Vector Byte s) (p : Parameters) (T : Vector Byte 8)
    (n : Nat) (h : p.Supports n) : Feistel p.radix n where
  order := .increasing
  rounds := 8
  -- 1.
  u := ⟨ceilDiv n 2, by unfold ceilDiv; omega⟩
  F i x :=
    have : (p.radix ^ if i.val % 2 = 0 then n - ceilDiv n 2 else ceilDiv n 2) ≤ 2 ^ 96 :=
      Nat.le_trans (Nat.pow_le_pow_right (Nat.pos_of_neZero _)
        (by have := h.2; unfold ceilDiv; split <;> omega)) p.short
    -- 4iii., 4iv.
    Order.increasing.ofBytes (CIPH (REVB K)
      (Order.increasing.bytes 16 (P (W T i) (i.castLE (by decide)) (x.castLE this))))

/-- Algorithm 9. -/
def Encrypt (CIPH : Vector Byte s → Block → Block) (K : Vector Byte s) (p : Parameters) (T : Vector Byte 8)
    (X : Numerals p.radix n) (h : p.Supports n := by bound) : Numerals p.radix n :=
  -- 2., 4v., 4vi., 4vii., 4viii., 5.
  (feistel CIPH K p T n h).encrypt X

/-- Algorithm 10. -/
def Decrypt (CIPH : Vector Byte s → Block → Block) (K : Vector Byte s) (p : Parameters) (T : Vector Byte 8)
    (X : Numerals p.radix n) (h : p.Supports n := by bound) : Numerals p.radix n :=
  -- 1., 2., 3., 4i., 4ii., 4iii., 4iv., 4v., 4vi., 4vii., 4viii., 5.
  (feistel CIPH K p T n h).decrypt X

end FF3
end Standards.Sp80038gSecond
