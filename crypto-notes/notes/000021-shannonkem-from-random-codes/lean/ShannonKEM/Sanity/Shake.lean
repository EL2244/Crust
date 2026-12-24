import ShannonKEM.Definitions.Shake
/-!
# Two test vectors for SHAKE256

The first eight bytes for the empty string and for 200 bytes `a3`, read as little-endian numbers. The
kernel evaluates them on states that are written as numbers, with 25 lanes of 64 bits.
-/
namespace ShannonKEM.Keccak

/-- Bit `i` of a number. -/
def digit (a i : ℕ) : Bit := if a.testBit i then 1 else 0

theorem digit_xor (a b i : ℕ) : digit (a ^^^ b) i = digit a i + digit b i := by
  simp only [digit, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> rfl

theorem digit_and (a b i : ℕ) : digit (a &&& b) i = digit a i * digit b i := by
  simp only [digit, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl

/-- The number whose digits in base `2 ^ w` are `g 0, ..., g (n - 1)`, each cut to `w` bits. -/
def pack (w : ℕ) (g : ℕ → ℕ) (n : ℕ) : ℕ := n.rec 0 fun j rest => rest ||| (g j % 2 ^ w) <<< (w * j)

theorem testBit_pack {w z : ℕ} (g : ℕ → ℕ) (j : ℕ) (hz : z < w) :
    ∀ n, (pack w g n).testBit (w * j + z) = (decide (j < n) && (g j).testBit z)
  | 0 => by simp [pack]
  | n + 1 => by
    have step : pack w g (n + 1) = pack w g n ||| (g n % 2 ^ w) <<< (w * n) := rfl
    rw [step, Nat.testBit_or, testBit_pack g j hz n, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
    rcases Nat.lt_trichotomy j n with h | rfl | h
    · have := Nat.mul_le_mul_left w (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at this
      simp [h, h.le, Nat.lt_succ_iff, show ¬ w * n ≤ w * j + z by omega]
    · simp [hz]
    · have := Nat.mul_le_mul_left w (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at this
      simp [h.not_gt, h.not_ge, Nat.lt_succ_iff, show ¬ w * j + z - w * n < w by omega]

/-- The state that a number writes. -/
def ofNumber (a : ℕ) : State := Vector.ofFn fun i => digit a i

/-- Lane `(x, y)`, rotated by `r` places. -/
def lane (a x y r : ℕ) : ℕ :=
  let b := a >>> (64 * (5 * (y % 5) + x % 5)) % 2 ^ 64
  b <<< r ||| b >>> (64 - r)

theorem bit_ofNumber (a x y : ℕ) {z r : ℕ} (hz : z < 64) (hr : r < 64) :
    (ofNumber a).bit x y (z + 64 - r) = digit (lane a x y r) z := by
  rw [State.bit, ofNumber, Vector.getElem_ofFn]
  simp only [digit, lane, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_mod_two_pow]
  by_cases h : r ≤ z
  · simp [h, show (z + 64 - r) % 64 = z - r by omega, show z - r < 64 by omega,
      show ¬ 64 - r + z < 64 by omega]
  · simp [h, show (z + 64 - r) % 64 = 64 - r + z by omega, show 64 - r + z < 64 by omega]

theorem bit_ofNumber_zero (a x y : ℕ) {z : ℕ} (hz : z < 64) :
    (ofNumber a).bit x y z = digit (lane a x y 0) z := by
  rw [← bit_ofNumber a x y hz (by decide)]
  simp only [State.bit, Nat.sub_zero, Nat.add_mod_right]

/-- The number with the given lanes. -/
def ofLanes (g : ℕ → ℕ → ℕ) : ℕ := pack 64 (fun j => g (j % 5) (j / 5)) 25

theorem of_eq {f : ℕ → ℕ → ℕ → Bit} (g : ℕ → ℕ → ℕ)
    (h : ∀ x < 5, ∀ y, ∀ z < 64, f x y z = digit (g x y) z) : State.of f = ofNumber (ofLanes g) :=
  congrArg Vector.ofFn <| funext fun i => by
    have split := testBit_pack (fun j => g (j % 5) (j / 5)) (i / 64) (Nat.mod_lt i (by decide : 0 < 64)) 25
    rw [Nat.div_add_mod, decide_eq_true (by omega), Bool.true_and, Nat.div_div_eq_div_mul] at split
    rw [h _ (by omega) _ _ (by omega), digit, digit, ofLanes, split]

/-- Evaluate `a` before going on. -/
def first (a : ℕ) (rest : ℕ → ℕ) : ℕ := a.rec (rest 0) fun b _ => rest (b + 1)

theorem first_eq (a : ℕ) (rest : ℕ → ℕ) : first a rest = rest a := by cases a <;> rfl

/-- The parities of a column of lanes. -/
def column (a x r : ℕ) : ℕ :=
  lane a x 0 r ^^^ lane a x 1 r ^^^ lane a x 2 r ^^^ lane a x 3 r ^^^ lane a x 4 r

/-- The steps of a round, on numbers. -/
def θOn (a : ℕ) : ℕ := ofLanes fun x y => lane a x y 0 ^^^ column a (x + 4) 0 ^^^ column a (x + 1) 1

@[inherit_doc θOn]
def ρπOn (a : ℕ) : ℕ := ofLanes fun x y => lane a (x + 3 * y) x (offset (x + 3 * y) x)

@[inherit_doc θOn]
def χιOn (c a : ℕ) : ℕ := ofLanes fun x y =>
  lane a x y 0 ^^^ (lane a (x + 1) y 0 &&& lane a (x + 2) y 0 ^^^ lane a (x + 2) y 0) ^^^
    if x = 0 ∧ y = 0 then c else 0

theorem θ_ofNumber (a : ℕ) : θ (ofNumber a) = ofNumber (θOn a) := of_eq _ fun x _ y z hz => by
  have moved (x y : ℕ) : (ofNumber a).bit x y (z + 63) = digit (lane a x y 1) z :=
    by rw [← bit_ofNumber a x y hz (show 1 < 64 by decide), Nat.add_sub_assoc (by decide)]
  simp only [parity, column, bit_ofNumber_zero _ _ _ hz, moved, digit_xor]

theorem ρπ_ofNumber (a : ℕ) : ρπ (ofNumber a) = ofNumber (ρπOn a) := of_eq _ fun x hx y z hz => by
  have all : ∀ y < 5, ∀ x < 5, offset x y < 64 := by decide
  refine bit_ofNumber _ _ _ hz ?_
  simpa only [offset, Nat.mod_mod] using all x hx ((x + 3 * y) % 5) (Nat.mod_lt _ (by decide))

theorem χι_ofNumber (c a : ℕ) : χι c (ofNumber a) = ofNumber (χιOn c a) := of_eq _ fun x _ y z hz => by
  simp only [bit_ofNumber_zero _ _ _ hz, digit_xor, digit_and, add_mul, one_mul]
  congr 1
  by_cases h : x = 0 ∧ y = 0
  · simp [h, digit]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨h'.1, h'.2.1⟩]
    simp [digit]

/-- A round on numbers. -/
def roundOn (a c : ℕ) : ℕ := first a fun a => first (θOn a) fun a => first (ρπOn a) (χιOn c)

theorem round_ofNumber (a c : ℕ) : χι c (ρπ (θ (ofNumber a))) = ofNumber (roundOn a c) := by
  rw [θ_ofNumber, ρπ_ofNumber, χι_ofNumber, roundOn, first_eq, first_eq, first_eq]

theorem permute_ofNumber (a : ℕ) : permute (ofNumber a) = ofNumber (roundConstants.foldl roundOn a) := by
  unfold permute
  induction roundConstants generalizing a with
  | nil => rfl
  | cons c rest ih => rw [List.foldl_cons, round_ofNumber, ih, List.foldl_cons]

/-- The first `n` bits of a stream, as a number. -/
def number (s : ℕ → Bit) (n : ℕ) : ℕ := pack 1 (fun i => if s i = 1 then 1 else 0) n

theorem digit_number (s : ℕ → Bit) {i n : ℕ} (h : i < n) : digit (number s n) i = s i := by
  have bit := testBit_pack (fun i => if s i = 1 then 1 else 0) i Nat.one_pos n
  rw [Nat.one_mul, Nat.add_zero, decide_eq_true h, Bool.true_and] at bit
  rw [digit, number, bit]
  exact (by decide : ∀ b : Bit, (if Nat.testBit (if b = 1 then 1 else 0) 0 then 1 else 0) = b) (s i)

/-- One block is added and permuted. -/
def absorbBlock (s : ℕ → Bit) (j a : ℕ) : ℕ :=
  first a fun a => roundConstants.foldl roundOn <| ofLanes fun x y => lane a x y 0 ^^^
    if 5 * y + x < 17 then number (fun z => s (1088 * j + 64 * (5 * y + x) + z)) 64 else 0

theorem absorb_eq (s : ℕ → Bit) : ∀ j, absorb s j = ofNumber (j.rec 0 (absorbBlock s))
  | 0 => congrArg Vector.ofFn (funext fun _ => by simp [digit])
  | j + 1 => by
    show _ = ofNumber (absorbBlock s j _)
    rw [absorb, absorb_eq s j, absorbBlock, first_eq, ← permute_ofNumber, of_eq]
    intro x _ y z hz
    rw [bit_ofNumber_zero _ _ _ hz, digit_xor]
    split
    · rw [digit_number _ hz]
    · simp [digit]

theorem output_ofNumber {a w : ℕ} (start : ℕ) (h : a >>> start % 2 ^ 64 = w) (inside : start ≤ 1024 := by decide) :
    ∀ p < 64, (ofNumber a).output (start + p) = digit w p := by
  intro p hp
  have position : 64 * (5 * ((start + p) / 320 % 5) + (start + p) / 64 % 5) + (start + p) % 64 = start + p := by
    omega
  simp only [State.output, State.bit, ofNumber, Vector.getElem_ofFn, position]
  rw [← h, digit, digit, Nat.testBit_mod_two_pow, decide_eq_true hp, Bool.true_and, Nat.testBit_shiftRight]

theorem shake256_empty : ∀ p < 64, (shake256 0 fun _ => 0).output p = digit 0x138da80b2bddb946 p := by
  rw [shake256, absorb_eq]
  simpa only [Nat.zero_add] using output_ofNumber 0 (by decide +kernel)

theorem shake256_a3 : ∀ p < 64,
    (shake256 1600 fun i => digit 0xa3 (i % 8)).output p = digit 0x04aa41d10e928acd p := by
  rw [shake256, absorb_eq]
  simpa only [Nat.zero_add] using output_ofNumber 0 (by decide +kernel)

end ShannonKEM.Keccak
