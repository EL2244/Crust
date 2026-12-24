import Standards.Rfc8439Second
import Theorems.Basic
import Theorems.Basic.Binary
import Mathlib.Algebra.Order.Floor.Div

/-! RFC 8439 in Mathlib's terms, and the proofs that the definitions which run compute the same. -/
namespace Standards.Rfc8439Second.Mathematics
open Polynomial

/-! ## Numbers -/

theorem val_digit (β x i : ℕ) [NeZero β] : (digit β x i).val = x / β ^ i % β := by
  rw [digit, val_mod, ← Int.natCast_mod, Int.toNat_natCast]

/-- 1.1: digits and numbers are those of Mathlib's bijection. -/
theorem number_eq {β n : ℕ} (d : Vector (Fin β) n) : number d = finFunctionFinEquiv fun i : Fin n => d[i] := by
  rw [finFunctionFinEquiv_apply, Fin.sum_univ_def]; rfl

theorem digit_number {β n : ℕ} [NeZero β] (d : Vector (Fin β) n) (i : Fin n) : digit β (number d) i = d[i] :=
  Fin.ext (by rw [val_digit, number_eq, ← finFunctionFinEquiv_symm_apply_val, Equiv.symm_apply_apply])

theorem testBit_digit (w x i j : ℕ) : (digit (2 ^ w) x i).val.testBit j = (j < w && x.testBit (w * i + j)) := by
  rw [val_digit, ← pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, add_comm]

theorem octets_eq (n x : ℕ) : octets n x = bytesLE (.ofNat (8 * n) x) := by
  ext i hi j hj
  simp only [octets, bytesLE, Vector.getElem_ofFn, BitVec.getElem_extractLsb', BitVec.getLsbD_ofNat]
  rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofFin, testBit_digit]; simp [hj, show 8 * i + j < 8 * n by omega]

theorem natOfBytesLE_octets (n x : ℕ) : natOfBytesLE (octets n x) = x % 256 ^ n := by
  rw [octets_eq, natOfBytesLE_bytesLE, BitVec.toNat_ofNat, pow_mul]; rfl

/-! ## ChaCha20 -/

/-- 2.1: a word as a vector over GF(2), with its places counted modulo 32. -/
def bits (x : Word) (i : ZMod 32) : ZMod 2 := (x.val / 2 ^ i.val : ℕ)

theorem bits_eq (x : Word) (i : ZMod 32) : bits x i = bit (x.val.testBit i.val) := by
  rw [bits, Nat.testBit_eq_decide_div_mod_eq, ← ZMod.natCast_mod]
  rcases Nat.mod_two_eq_zero_or_one (x.val / 2 ^ i.val) with h | h <;> simp [h, bit]

theorem bits_injective : Function.Injective bits := fun x y h =>
  Fin.ext (Nat.eq_of_testBit_eq fun i => by
    by_cases hi : i < 32
    · have := congrFun h i
      simp only [bits_eq, ZMod.val_natCast, Nat.mod_eq_of_lt hi] at this
      revert this; cases x.val.testBit i <;> cases y.val.testBit i <;> decide
    · have (z : Word) : z.val.testBit i = false :=
        Nat.testBit_lt_two_pow (z.isLt.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 hi)))
      rw [this, this])

theorem testBit_roll (n : Fin 32) (x : Word) (j : ℕ) (h : j < 32) :
    (roll n x).val.testBit j = x.val.testBit ((j + (32 - n)) % 32) := by
  have hx := x.isLt
  have : (roll n x).val = 2 ^ n.val * (x.val % 2 ^ (32 - n.val)) + x.val / 2 ^ (32 - n.val) ∧
      x.val / 2 ^ (32 - n.val) < 2 ^ n.val := by
    have e : 2 ^ 32 = 2 ^ n.val * 2 ^ (32 - n.val) := by rw [← pow_add]; congr 1; omega
    simp only [roll, Fin.val_add, val_digit, pow_zero, pow_one, Nat.div_one]
    have ⟨pA, pB⟩ := And.intro (Nat.two_pow_pos n) (Nat.two_pow_pos (32 - n))
    generalize x.val = y, 2 ^ n.val = A, 2 ^ (32 - n.val) = B at *
    have high : y / B < A := Nat.div_lt_of_lt_mul (by rwa [mul_comm, ← e])
    have := Nat.mul_le_mul_left A (Nat.succ_le_of_lt (Nat.mod_lt y pB))
    rw [Nat.mul_succ] at this
    rw [e, Nat.mul_mod_mul_left, Nat.mul_div_mul_left _ _ pA, Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)]
    exact ⟨rfl, high⟩
  rw [this.1, Nat.testBit_two_pow_mul_add _ this.2, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow]
  split
  · congr 1; omega
  · rw [decide_eq_true (by omega), Bool.true_and]; congr 1; omega

/-- 2.1: `^` is the sum of vectors, `<<< n` the cyclic shift towards the high places, `+` the sum of residues. -/
theorem bits_xor (x y : Word) : bits (xor x y) = bits x + bits y := by
  ext i; simp [bits_eq, xor, bit_xor]

theorem bits_roll (n : Fin 32) (x : Word) (i : ZMod 32) : bits (roll n x) (i + n.val) = bits x i := by
  have := i.val_lt
  rw [bits_eq, bits_eq, testBit_roll _ _ _ (ZMod.val_lt _), ZMod.val_add, ZMod.val_natCast]
  congr 2; omega

theorem cast_add (x y : Word) : ((x + y).val : ZMod (2 ^ 32)) = x.val + y.val := by
  rw [Fin.val_add, ZMod.natCast_mod, Nat.cast_add]

theorem cell_spec : (∀ r c, row (cell r c) = r ∧ column (cell r c) = c) ∧ ∀ i, cell (row i) (column i) = i := by decide

/-- 2.3: the state as a matrix. -/
def matrix : State ≃ Matrix (Fin 4) (Fin 4) Word where
  toFun s r c := s[cell r c]
  invFun M := .ofFn fun i => M (row i) (column i)
  left_inv s := by ext i hi; simp only [Vector.getElem_ofFn, cell_spec.2]; rfl
  right_inv M := by ext r c; simp [cell_spec.1]

private theorem matrix_apply (s : State) (r c) : matrix s r c = s[cell r c] := rfl

/-- 2.3: the quarter round on each column. -/
def columnRound : Function.End (Matrix (Fin 4) (Fin 4) Word) := fun M r c => (quarter (.ofFn (M · c)))[r]

/-- 2.3: row `r` turns by `m r` places, which for `m = 1` makes the diagonals columns. -/
def shear (m : Fin 4) : Function.End (Matrix (Fin 4) (Fin 4) Word) := fun M r c => M r (c + m * r)

def diagonalRound := shear (-1) * columnRound * shear 1

theorem rounds_eq (s : State) : rounds s = (round 1 ∘ round 0)^[10] s := by
  simp [rounds, List.finRange_succ]

attribute [local irreducible] quarter

theorem matrix_final (s : State) :
    matrix (final s) = ((diagonalRound * columnRound) ^ 10) (matrix s) + matrix s := by
  have step (m : Fin 4) (s) : matrix (round m s) = (shear (-m) * columnRound * shear m) (matrix s) := by
    refine funext fun r => funext fun c => .trans ?_ (rfl : shear (-m) (columnRound (shear m (matrix s))) r c = _)
    have : c + -m * r = c - m * r := by revert c m r; decide
    simp only [matrix_apply, shear, columnRound, round, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta,
      cell_spec.1, this]
  have zero : shear 0 = 1 := funext fun M => by ext r c; simp [shear, Function.End.one_def]
  have : matrix (rounds s) = ((diagonalRound * columnRound) ^ 10) (matrix s) := by
    rw [rounds_eq]
    refine (Function.Semiconj.iterate_right (gb := diagonalRound * columnRound) (fun s => ?_) 10).eq s
    simp only [Function.comp, step, neg_zero, zero, one_mul, mul_one]; rfl
  rw [← this]; ext1 r c; exact Vector.getElem_ofFn ..

/-- 2.2: the four numbers are replaced, and the others are left alone. -/
theorem QUARTERROUND_eq (x y z w : Fin 16) (s : State) (h) : QUARTERROUND #v[x, y, z, w] s h =
    let q := quarter #v[s[x], s[y], s[z], s[w]]
    s |>.set x q[0] |>.set y q[1] |>.set z q[2] |>.set w q[3] := by
  ext1 i hi
  simp [Fin.ext_iff] at h
  simp only [QUARTERROUND, Vector.getElem_ofFn, Vector.getElem_set]
  by_cases x.val = i <;> by_cases y.val = i <;> by_cases z.val = i <;> by_cases w.val = i <;>
    first | omega | simp [List.finIdxOf?_cons, Fin.ext_iff, *]

/-- 2.3: the list of quarter rounds. -/
theorem round_eq (s : State) :
    round 0 s = (s |> (QUARTERROUND #v[0, 4, 8, 12] ·) |> (QUARTERROUND #v[1, 5, 9, 13] ·)
      |> (QUARTERROUND #v[2, 6, 10, 14] ·) |> (QUARTERROUND #v[3, 7, 11, 15] ·)) ∧
    round 1 s = (s |> (QUARTERROUND #v[0, 5, 10, 15] ·) |> (QUARTERROUND #v[1, 6, 11, 12] ·)
      |> (QUARTERROUND #v[2, 7, 8, 13] ·) |> (QUARTERROUND #v[3, 4, 9, 14] ·)) := by
  have four (f : Fin 4 → Word) : Vector.ofFn f = #v[f 0, f 1, f 2, f 3] := by ext1 i hi; interval_cases i <;> rfl
  simp only [QUARTERROUND_eq, round, four, Vector.getElem_set, Fin.getElem_fin, Fin.coe_ofNat_eq_mod, Nat.reduceMod,
    Nat.reduceEqDiff, ↓reduceIte]
  constructor <;> ext1 i hi <;> interval_cases i <;>
    simp only [Vector.getElem_set, Vector.getElem_ofFn, Nat.reduceEqDiff, ↓reduceIte] <;>
    simp [cell, row, column, Fin.add_def, Fin.sub_def, Fin.neg_def]

/-! ## Poly1305 -/

/-- 2.5: clamping is a projection on the values that have the required form. -/
theorem clamp_spec (r) : Clamped (clamp r) ∧ (Clamped r ↔ clamp r = r) := by
  have : Clamped (clamp r) := by simp [Clamped, clamp]; omega
  refine ⟨this, fun h => ?_, fun h => h ▸ this⟩
  ext i hi
  simp [Clamped] at h
  interval_cases i <;> simp [clamp] <;> omega

/-- 2.5: the polynomial of a message, without a constant term. -/
noncomputable def polynomial (message : Bytes) : (ZMod P)[X] :=
  ∑ i ∈ Finset.range (message.length ⌈/⌉ 16), monomial (message.length ⌈/⌉ 16 - i)
    (natOfBytesLE ((message.drop (16 * i)).take 16 ++ [1]) : ℕ)

theorem testBit_natOfBytesLE (X : Bytes) (i : ℕ) :
    (natOfBytesLE X).testBit i = (X[i / 8]?.map (·.getLsbD (i % 8))).getD false := by
  rw [← natOfBitsLsb_bitsOfBytesLsb, testBit_natOfBitsLsb, getElem?_bitsOfBytesLsb]

theorem digit_natOfBytesLE (w : ℕ) (X : Bytes) (i : ℕ) :
    (digit (2 ^ (8 * w)) (natOfBytesLE X) i).val = natOfBytesLE ((X.drop (w * i)).take w) :=
  Nat.eq_of_testBit_eq fun j => by
    rw [testBit_digit, testBit_natOfBytesLE, testBit_natOfBytesLE, List.getElem?_take, List.getElem?_drop,
      show (8 * w * i + j) / 8 = w * i + j / 8 by rw [mul_assoc]; omega,
      show (8 * w * i + j) % 8 = j % 8 by rw [mul_assoc]; omega]
    by_cases h : j < 8 * w <;> simp [h, show j / 8 < w ↔ j < 8 * w by omega]

theorem coefficient_eq (message : Bytes) (i : ℕ) :
    coefficient message i = natOfBytesLE ((message.drop (16 * i)).take 16 ++ [1]) := by
  have (X : Bytes) : natOfBytesLE (X ++ [1]) = natOfBytesLE X + 256 ^ X.length := by
    induction X with
    | nil => rfl
    | cons b X ih => simp only [natOfBytesLE, List.cons_append, List.foldr_cons, List.length_cons] at *; rw [ih]; ring
  rw [this, ← digit_natOfBytesLE 16, List.length_take, List.length_drop]; rfl

/-- 2.5: the tag is the value of the polynomial at `r`, plus `s`, modulo `2^128`. -/
theorem poly1305_eq (key : OneTimeKey) (message : Bytes) : natOfBytesLE (poly1305 key message) =
    (((polynomial message).eval (key.r : ZMod P)).val + key.s) % 2 ^ 128 := by
  have : message.length ⌈/⌉ 16 = ceilDiv message.length 16 := Nat.ceilDiv_eq_add_pred_div ..
  rw [poly1305, natOfBytesLE_octets, accumulator, ← ZMod.val_natCast P, ← Fin.sum_univ_def, polynomial, eval_finsetSum,
    this, Finset.sum_range]
  refine congrArg (fun x : ZMod P => (x.val + key.s) % 2 ^ 128) ?_
  push_cast
  exact Finset.sum_congr rfl fun i _ => by
    rw [eval_monomial, coefficient_eq, Fin.val_rev, Nat.sub_add_eq, Nat.sub_add_cancel (by omega)]; rfl

/-! ## The AEAD construction -/

/-- 2.8: the padding is the shortest that reaches a multiple of 16. -/
theorem padded_spec (X : Bytes) : ∃ k, IsLeast {k | 16 ∣ X.length + k} k ∧ padded X = X ++ List.replicate k 0 :=
  ⟨_, ⟨by simp; omega, fun k => by simp; omega⟩, rfl⟩

theorem getElem_cipher (c : Context) (X : Text P_MAX) (i : ℕ) (h h' h'') :
    (c.cipher X).val[i]'h = X.val[i]'h' ^^^ keystream c.key c.nonce ⟨64 + i, h''⟩ :=
  (Vector.getElem_ofFn h').trans (congrArg₂ (· ^^^ ·) (getElem_first _ _ _ i h') rfl)

theorem cipher_cipher (c : Context) (X : Text P_MAX) : c.cipher (c.cipher X) = X :=
  Subtype.ext (List.ext_getElem (by simp [Context.cipher]) fun i _ h => by
    have := X.2
    rw [getElem_cipher, getElem_cipher, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    all_goals simp [Context.cipher, P_MAX] at this ⊢; omega)

/-- 2.8: decryption is the inverse of encryption. -/
theorem unseal_iff (c : Context) (received : Bytes) (X : Text P_MAX) :
    c.unseal received = .ok X ↔ c.seal X = received := by
  constructor
  · intro e
    simp only [Context.unseal] at e
    repeat' split at e
    all_goals cases e
    rwa [Context.seal, cipher_cipher]
  · rintro rfl
    have := (c.cipher X).2
    have e (h) : (first ((c.seal X).length - 16) (c.seal X) h).toList = c.cipher X := by simp [Context.seal]
    rw [Context.unseal, dif_no (by simp [Context.seal]), dif_no (by simp [Context.seal]; omega)]
    simp only [e, Subtype.coe_eta, cipher_cipher]; exact if_yes (by rfl) ..

end Standards.Rfc8439Second.Mathematics
