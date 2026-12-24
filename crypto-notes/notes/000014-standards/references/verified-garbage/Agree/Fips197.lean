import Standards.Fips197.Lemmas
import VerifiedGarbage.Spec.Aes

/-! FIPS 197. The outside state is the block of 16 bytes, and its key schedule is a string of bytes. -/
namespace Agree.Fips197
open Standards Standards.Fips197
open VG.Spec

/-! ## Bytes -/

/-- Every byte. -/
theorem xtimes : ∀ b, Aes.xtimes b = XTIMES b := forall_byte (by decide +kernel)

/-- Every pair of bytes. -/
theorem mul (b c : Byte) : Aes.mul b c = b • c := by
  have shift (i : Nat) (c) : Nat.repeat Aes.xtimes (i + 1) c = Nat.repeat Aes.xtimes i (Aes.xtimes c) := by
    induction i <;> simp_all [Nat.repeat]
  have loop (k n : Nat) (a c : Byte) : (List.range k).foldl
      (fun a i => if n.testBit i then a ^^^ Nat.repeat Aes.xtimes i c else a) a = a ^^^ multiple 0x1b#8 c n k := by
    induction k generalizing n a c with
    | zero => simp [multiple]
    | succ k ih =>
      simp only [List.range_succ_eq_map, List.foldl_cons, List.foldl_map, Nat.testBit_succ, shift, ih, multiple,
        xtimes, XTIMES_eq_double, Nat.testBit_zero, decide_eq_true_eq]
      split <;> simp [Nat.repeat, BitVec.xor_assoc]
  rw [Fips197.mul_comm, mul_eq_multiple]
  exact (loop 8 b.toNat 0 c).trans BitVec.zero_xor

private theorem mul' : Aes.mul = fun b c => multiple 0x1b#8 b c.toNat 8 := by
  funext b c; rw [mul, mul_eq_multiple]

/-- Every byte. The text gives `{00}` no inverse, and the outside value there is `{00}`. -/
theorem inv (b : Byte) : Aes.inv b = if h : b = 0x00 then 0x00 else inverse b := by
  simp only [Aes.inv_eq_pow, Aes.pow, mul', inverse, pow_254]; revert b; exact forall_byte (by decide +kernel)

/-- Every byte. -/
theorem sbox (b : Byte) : Aes.sbox b = SBOX b := by
  simp only [Aes.sbox, inv, inverse, pow_254, SBOX_eq]; revert b; exact forall_byte (by decide +kernel)

/-- Every byte. -/
theorem invSbox (b : Byte) : Aes.invSbox b = INVSBOX b := by
  simp only [Aes.invSbox, inv, inverse, pow_254, INVSBOX_eq]; revert b; exact forall_byte (by decide +kernel)

/-! ## The transformations, on every state -/

private theorem ext {x : Block} {s : State} (h : ∀ r c : Fin 4, x[r.val + 4 * c.val] = s[r][c]) : x = toBlock s := by
  rw [← toBlock_toState x]; exact congrArg _ (State.ext fun r c => by simpa [toState] using h r c)

private theorem getD (s : State) (r c : Nat) (hr : r < 4) (hc : c < 4) : (toBlock s).getD (r + 4 * c) 0 = s[r][c] := by
  simp [Vector.getD, toBlock, show r + 4 * c < 16 by omega, show (r + 4 * c) % 4 = r by omega,
    show (r + 4 * c) / 4 = c by omega]

private theorem index (r c : Fin 4) : (r.val + 4 * c.val) % 4 = r ∧ (r.val + 4 * c.val) / 4 = c := by omega

theorem subBytes (s : State) : Aes.subBytes (toBlock s) = toBlock (SUBBYTES s) := by
  ext i hi : 1; simp [Aes.subBytes, SUBBYTES, toBlock, sbox]

theorem invSubBytes (s : State) : Aes.invSubBytes (toBlock s) = toBlock (INVSUBBYTES s) := by
  ext i hi : 1; simp [Aes.invSubBytes, INVSUBBYTES, toBlock, invSbox]

theorem shiftRows (s : State) : Aes.shiftRows (toBlock s) = toBlock (SHIFTROWS s) := ext fun r c => by
  simp only [Aes.shiftRows, SHIFTROWS, Vector.getElem_ofFn, index, Fin.getElem_fin, get_array, val_mod]
  rw [getD _ _ _ r.2 (by omega)]; congr 1

theorem invShiftRows (s : State) : Aes.invShiftRows (toBlock s) = toBlock (INVSHIFTROWS s) := ext fun r c => by
  simp only [Aes.invShiftRows, INVSHIFTROWS, Vector.getElem_ofFn, index, Fin.getElem_fin, get_array, val_mod]
  rw [getD _ _ _ r.2 (by omega)]; congr 1; omega

private theorem rotate (a b c d : Byte) : a ^^^ b ^^^ c ^^^ d = b ^^^ c ^^^ d ^^^ a := by ac_rfl

theorem mixColumns (s : State) : Aes.mixColumns (toBlock s) = toBlock (MIXCOLUMNS s) := ext fun r c => by
  simp only [Aes.mixColumns, Vector.getElem_ofFn, index, mul, getD _ _ _ (Nat.mod_lt _ (by decide)) c.2]
  obtain ⟨h0, h1, h2, h3⟩ := get_MIXCOLUMNS s c
  match r with
  | 0 => exact h0.symm
  | 1 => exact (h1.trans (rotate ..)).symm
  | 2 => exact (h2.trans ((rotate ..).trans (rotate ..))).symm
  | 3 => exact (rotate ..).trans h3.symm

theorem invMixColumns (s : State) : Aes.invMixColumns (toBlock s) = toBlock (INVMIXCOLUMNS s) := ext fun r c => by
  simp only [Aes.invMixColumns, Vector.getElem_ofFn, index, mul, getD _ _ _ (Nat.mod_lt _ (by decide)) c.2]
  obtain ⟨h0, h1, h2, h3⟩ := get_INVMIXCOLUMNS s c
  match r with
  | 0 => exact h0.symm
  | 1 => exact (h1.trans (rotate ..)).symm
  | 2 => exact (h2.trans ((rotate ..).trans (rotate ..))).symm
  | 3 => exact (rotate ..).trans h3.symm

variable {Nk Nr : Nat}

/-- Every round key of every schedule. -/
theorem addRoundKey (s : State) (w : Schedule Nr) (j : Nat) (h : j ≤ Nr) :
    Aes.addRoundKey (toBlock s) (Aes.roundKey w.flatten.toList j) = toBlock (ADDROUNDKEY s (four w (4 * j))) :=
  ext fun r c => by
    simp only [Aes.addRoundKey, Vector.getElem_ofFn, getD _ _ _ r.2 c.2]
    simp [Aes.roundKey, ADDROUNDKEY, show r.val + 4 * c.val < 16 by omega,
      show 16 * j + (r.val + 4 * c.val) < 4 * (Nr + 1) * 4 by omega,
      show (16 * j + (r.val + 4 * c.val)) / 4 = 4 * j + c by omega, show (16 * j + (r.val + 4 * c.val)) % 4 = r by omega]

/-! ## The key expansion -/

theorem subWord (a : Word) : Aes.subWord a.toList = (SUBWORD a).toList := by
  rw [Word.ext (a := a) (b := #v[a[0], a[1], a[2], a[3]]) rfl rfl rfl rfl]; simp [Aes.subWord, SUBWORD, sbox]

theorem rotWord (a : Word) : Aes.rotWord a.toList = (ROTWORD a).toList := by
  rw [Word.ext (a := a) (b := #v[a[0], a[1], a[2], a[3]]) rfl rfl rfl rfl]; rfl

/-- The ten constants of Table 5. -/
theorem rcon (j h) : Aes.rcon j = (Rcon j h).toList := by
  rw [(Rcon_eq j h).1, (Rcon_eq j h).2, Aes.rcon, funext xtimes]; rfl

private theorem xorWord (a b : Word) : Aes.xorWord a.toList b.toList = (a ^^^ b).toList :=
  Vector.toList_zipWith.symm

/-- Every key of 16, 24 or 32 bytes. -/
theorem expandKey [Combination Nk Nr] (key : Vector Byte (4 * Nk)) :
    Aes.expandKey key.toList = (KEYEXPANSION Nk key).flatten.toList := by
  have := table3 Nk
  have words (i : Nat) (hi : i ≤ 4 * (Nr + 1)) :
      Aes.expandWords key.toList Nk i = ((KEYEXPANSION Nk key).toList.map Vector.toList).take i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have get (j : Nat) (hj : j < i) : (((KEYEXPANSION Nk key).toList.map Vector.toList).take i).getD j [] =
          ((KEYEXPANSION Nk key)[j]).toList := by simp [hj, show j < 4 * (Nr + 1) by omega]
      rw [List.take_succ_eq_append_getElem (by simp; omega), Aes.expandWords, ih (by omega), List.getElem_map,
        Vector.getElem_toList, get_KEYEXPANSION]
      split
      · exact congrArg (_ ++ [·]) (List.ext_getElem (by simp; omega) (by simp))
      · rw [get _ (by omega), get _ (by omega), ← xorWord, temp, show (i mod Nk).val = i % Nk by rw [val_mod]; norm_cast]
        dsimp only; split
        · rw [rotWord, subWord, rcon, xorWord]
        · split
          · rw [subWord]
          · rfl
  rw [Aes.expandKey, Vector.length_toList, show 4 * Nk / 4 = Nk by omega, show Aes.rounds Nk = Nr by unfold Aes.rounds; omega,
    words _ (Nat.le_refl _), List.take_of_length_le (by simp)]
  simp [Vector.flatten, Vector.toList, Array.toList_flatten, Function.comp_def]; rfl

/-! ## The cipher and its inverse -/

private theorem range (n : Nat) : List.range n = (between 1 n).map (·.val - 1) :=
  List.ext_getElem (by simp [between]) (by simp [between])

/-- Every block, number of rounds and schedule. -/
theorem cipher (x : Block) (w : Schedule Nr) : Aes.cipher Nr w.flatten.toList x = CIPHER x Nr w := by
  simp only [CIPHER, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, Aes.cipher, range, List.foldl_map]
  rw [← toBlock_toState x, addRoundKey _ _ _ (Nat.zero_le _), toBlock_toState, List.foldl_hom toBlock, subBytes, shiftRows, addRoundKey _ _ _ (Nat.le_refl _)]
  intro s r
  rw [subBytes, shiftRows, mixColumns, Nat.sub_add_cancel r.2.1, addRoundKey _ _ _ (by omega)]

/-- Every block, number of rounds and schedule. -/
theorem invCipher (x : Block) (w : Schedule Nr) : Aes.invCipher Nr w.flatten.toList x = INVCIPHER x Nr w := by
  have range : List.range (Nr - 1) = (between 1 (Nr - 1)).reverse.map (Nr - 1 - ·.val) :=
    List.ext_getElem (by simp [between]) (by simp [between]; omega)
  simp only [INVCIPHER, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, Aes.invCipher, range, List.foldl_map]
  rw [← toBlock_toState x, addRoundKey _ _ _ (Nat.le_refl _), toBlock_toState, List.foldl_hom toBlock, invShiftRows, invSubBytes, addRoundKey _ _ _ (Nat.zero_le _)]
  intro s r
  rw [invShiftRows, invSubBytes, Nat.sub_sub_self r.2.2, addRoundKey _ _ _ (by omega), invMixColumns]

/-- AES-128, AES-192 and AES-256 and their inverses, on every block and key. -/
theorem aes [Combination Nk Nr] (x : Block) (key : Vector Byte (4 * Nk)) :
    Aes.cipher (Aes.rounds Nk) (Aes.expandKey key.toList) x = CIPHER x Nr (KEYEXPANSION Nk key) ∧
    Aes.invCipher (Aes.rounds Nk) (Aes.expandKey key.toList) x = INVCIPHER x Nr (KEYEXPANSION Nk key) := by
  rw [show Aes.rounds Nk = Nr by have := table3 Nk; unfold Aes.rounds; omega, expandKey, cipher, invCipher]
  exact ⟨rfl, rfl⟩

theorem aes128 (x : Block) (key : Vector Byte 16) : Aes.cipher 10 (Aes.expandKey key.toList) x = AES_128 x key ∧
    Aes.invCipher 10 (Aes.expandKey key.toList) x = INVAES_128 x key := aes (Nk := 4) x key
theorem aes192 (x : Block) (key : Vector Byte 24) : Aes.cipher 12 (Aes.expandKey key.toList) x = AES_192 x key ∧
    Aes.invCipher 12 (Aes.expandKey key.toList) x = INVAES_192 x key := aes (Nk := 6) x key
theorem aes256 (x : Block) (key : Vector Byte 32) : Aes.cipher 14 (Aes.expandKey key.toList) x = AES_256 x key ∧
    Aes.invCipher 14 (Aes.expandKey key.toList) x = INVAES_256 x key := aes (Nk := 8) x key

end Agree.Fips197
