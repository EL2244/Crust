import Standards.Fips197.Lemmas
import Spec.AES.Spec

/-! FIPS 197. The outside state is the array of the four columns, and a parameter set `p` gives `Nk` and `Nr`. -/
namespace Agree.Fips197
open Standards hiding Byte
open Standards.Fips197 Spec

/-- A loop over a range of Aeneas visits the numbers `g i` in the order of `l`. -/
private theorem loop {ι β : Type} {a b h} (l : List ι) (g : ι → Nat) (hg : ∀ i, a ≤ g i ∧ g i < b)
    (hl : List.range' a (b - a) = l.map g) (s : β) (f : (i : Nat) → i ∈ (⟨a, b, 1, h⟩ : Aeneas.SRRange) → β → β) :
    forIn' (m := Id) (⟨a, b, 1, h⟩ : Aeneas.SRRange) s (fun i h s => pure (.yield (f i h s))) =
      pure (l.foldl (fun s i => f (g i) ⟨(hg i).1, (hg i).2, Nat.mod_one _⟩ s) s) := by
  rw [Aeneas.SRRange.forIn'_eq_forIn'_range', List.forIn'_pure_yield_eq_foldl]
  have : (List.range' a (Aeneas.SRRange.size ⟨a, b, 1, h⟩)).attach =
      l.map fun i => ⟨g i, by have := hg i; simp; omega⟩ :=
    (List.map_inj_right fun _ _ => Subtype.ext).1 (by simpa [Function.comp_def] using hl)
  rw [this, List.foldl_map]

/-! ## Bytes -/

/-- Every byte. -/
theorem xTimes : ∀ b, AES.xTimes b = XTIMES b := forall_byte (by decide +kernel)

/-- Every pair of bytes. -/
theorem mulGF (a b : Byte) : AES.mulGF a b = a • b := by
  have loop (k i n : Nat) (r x : Byte) : ((List.range' i k).foldl (fun (s : Byte × Byte) j =>
      if n.testBit j then (s.1 ^^^ s.2, AES.xTimes s.2) else (s.1, AES.xTimes s.2)) (r, x)).1 =
      r ^^^ multiple 0x1b#8 x (n / 2 ^ i) k := by
    induction k generalizing i r x with
    | zero => simp [multiple]
    | succ k ih =>
      rw [List.range'_succ, List.foldl_cons, multiple, Nat.testBit_eq_decide_div_mod_eq, Nat.div_div_eq_div_mul,
        ← XTIMES_eq_double, ← xTimes]
      by_cases h : n / 2 ^ i % 2 = 1 <;> simp [h, ih, Nat.pow_succ, BitVec.xor_assoc]
  simp only [AES.mulGF, Aeneas.SRRange.forIn_eq_forIn_range', ite_pure_yield, List.forIn_pure_yield_eq_foldl,
    pure_bind, Id.run_pure, mul_eq_multiple]
  exact (loop 8 0 b.toNat 0 a).trans (by simp)

/-- Every byte and exponent. -/
theorem powGF (a : Byte) (n : Nat) : AES.powGF a n = pow a n := by
  fun_induction AES.powGF a n with
  | case1 => rfl
  | case2 a n half sq h ih => rw [show n.succ = (n + 1) / 2 + (n + 1) / 2 by omega, Fips197.pow_add, ← ih, ← mulGF]
  | case3 a n half sq h ih => rw [pow, show n = (n + 1) / 2 + (n + 1) / 2 by omega, Fips197.pow_add, ← ih, ← mulGF, ← mulGF]

/-- Every byte. The text gives `{00}` no inverse, and the outside value there is `{00}`. -/
theorem inv (b : Byte) : b⁻¹ = if h : b = 0x00 then 0x00 else inverse b := by
  show (if b = 0 then 0 else AES.powGF b 254) = _
  rw [powGF]; rfl

/-- Every byte. -/
theorem subByte (b : Byte) : AES.subByte b = SBOX b := by
  simp only [AES.subByte, inv, inverse, pow_254, SBOX_eq]; revert b; exact forall_byte (by decide +kernel)

/-- Every byte. -/
theorem invSubByte (b : Byte) : AES.invSubByte b = INVSBOX b := by
  simp only [AES.invSubByte, inv, inverse, pow_254, INVSBOX_eq]; revert b; exact forall_byte (by decide +kernel)

/-! ## The transformations, on every state -/

private theorem ext {v : AES.State} {s : State} (h : ∀ r c : Fin 4, v[c.val][r.val] = s[r.val][c.val]) : v = columns s := by
  ext c hc r hr : 2; simpa using h ⟨r, hr⟩ ⟨c, hc⟩

theorem blockToState (x : Block) : AES.blockToState x = columns (toState x) :=
  ext fun r c => by simp [AES.blockToState, toState, Nat.add_comm]

theorem stateToBlock (s : State) : AES.stateToBlock (columns s) = toBlock s := by
  ext i hi : 1
  simp only [AES.stateToBlock, toBlock, Vector.getElem_ofFn, Fin.getElem_fin]
  exact get_columns ..

theorem subBytes (s : State) : AES.subBytes (columns s) = columns (SUBBYTES s) :=
  ext fun r c => by simp [AES.subBytes, SUBBYTES, subByte]

theorem invSubBytes (s : State) : AES.invSubBytes (columns s) = columns (INVSUBBYTES s) :=
  ext fun r c => by simp [AES.invSubBytes, INVSUBBYTES, invSubByte]

theorem shiftRows (s : State) : AES.shiftRows (columns s) = columns (SHIFTROWS s) := ext fun r c => by
  have : ∀ r c : Fin 4, (c + r) mod 4 = c + r := by decide
  simp [AES.shiftRows, SHIFTROWS, this]

theorem invShiftRows (s : State) : AES.invShiftRows (columns s) = columns (INVSHIFTROWS s) := ext fun r c => by
  have : ∀ r c : Fin 4, (c - r) mod 4 = c - r := by decide
  simp [AES.invShiftRows, INVSHIFTROWS, this]

private theorem matMulGF (M : AES.State) (s : State) (r c : Fin 4) : (AES.matMulGF M (columns s))[c.val][r.val] =
    M[r][0] • s[0][c] ^^^ M[r][1] • s[1][c] ^^^ M[r][2] • s[2][c] ^^^ M[r][3] • s[3][c] := by
  simp [AES.matMulGF, mulGF, ← Vector.foldl_toList, Vector.toList_ofFn, List.ofFn_succ]

theorem mixColumns (s : State) : AES.mixColumns (columns s) = columns (MIXCOLUMNS s) := ext fun r c => by
  rw [AES.mixColumns, matMulGF]
  match r with
  | 0 | 1 | 2 | 3 => simp [AES.mcMatrix, MIXCOLUMNS, mulWord]

theorem invMixColumns (s : State) : AES.invMixColumns (columns s) = columns (INVMIXCOLUMNS s) := ext fun r c => by
  rw [AES.invMixColumns, matMulGF]
  match r with
  | 0 | 1 | 2 | 3 => simp [AES.imcMatrix, INVMIXCOLUMNS, mulWord]

variable {p : AES.Params}

private theorem xor (a b : Word) : @HXor.hXor _ _ _ AES.instHXorWord a b = @HXor.hXor _ _ _ instHXorOfXorOp a b := by
  ext i hi : 1; rw [get_xor]; exact Vector.getElem_ofFn _

attribute [-instance] AES.instHXorWord Spec.Notations.instHXor𝔹

/-- Every round key of every schedule. -/
theorem addRoundKey (s : State) (w : AES.KeySchedule p) (j : Nat) (h) :
    AES.addRoundKey w (columns s) j h = columns (ADDROUNDKEY s (four w (4 * j))) := by
  ext c hc : 1; simp [AES.addRoundKey, ADDROUNDKEY, xor]

/-! ## The key expansions -/

private theorem up {β : Type} {h} (s : β) (f : (i : Nat) → i ∈ (⟨1, p.Nr, 1, h⟩ : Aeneas.SRRange) → β → β) :
    forIn' (m := Id) (⟨1, p.Nr, 1, h⟩ : Aeneas.SRRange) s (fun i h s => pure (.yield (f i h s))) =
    pure ((between 1 (p.Nr - 1)).foldl (fun s i => f i.val ⟨i.2.1, by have := i.2; dsimp only; omega, Nat.mod_one _⟩ s) s) :=
  loop (a := 1) (b := p.Nr) (between 1 (p.Nr - 1)) (·.val) (by omega) (List.ext_getElem (by simp [between]) (by simp [between])) ..

private theorem down {β : Type} {h} (s : β) (f : (i : Nat) → i ∈ (⟨1, p.Nr, 1, h⟩ : Aeneas.SRRange) → β → β) :
    forIn' (m := Id) (⟨1, p.Nr, 1, h⟩ : Aeneas.SRRange) s (fun i h s => pure (.yield (f i h s))) =
    pure ((between 1 (p.Nr - 1)).reverse.foldl
      (fun s i => f (p.Nr - i.val) ⟨by have := i.2; dsimp only; omega, by have := i.2; dsimp only; omega, Nat.mod_one _⟩ s) s) :=
  loop (a := 1) (b := p.Nr) (between 1 (p.Nr - 1)).reverse (p.Nr - ·.val) (by omega) (List.ext_getElem (by simp [between]) (by simp [between]; omega)) ..

instance : Combination p.Nk p.Nr := ⟨by cases p <;> decide⟩

theorem subWord (a : Word) : AES.subWord a = SUBWORD a := by
  apply Word.ext <;> simp [AES.subWord, SUBWORD, subByte]

theorem rotWord (a : Word) : AES.rotWord a = ROTWORD a := rfl

/-- The ten constants of Table 5. -/
theorem Rcon (j h h') : AES.Rcon[j]'h' = Rcon j h := by
  simp [AES.Rcon, (Rcon_eq j h).1, powGF]

/-- Every key of 16, 24 or 32 bytes. -/
theorem keyExpansion (key : AES.Key p) : AES.keyExpansion key = KEYEXPANSION p.Nk key := by
  have := table3 p.Nk
  simp only [AES.keyExpansion, KEYEXPANSION_eq]
  rw [loop (List.finRange p.Nk) (·.val) (by omega) (List.ext_getElem (by simp) (by simp)), pure_bind,
    loop (between p.Nk (4 * p.Nr + 3)) (·.val) (by omega) (List.ext_getElem (by simp [between]; omega) (by simp [between]))]
  simp only [pure_bind, Id.run_pure]
  congr; funext w i
  simp only [xor, temp, subWord, rotWord, Rcon _ (Rcon_index i.2), Bool.and_eq_true, decide_eq_true_eq,
    show (i.val mod p.Nk).val = i % p.Nk by rw [val_mod]; norm_cast]

/-- Every key of 16, 24 or 32 bytes. The outside function takes the expanded key. -/
theorem keyExpansionEIC (key : AES.Key p) :
    AES.keyExpansionEIC (AES.keyExpansion key) = KEYEXPANSIONEIC p.Nk key := by
  have := table3 p.Nk
  have pair {ι : Type} (F : Schedule p.Nr × Schedule p.Nr → ι → Schedule p.Nr × Schedule p.Nr) (G : Schedule p.Nr → ι → _)
      (H : ∀ w i, F (w, w) i = (G w i, G w i)) (l : List ι) (w) : l.foldl F (w, w) = (l.foldl G w, l.foldl G w) :=
    List.foldl_hom (fun w => (w, w)) H
  have inner {h} := @loop _ (Schedule p.Nr) 0 4 h (List.finRange 4) (·.val) (by omega) rfl
  simp only [keyExpansion, AES.keyExpansionEIC, inner, up, KEYEXPANSIONEIC, KEYEXPANSION_eq, ite_pure_yield,
    List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, Vector.getElem_set_self, Fin.getElem_fin]
  rw [pair _ (fun w (i : Fin p.Nk) => w.set i (four key (4 * i))) fun _ _ => rfl,
    pair _ (fun w (i : {i // p.Nk ≤ i ∧ i ≤ 4 * p.Nr + 3}) => w.set i.val (w[i.val - p.Nk] ^^^ temp p.Nk i i.2 w[i.val - 1]))]
  · refine congrArg₂ (List.foldl · · _) (funext₂ fun dw r => ?_) rfl
    rw [← invMixColumns, columns_ofColumns, show four dw (4 * r.val) = .ofFn fun c => dw[4 * r.val + c.val] by ext c hc : 1; simp]
    generalize AES.invMixColumns _ = v
    rfl
  · intro w i; simp only [temp]; split
    · rfl
    · split <;> rfl

/-! ## The ciphers, on every block and schedule -/

theorem cipher (x : Block) (w : AES.KeySchedule p) : AES.cipher x w = CIPHER x p.Nr w := by
  simp only [AES.cipher, CIPHER, up, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, blockToState, addRoundKey]
  rw [List.foldl_hom columns, subBytes, shiftRows, addRoundKey, stateToBlock]
  intro s r; rw [subBytes, shiftRows, mixColumns, addRoundKey]

theorem invCipher (x : Block) (w : AES.KeySchedule p) : AES.invCipher x w = INVCIPHER x p.Nr w := by
  simp only [AES.invCipher, INVCIPHER, down, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, blockToState, addRoundKey]
  rw [List.foldl_hom columns, invShiftRows, invSubBytes, addRoundKey, stateToBlock]
  intro s r
  simp only [invShiftRows, invSubBytes, addRoundKey, invMixColumns, show p.Nr - (p.Nr - r.val) = r by omega]

theorem eqInvCipher (x : Block) (w : AES.KeySchedule p) : AES.eqInvCipher x w = EQINVCIPHER x p.Nr w := by
  simp only [AES.eqInvCipher, EQINVCIPHER, down, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, blockToState, addRoundKey]
  rw [List.foldl_hom columns, invSubBytes, invShiftRows, addRoundKey, stateToBlock]
  intro s r
  simp only [invShiftRows, invSubBytes, addRoundKey, invMixColumns, show p.Nr - (p.Nr - r.val) = r by omega]

/-- AES-128, AES-192 and AES-256, on every block and key. -/
theorem encrypt (key : AES.Key p) (x : Block) : AES.encrypt key x = CIPHER x p.Nr (KEYEXPANSION p.Nk key) := by
  rw [AES.encrypt, cipher, keyExpansion]

theorem decrypt (key : AES.Key p) (x : Block) : AES.decrypt key x = INVCIPHER x p.Nr (KEYEXPANSION p.Nk key) := by
  rw [AES.decrypt, invCipher, keyExpansion]

theorem eqDecrypt (key : AES.Key p) (x : Block) :
    AES.eqDecrypt key x = EQINVCIPHER x p.Nr (KEYEXPANSIONEIC p.Nk key) := by
  rw [AES.eqDecrypt, eqInvCipher, keyExpansionEIC]

theorem aes128 (key : Vector Byte 16) (x : Block) : AES.encrypt (p := .aes128) key x = AES_128 x key ∧
    AES.decrypt (p := .aes128) key x = INVAES_128 x key := ⟨encrypt (p := .aes128) .., decrypt (p := .aes128) ..⟩
theorem aes192 (key : Vector Byte 24) (x : Block) : AES.encrypt (p := .aes192) key x = AES_192 x key ∧
    AES.decrypt (p := .aes192) key x = INVAES_192 x key := ⟨encrypt (p := .aes192) .., decrypt (p := .aes192) ..⟩
theorem aes256 (key : Vector Byte 32) (x : Block) : AES.encrypt (p := .aes256) key x = AES_256 x key ∧
    AES.decrypt (p := .aes256) key x = INVAES_256 x key := ⟨encrypt (p := .aes256) .., decrypt (p := .aes256) ..⟩

end Agree.Fips197
