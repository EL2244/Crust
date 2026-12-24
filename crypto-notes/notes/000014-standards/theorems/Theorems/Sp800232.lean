import Mathlib.Algebra.Ring.Nat
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.PNat.Defs
import Standards.Basic.Lsb
import Standards.Sp800232.Lemmas
import Standards.Sp800232.Requirements

/-! What SP 800-232 asserts of the permutation, the modes and the forms of the state, and its examples. -/
namespace Standards.Sp800232
open Function Ascon_AEAD128

/-! ## The permutation -/

theorem const_lt (i : Fin 16) : const[i] < 2 ^ 8 := by revert i; decide

/-- The two digits of a constant add up to 15, and the last one counts up. -/
theorem const_digits (i : Fin 16) : const[i].toNat = 16 * ((19 - i) % 16) + (12 + i) % 16 := by revert i; decide

private theorem const_high : ∀ (k : Fin 16) (j : ℕ) (hj : j < 64), 8 ≤ j → const[k][j] = false := by decide

/-- The constants change only the eight least significant bits of `S₂`. -/
theorem getElem_p_C (k : Fin 16) (S : Words) (i j : ℕ) (hi : i < 5) (hj : j < 64) (h : i ≠ 2 ∨ 8 ≤ j) :
    (p_C const[k] S)[i][j] = S[i][j] := by
  rw [p_C, Vector.getElem_set]
  split
  · subst i; simpa using congrArg (S[2][j] ^^ ·) (const_high k j hj (by omega))
  · rfl

theorem p_C_involutive (c : BitVec 64) : Involutive (p_C c) := fun S => by
  simp [p_C, BitVec.xor_assoc]

private theorem bijective_of_injective {α : Type} {n : ℕ} [Finite α] {f : Vector α n → Vector α n} (h : Injective f) :
    Bijective f :=
  have : Finite (Vector α n) := .of_injective (fun (X : Vector α n) (i : Fin n) => X[i]) fun _ _ h =>
    Vector.ext fun i hi => congrFun h ⟨i, hi⟩
  Finite.injective_iff_bijective.1 h

private instance : Finite (BitVec 64) := .of_injective BitVec.toFin fun _ _ => BitVec.eq_of_toFin_eq

theorem SBOX_bijective : Bijective SBOX := by
  have : Injective fun x : Fin 5 → Bool => SBOX (.ofFn x) := by decide +kernel
  refine bijective_of_injective fun x y h => Vector.ext fun i hi => ?_
  exact congrFun (this (a₁ := (x[·])) (a₂ := (y[·])) (by simpa using h)) ⟨i, hi⟩

theorem p_S_bijective : Bijective p_S := by
  refine bijective_of_injective fun S S' h => ?_
  ext i hi j hj
  have : SBOX #v[S[0][j], S[1][j], S[2][j], S[3][j], S[4][j]] =
      SBOX #v[S'[0][j], S'[1][j], S'[2][j], S'[3][j], S'[4][j]] :=
    Vector.ext fun k hk => by simpa [p_S] using congrArg (·[k][j]) h
  have := congrArg (·[i]) (SBOX_bijective.1 this)
  clear h
  obtain rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  all_goals exact this

private def σ (a b : ℕ) (x : BitVec 64) : BitVec 64 := x ^^^ x.rotateRight a ^^^ x.rotateRight b

private theorem getElem_σ (a b x) (j : ℕ) (hj : j < 64) :
    (σ a b x)[j] = (x[j] ^^ x[(j + a) % 64] ^^ x[(j + b) % 64]) := by
  have (r : ℕ) : (x.rotateRight r)[j] = x[(j + r) % 64] := by
    rw [BitVec.getElem_rotateRight]; split <;> exact getElem_congr_idx (by omega)
  simp [σ, this]

/-- Modulo 2, squaring `1 + X^a + X^b` doubles the exponents. -/
private theorem σ_pow (k a b x) : (σ a b)^[2 ^ k] x = σ (2 ^ k * a) (2 ^ k * b) x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_two, iterate_add_apply, ih, ih, add_mul, add_mul]
    generalize 2 ^ k * a = a, 2 ^ k * b = b
    ext j hj
    simp only [getElem_σ, Nat.mod_add_mod, add_assoc, add_comm b a]
    apply (by decide : ∀ x p q u r v : Bool, ((x ^^ p ^^ q) ^^ (p ^^ u ^^ r) ^^ (q ^^ r ^^ v)) = (x ^^ u ^^ v))

/-- Each `Σᵢ`, applied 64 times, gives the identity. -/
theorem Sigma_iterate : ∀ f ∈ [Sigma0, Sigma1, Sigma2, Sigma3, Sigma4], f^[64] = id := by
  have (a b : ℕ) : (σ a b)^[64] = id := funext fun x => (σ_pow 6 a b x).trans <| by
    ext j hj; simp [getElem_σ, Nat.mod_eq_of_lt hj]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨this .., this .., this .., this .., this ..⟩

theorem p_L_bijective : Bijective p_L := by
  have (f) (hf : f ∈ [Sigma0, Sigma1, Sigma2, Sigma3, Sigma4]) : Injective f := Injective.of_comp (f := f^[63]) (by
    rw [← iterate_succ, Sigma_iterate f hf]; exact injective_id)
  simp only [List.forall_mem_cons] at this
  refine bijective_of_injective fun S S' h => Vector.ext fun i hi => ?_
  have h := congrArg (·[i]) h
  obtain rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  exacts [this.1 h, this.2.1 h, this.2.2.1 h, this.2.2.2.1 h, this.2.2.2.2.1 h]

theorem Ascon_p_bijective (rnd h) : Bijective (Ascon_p rnd · h) := by
  refine bijective_of_injective fun S S' e => ?_
  have (l : List (Fin rnd)) : Injective (l.foldl fun S i => p (c rnd i) S) := by
    induction l with
    | nil => exact injective_id
    | cons i l ih => exact ih.comp (p_L_bijective.1.comp (p_S_bijective.1.comp (p_C_involutive _).injective))
  have e := congrArg words e
  simp only [Ascon_p_eq, words_state] at e
  rw [← state_words S, this _ e, state_words]

/-- `Ascon-p[rnd]` consists of the last `rnd` of the 16 rounds. -/
theorem Ascon_p_last (rnd S h) :
    Ascon_p rnd S h = state ((const.toList.drop (16 - rnd)).foldl (fun S c => p c S) (words S)) := by
  rw [Ascon_p_eq, show const.toList.drop (16 - rnd) = (List.finRange rnd).map (c rnd ·) from
    List.ext_getElem (by simp; omega) (by simp [c]), List.foldl_map]

/-! ## Authenticated encryption -/

theorem capacity_rate (f : Algorithm) :
    capacity (rate f) (by cases f <;> decide) = if f = .AEAD128 then 192 else 256 := by
  cases f <;> rfl

/-- The second form in (19) and (37). -/
theorem pad_128 (X : Bits) (h : X.length < 128) :
    (pad X 128 (n := 128)).toList = X ++ [1] ++ (zeros (127 - X.length)).toList := by
  rw [toList_pad, show ((-X.length - 1) mod 128).val = 127 - X.length by simp only [Standards.mod]; omega]

/-- The first bits of the ciphertext depend only on as many bits of the plaintext. -/
theorem enc_prefix (K N A P Q) : (enc K N A (P ++ Q)).1.toList.take P.length = (enc K N A P).1.toList := by
  have (S) (i : ℕ) (hi : i ≤ P.length / 128) : before S (P ++ Q) i = before S P i := by
    induction i with
    | zero => simp [before]
    | succ i ih =>
      rw [before_succ, before_succ, ih (by omega), show paddedBlock 128 (P ++ Q) i = paddedBlock 128 P i by
        ext k hk; simp [paddedBlock, padded, show 128 * i + k < P.length by omega, Nat.lt_add_right]]
  refine List.ext_getElem (by simp) fun k _ hk => ?_
  simp at hk
  simp [enc_eq, this _ _ (Nat.div_le_div_right hk.le), hk]

theorem dec_enc (lam) [TagLength lam] (K N A P) :
    (dec K N A (enc K N A P).1 (truncate lam (enc K N A P).2)).map (·.toList) = some P :=
  (dec_eq_some ..).2 ⟨rfl, rfl⟩

theorem masking_collision (K K' K'' N N' : Vector Bool 128) (A P) (h : N ^^^ K' = N' ^^^ K'') :
    E (K ++ K') N A P = E (K ++ K'') N' A P := by
  have (X Y : Vector Bool 128) : (X.toList ++ Y)[0 : 127] = X ∧ (X.toList ++ Y)[128 : 255] = Y := by
    constructor <;> ext k hk <;> simp [hk]
  simp only [E, Vector.toList_append, this, h]

theorem D_E (lam) [TagLength lam] (K N A P) :
    (D K N A (E K N A P).1 (truncate lam (E K N A P).2)).map (·.toList) = some P :=
  dec_enc ..

/-! ## Hash and extendable-output functions -/

theorem IV_distinct : [IV, Ascon_Hash256.IV, Ascon_XOF128.IV, Ascon_CXOF128.IV].Nodup := by decide +kernel

private theorem sponge_prefix (IV M) {L L' : ℕ} (h : L ≤ L') :
    (sponge IV M L').toList.take L = (sponge IV M L).toList :=
  List.ext_getElem (by simpa) (by simp [sponge])

theorem Ascon_XOF128_prefix (M) {L L' : ℕ} (h h') (le : L ≤ L') :
    (Ascon_XOF128 M L' h').toList.take L = (Ascon_XOF128 M L h).toList := by
  simp only [Ascon_XOF128_eq, sponge_prefix _ _ le]

theorem Ascon_CXOF128_prefix (M Z) {L L' : ℕ} (h h') (le : L ≤ L') :
    (Ascon_CXOF128 M L' Z h').toList.take L = (Ascon_CXOF128 M L Z h).toList := by
  simp only [Ascon_CXOF128_eq, sponge_prefix _ _ le]

private theorem blocks_injective {X Y : Bits} (h : blocks 64 X = blocks 64 Y) : X = Y := by
  have len : X.length / 64 = Y.length / 64 := by simpa [blocks] using congrArg List.length h
  refine padded_injective fun k => ?_
  by_cases hk : k / 64 < X.length / 64 + 1
  · have := congrArg (fun X : Vector Bool 64 => X[k % 64])
      (List.map_inj_left.1 (by simpa only [blocks, len] using h) (k / 64) (List.mem_range.2 (len ▸ hk)))
    simpa [paddedBlock, Nat.div_add_mod] using this
  · simp [padded, show ¬k < X.length by omega, show ¬k < Y.length by omega]; omega

/-- The blocks of Equation 78 determine the customization string and the message. -/
theorem customized_injective {Z Z' M M' : Bits} (h h')
    (e : int64 Z.length h :: blocks 64 Z ++ blocks 64 M = int64 Z'.length h' :: blocks 64 Z' ++ blocks 64 M') :
    Z = Z' ∧ M = M' := by
  obtain ⟨len, e⟩ := List.cons.inj e
  have len : Z.length = Z'.length := by rw [← word_int64 _ h, len, word_int64]
  obtain ⟨hZ, hM⟩ := List.append_inj e (by simp [blocks, len])
  exact ⟨blocks_injective hZ, blocks_injective hM⟩

/-- Strings absorbed and squeezed in pieces are those of a single call. -/
theorem streaming (strs : List Bits) (Ls : List ℕ+) (h : (Ls.map (·.val)).sum > 0) :
    let ctx := strs.foldl Ascon_XOF128.Absorb Ascon_XOF128.Init
    let squeeze (s : Squeezing × Bits) (L : ℕ+) : Squeezing × Bits :=
      let (ctx, out) := Ascon_XOF128.Squeeze s.1 L L.pos
      (ctx, s.2 ++ out)
    (Ls.foldl squeeze (ctx, [])).2 = Ascon_XOF128 strs.flatten (Ls.map (·.val)).sum h := by
  intro ctx squeeze
  have absorbed (strs : List Bits) (c : Absorbing) : (strs.foldl Ascon_XOF128.Absorb c).str = c.str ++ strs.flatten := by
    induction strs generalizing c <;> simp [Ascon_XOF128.Absorb, *]
  have squeezed (M) (Ls : List ℕ+) (e : ℕ) :
      (Ls.foldl squeeze (⟨⟨M⟩, e⟩, sponge Ascon_XOF128.IV (blocks 64 M) e)).2 =
        sponge Ascon_XOF128.IV (blocks 64 M) (e + (Ls.map (·.val)).sum) := by
    induction Ls generalizing e with
    | nil => rfl
    | cons L Ls ih =>
      rw [List.map_cons, List.sum_cons, ← add_assoc, ← ih, List.foldl_cons]
      congr 3
      refine Prod.ext rfl (List.ext_getElem (by simp [squeeze]) fun k _ _ => ?_)
      simp only [squeeze, Ascon_XOF128.Squeeze, Ascon_XOF128_eq, List.getElem_append, Vector.getElem_toList, Vector.length_toList]
      split
      · simp [sponge]
      · simp [sponge, show e + (k - e) = k by omega]
  have := squeezed ctx.str Ls 0
  rw [zero_add, show ctx.str = strs.flatten from absorbed strs _] at this
  rw [Ascon_XOF128_eq, ← this, ← show ctx.str = strs.flatten from absorbed strs _]
  rfl

/-- The whole blocks of what has been received can be absorbed at once, and only the partial block has to be kept. -/
theorem blocks_append (X Y : Bits) : blocks 64 (X ++ Y) = (parse X 64).1.toList ++ blocks 64 ((parse X 64).2 ++ Y) := by
  refine List.ext_getElem (by simp [blocks]; omega) fun i hi _ => Vector.ext fun k hk => ?_
  simp only [List.getElem_append, Vector.length_toList, Vector.getElem_toList]
  split
  · simp [blocks, paddedBlock, padded, getElem_parse, show 64 * i + k < X.length by omega, Nat.lt_add_right]
  · simp only [blocks, List.getElem_map, List.getElem_range, paddedBlock, padded, Vector.getElem_ofFn,
      List.length_append, Vector.length_toList, List.getElem_append, Vector.getElem_toList, getElem_parse_last]
    split_ifs <;> first | omega | exact getElem_congr_idx (by omega) | (simp; omega)

/-! ## Appendices -/

/-- Byte `8i + j` of the state is byte `j` of `Sᵢ`. -/
theorem bytes_state (S : Words) (i : Fin 5) (j : Fin 8) :
    (bytesOfBitsLsb (n := 40) (state S))[8 * i.val + j] = (bytesLE (n := 8) S[i])[j] := by
  ext k hk
  simp [bytesOfBitsLsb, bytesLE, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat, testBit_natOfBitsLsb, hk,
    getElem_state, show (8 * (8 * i.val + j) + k) / 64 = i by omega,
    show (8 * (8 * i.val + j) + k) % 64 = 8 * j + k by omega]

/-- Loading: byte `j` of `Sᵢ` is byte `8i + j` of the sequence. -/
theorem words_bytes (X : Vector Byte 40) (i : Fin 5) (j : Fin 8) :
    (bytesLE (n := 8) (words (first 320 (bitsOfBytesLsb X)))[i])[j] = X[8 * i.val + j] := by
  ext k hk
  simp only [bytesLE, Fin.getElem_fin, Vector.getElem_ofFn, BitVec.getElem_extractLsb']
  rw [BitVec.getLsbD_eq_getElem (by omega), getElem_words, getElem_first, getElem_bitsOfBytesLsb]
  simp [show (64 * i.val + (8 * j.val + k)) / 8 = 8 * i + j by omega,
    show (64 * i.val + (8 * j.val + k)) % 8 = k by omega]

theorem figure10 : words (first 320 (bitsOfBytesLsb ((List.range 40).map (BitVec.ofNat 8)))) =
    #v[0x0706050403020100, 0x0F0E0D0C0B0A0908, 0x1716151413121110, 0x1F1E1D1C1B1A1918, 0x2726252423222120] := by
  decide +kernel

/-- The text has this for strings of whole bytes. -/
theorem pad_integer (X : Bits) (h : X.length < 64) :
    word (pad X 64) = .ofNat 64 (natOfBitsLsb X) ^^^ (1#64 <<< X.length) := by
  ext k hk
  rw [getElem_word, getElem_pad, BitVec.getElem_xor, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat,
    testBit_natOfBitsLsb, ← BitVec.twoPow_eq, BitVec.getElem_twoPow]
  grind [padded]

theorem table11 : (List.finRange 8).map (fun n : Fin 8 => word (pad (bitsOfBytesLsb (.replicate n 0xFF)) 64)) =
    [0x01, 0x01FF, 0x01FFFF, 0x01FFFFFF, 0x01FFFFFFFF, 0x01FFFFFFFFFF, 0x01FFFFFFFFFFFF, 0x01FFFFFFFFFFFFFF] := by
  decide +kernel

theorem words_xor (S X : State) : words (S ^^^ X) = (words S).zipWith (· ^^^ ·) (words X) := by
  ext i hi j hj; simp [getElem_words]

theorem domain_separation : words (zeros 319 ++ #v[(1 : Bool)]) = #v[0, 0, 0, 0, 0x8000000000000000] := by
  decide +kernel

theorem absorb64 (S : State) (X : Vector Bool 64) :
    words (assign S 0 63 (S[0 : 63] ^^^ X)) = (words S).set 0 ((words S)[0] ^^^ word X) := by
  ext i hi j hj
  simp only [getElem_words, assign_xor, add, Vector.getElem_ofFn, Vector.getElem_set]
  split_ifs <;> first | omega | (subst i; simp [getElem_words]) | simp [getElem_words]

theorem absorb128 (S : State) (X : Vector Bool 128) : words (assign S 0 127 (S[0 : 127] ^^^ X)) =
    ((words S).set 0 ((words S)[0] ^^^ word X[0 : 63])).set 1 ((words S)[1] ^^^ word X[64 : 127]) := by
  ext i hi j hj
  simp only [getElem_words, assign_xor, add, Vector.getElem_ofFn, Vector.getElem_set]
  split_ifs <;> first | omega | (subst i; simp [getElem_words]) | simp [getElem_words]

theorem key_addition (K N : Vector Bool 128) :
    let (K₀, K₁) := (word K[0 : 63], word K[64 : 127])
    words (IV ++ K ++ N) = #v[word IV, K₀, K₁, word N[0 : 63], word N[64 : 127]] ∧
      words (zeros 192 ++ K) = #v[0, 0, 0, K₀, K₁] ∧ words (zeros 128 ++ K ++ zeros 64) = #v[0, 0, K₀, K₁, 0] := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    ext i hi j hj
    rw [getElem_words, getElem_eq]
    simp only [Vector.toList_append, List.getElem_append, List.length_append, Vector.length_toList,
      Vector.getElem_toList, Vector.getElem_replicate]
    match i with
    | 0 | 1 | 2 | 3 | 4 => split_ifs <;> first | omega | (simp <;> exact getElem_congr_idx (by omega))
    | _ + 5 => omega

/-- The key addition at the end of finalization, on the state. -/
theorem tag_addition (S : State) (K : Vector Bool 128) :
    (S[192 : 319] : Vector Bool 128) ^^^ K = (S ^^^ (zeros 192 ++ K) : State)[192 : 319] := by
  ext k hk
  simp only [getElem_xor, getElem_slice, Vector.getElem_toList]
  rw [Vector.getElem_append_right (by omega) (by omega)]; simp

/-- The state after the customization string does not depend on the message. -/
theorem customization_state (Z : Bits) (h : Z.length ≤ 2048) : ∃ S : State, ∀ M L hL,
    Ascon_CXOF128 M L Z ⟨hL, h⟩ = .ofFn fun k => (permuted (k / 64) (absorb 12 S (blocks 64 M)))[k.val % 64] :=
  ⟨absorb 12 (Ascon_p 12 (Ascon_CXOF128.IV ++ zeros 256)) (int64 Z.length :: blocks 64 Z), fun M L hL => by
    simp only [Ascon_CXOF128_eq, sponge, absorb, List.foldl_append]⟩

theorem table14 :
    IV = initialValue 1 12 8 128 16 ∧ Ascon_Hash256.IV = initialValue 2 12 12 256 8 ∧
      Ascon_XOF128.IV = initialValue 3 12 12 0 8 ∧ Ascon_CXOF128.IV = initialValue 4 12 12 0 8 := by
  decide +kernel

/-- The parameters give the initial values, `v` identifies the algorithm, and the last field is the rate in bytes. -/
theorem table13 :
    ([.AEAD128, .Hash256, .XOF128, .CXOF128].map fun f =>
      let (v, a, b, t, r8) := Table13 f
      initialValue v a b t r8) = [IV, Ascon_Hash256.IV, Ascon_XOF128.IV, Ascon_CXOF128.IV] ∧
      (Injective fun f => (Table13 f).1) ∧ ∀ f, 8 * (Table13 f).2.2.2.2.toNat = rate f := by
  refine ⟨by decide +kernel, fun f g => ?_, fun f => ?_⟩
  · cases f <;> cases g <;> decide
  · cases f <;> rfl

end Standards.Sp800232
