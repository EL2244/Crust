import Standards.Basic.Lemmas
import Standards.Sp80090a
import Standards.Sp80090aSecond

/-! The two texts of SP 800-90A define the same functions. Each theorem has the name of the definition of the second
text, and the first text stands on the left. Where the types differ, a definition here carries values across. -/
namespace Standards.Sp80090aSecond.Agree
open Sp80090a (ApprovedHash CounterLength Flag)

/-! ## 5, 8 and A.1 to A.4 -/

theorem leftmost : @Sp80090a.leftmost = @Sp80090aSecond.leftmost := rfl
theorem rightmost : @Sp80090a.rightmost = @Sp80090aSecond.rightmost := rfl
theorem select : @Sp80090a.select = @Sp80090aSecond.select := rfl
theorem byte (b) : (Sp80090a.byte b).toList = Sp80090aSecond.byte b := rfl
theorem binaryLength : Sp80090a.binary_length = Sp80090aSecond.binaryLength := rfl
theorem Integer_to_bitstring (x n h) :
    Sp80090a.Integer_to_bitstring n x h = Sp80090aSecond.Integer_to_bitstring x n h := rfl
theorem Integer_to_byte_string (x n h) :
    Sp80090a.Integer_to_byte_string n x h = Sp80090aSecond.Integer_to_byte_string x n h := rfl
theorem strengths : Sp80090a.strengths = Sp80090aSecond.strengths := rfl
theorem Security_strength_of_output :
    Sp80090a.Security_strength_of_output = Sp80090aSecond.Security_strength_of_output := rfl

theorem Bitstring_to_integer : Sp80090a.Bitstring_to_integer = Sp80090aSecond.Bitstring_to_integer := by
  have (b : Bits) (k n) (h : n + 1 = k + b.length) :
      natOfBitsMsb b = ((b.zipIdx k).map fun (bᵢ, i) => 2 ^ (n - i) * bᵢ.toNat).sum := by
    induction b generalizing k with
    | nil => rfl
    | cons x b ih =>
      simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, ← ih (k + 1) (by simp at h; omega)]
      rw [natOfBitsMsb, List.reverse_cons, natOfBitsLsb_append, show n - k = b.length by simp at h; omega, Nat.add_comm]
      simp [natOfBitsLsb, natOfBitsMsb]
  funext b; exact this b 1 _ (by omega)

theorem Byte_string_to_integer : Sp80090a.Byte_string_to_integer = Sp80090aSecond.Byte_string_to_integer := by
  have append (X : Bytes) (y : Byte) : natOfBytesLE (X ++ [y]) = natOfBytesLE X + 2 ^ (8 * X.length) * y.toNat := by
    induction X with
    | nil => simp [natOfBytesLE]
    | cons x X ih =>
      simp only [natOfBytesLE, List.cons_append, List.foldr_cons, List.length_cons] at *
      rw [ih, Nat.mul_succ, Nat.pow_add]; grind
  have (b : Bytes) (k n) (h : n + 1 = k + b.length) :
      natOfBytesBE b = ((b.zipIdx k).map fun (bᵢ, i) => 2 ^ (8 * (n - i)) * bᵢ.toNat).sum := by
    induction b generalizing k with
    | nil => rfl
    | cons x b ih =>
      simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, ← ih (k + 1) (by simp at h; omega)]
      simp [natOfBytesBE, append, show n - k = b.length by simp at h; omega, Nat.add_comm]
  funext b; exact this b 1 _ (by omega)

theorem sumMod (X k n) :
    Sp80090a.bitsMod ((X.map int).sum + k) n = Sp80090aSecond.sumMod X k n := by
  rw [show int = _ from Bitstring_to_integer]; rfl

/-- Loops whose bodies agree along `f` agree along `f`. -/
theorem whileShort {σ τ k} [NeZero k] (f : σ → τ) (n x temp) (body : σ → σ × Vector Bool k) (body')
    (h : ∀ x, (body x).map f id = body' (f x)) :
    (Sp80090a.whileShorter n x temp body).map f id = Sp80090aSecond.whileShort n (f x) temp body' := by
  fun_induction Sp80090a.whileShorter n x temp body with
  | case1 x temp lt y w e ih => rw [Sp80090aSecond.whileShort, dif_yes lt, ← h, e, ih]; rfl
  | case2 x temp ge => rw [Sp80090aSecond.whileShort, dif_no ge]; rfl

theorem whileShort_eq : @Sp80090a.whileShorter = @Sp80090aSecond.whileShort := by
  funext σ k _ n x temp body
  simpa using whileShort id n x temp body body (by simp)

/-! ## 10.1 -/

abbrev hash (H : ApprovedHash) : HashFunction :=
  ⟨H.B, H.L, H.seedlen, @H.Hash, by have := H.sizes; omega⟩

theorem SHA : [Sp80090a.SHA1, Sp80090a.SHA224, Sp80090a.SHA512_224, Sp80090a.SHA256, Sp80090a.SHA512_256,
    Sp80090a.SHA384, Sp80090a.SHA512].map hash =
    [SHA_1, SHA_224, SHA_512_224, SHA_256, SHA_512_256, SHA_384, SHA_512] := rfl

variable (H : ApprovedHash)

theorem Hash_df (x n h) : Sp80090a.Hash_df H x n h = Sp80090aSecond.Hash_df (hash H) x n h.symm := by
  have loop (N : Vector Bool 32) (h i) : Sp80090a.Hash_df.for H x N h i = forAppend i 0x01 fun counter =>
      (counter + 1, H.Hash (Sp80090aSecond.byte counter ++ N ++ x) (by simp; omega)) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Sp80090a.Hash_df.for, forAppend, ih]; simp [Sp80090a.byte, Sp80090aSecond.byte]
  simp only [Sp80090a.Hash_df, loop]; rfl

theorem Hashgen (n V) : Sp80090a.Hashgen H n V = Sp80090aSecond.Hashgen (hash H) n V := by
  have loop (i) : Sp80090a.Hashgen.for H V i = forAppend i V fun data =>
      (Sp80090aSecond.sumMod [data] 1 H.seedlen, H.Hash data (by have := H.sizes; simp; omega)) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Sp80090a.Hashgen.for, forAppend, ih]; simp [← sumMod]
  simp only [Sp80090a.Hashgen, loop]; rfl

variable {H} in
def hashState (W : Sp80090a.Hash_DRBG.State H) : Hash_DRBG.WorkingState (hash H) := ⟨W.V, W.C, W.reseed_counter⟩

theorem Hash_DRBG_Instantiate_algorithm (e n p h) : hashState (Sp80090a.Hash_DRBG_Instantiate_algorithm H e n p h) =
    Sp80090aSecond.Hash_DRBG_Instantiate_algorithm (hash H) e n p h := by
  simp [hashState, Sp80090a.Hash_DRBG_Instantiate_algorithm, Sp80090aSecond.Hash_DRBG_Instantiate_algorithm, Hash_df, byte]

theorem Hash_DRBG_Reseed_algorithm (W e a h) : hashState (Sp80090a.Hash_DRBG_Reseed_algorithm H W e a h) =
    Sp80090aSecond.Hash_DRBG_Reseed_algorithm (hash H) (hashState W) e a h := by
  simp [hashState, Sp80090a.Hash_DRBG_Reseed_algorithm, Sp80090aSecond.Hash_DRBG_Reseed_algorithm, Hash_df, byte]

theorem Hash_DRBG_Generate_algorithm (r W n a h) :
    (Sp80090a.Hash_DRBG_Generate_algorithm H r W n a h).map (Prod.map id hashState) =
      Sp80090aSecond.Hash_DRBG_Generate_algorithm (hash H) r (hashState W) n a h := by
  simp only [Sp80090a.Hash_DRBG_Generate_algorithm, Sp80090aSecond.Hash_DRBG_Generate_algorithm, hashState]
  by_cases W.reseed_counter > r <;> by_cases a = [] <;> simp [*, hashState, Hashgen, ← sumMod, byte, Nat.add_assoc]

theorem HMAC : @Sp80090a.HMAC H = @Sp80090aSecond.HMAC (hash H) := rfl

theorem HMAC_DRBG_Update (x K V h) :
    Sp80090a.HMAC_DRBG_Update H x K V h = Sp80090aSecond.HMAC_DRBG_Update (hash H) x K V h := by
  simp [Sp80090a.HMAC_DRBG_Update, Sp80090aSecond.HMAC_DRBG_Update, HMAC, byte]

variable {H} in
def hmacState (W : Sp80090a.HMAC_DRBG.State H) : HMAC_DRBG.WorkingState (hash H) := ⟨W.V, W.Key, W.reseed_counter⟩

theorem HMAC_DRBG_Instantiate_algorithm (e n p h) : hmacState (Sp80090a.HMAC_DRBG_Instantiate_algorithm H e n p h) =
    Sp80090aSecond.HMAC_DRBG_Instantiate_algorithm (hash H) e n p h := by
  simp only [Sp80090a.HMAC_DRBG_Instantiate_algorithm, HMAC_DRBG_Update]; rfl

theorem HMAC_DRBG_Reseed_algorithm (W e a h) : hmacState (Sp80090a.HMAC_DRBG_Reseed_algorithm H W e a h) =
    Sp80090aSecond.HMAC_DRBG_Reseed_algorithm (hash H) (hmacState W) e a h := by
  simp only [Sp80090a.HMAC_DRBG_Reseed_algorithm, HMAC_DRBG_Update]; rfl

theorem HMAC_DRBG_Generate_algorithm (r W n a h) :
    (Sp80090a.HMAC_DRBG_Generate_algorithm H r W n a h).map (Prod.map id hmacState) =
      Sp80090aSecond.HMAC_DRBG_Generate_algorithm (hash H) r (hmacState W) n a h := by
  simp only [Sp80090a.HMAC_DRBG_Generate_algorithm, Sp80090aSecond.HMAC_DRBG_Generate_algorithm, hmacState,
    HMAC_DRBG_Update, whileShort_eq]
  exact (apply_ite ..).trans (ite_congr rfl (fun _ => rfl) fun _ => rfl)

/-! ## 10.2 -/

abbrev cipher (E : Sp80090a.BlockCipher) : BlockCipher :=
  ⟨E.blocklen, E.keylen, E.Block_Encrypt, by have := E.sizes; omega⟩

theorem onBits : @Sp80090a.AES = @Sp80090aSecond.onBits := rfl

theorem AES : [Sp80090a.AES_128, Sp80090a.AES_192, Sp80090a.AES_256].map cipher = [AES_128, AES_192, AES_256] := rfl

variable (E : Sp80090a.BlockCipher)

theorem BCC : @Sp80090a.BCC E = @Sp80090aSecond.BCC (cipher E) := rfl

theorem Block_Cipher_df.pad (S h) :
    Sp80090a.Block_Cipher_df.pad E S h = Sp80090aSecond.Block_Cipher_df.pad (cipher E) S h := by
  have cast (S : Bits) : (S.length mod E.blocklen).val = S.length % E.blocklen := by simp; omega
  fun_induction Sp80090a.Block_Cipher_df.pad E S h with
  | case1 S h ne ih => rw [Sp80090aSecond.Block_Cipher_df.pad, dif_yes (cast S ▸ ne), ih]; rfl
  | case2 S h eq => rw [Sp80090aSecond.Block_Cipher_df.pad, dif_no (cast S ▸ eq)]

theorem Block_Cipher_df (x n h) :
    Sp80090a.Block_Cipher_df E x n h = Sp80090aSecond.Block_Cipher_df (cipher E) x n h := by
  have step9 (K) (S : Bits) (h : ∀ _, _) := congrArg Prod.snd (whileShort (BitVec.ofNat 32) (E.keylen + E.blocklen) 0 []
    (fun i => (i + 1, Sp80090a.BCC E K (((Sp80090a.bitsMod i 32).toList ++ zeros (E.blocklen - 32)) ++ S) (h i)))
    (fun i => (i + 1, Sp80090aSecond.BCC (cipher E) K ((bitsMsb i ++ zeros (E.blocklen - 32)).toList ++ S)
      (by simpa using h 0)))
    fun i => by
      have : Sp80090a.bitsMod i 32 = bitsMsb (BitVec.ofNat 32 i) :=
        congrArg bitsMsb (BitVec.eq_of_toNat_eq (by simp; omega))
      simp [this, BCC, BitVec.ofNat_add])
  unfold Sp80090a.Block_Cipher_df Sp80090aSecond.Block_Cipher_df
  refine dite_congr rfl (fun _ => rfl) fun _ => ?_
  simp only [Prod.map, id] at step9
  simp only [Block_Cipher_df.pad, step9, Vector.toList_append]
  simp only [whileShort_eq]
  rfl

theorem df (x h) : Sp80090a.df E x h = Sp80090aSecond.df (cipher E) x ⟨h.1, by omega⟩ := by
  simp only [Sp80090a.df, Sp80090aSecond.df, Block_Cipher_df]

theorem padToSeedlen : @Sp80090a.padded E = @Sp80090aSecond.padToSeedlen (cipher E) := by
  funext X h
  refine dite_congr rfl (fun _ => Vector.toList_inj.1 ?_) fun _ => rfl
  simp [Vector.toList_cast, Vector.toList_append, List.take_of_length_le,
    show X.length + (E.seedlen - X.length) ≤ E.seedlen by omega]

variable (c : CounterLength E)

theorem nextBlock (Key V) : (Sp80090a.increment E c V, E.Block_Encrypt Key (Sp80090a.increment E c V)) =
    Sp80090aSecond.nextBlock (cipher E) c c.2.2 Key V := by
  by_cases c < E.blocklen <;> simp [*, Sp80090a.increment, Sp80090aSecond.nextBlock, ← sumMod, leftmost, rightmost]

theorem CTR_DRBG_Update (x Key V) :
    Sp80090a.CTR_DRBG_Update E c x Key V = Sp80090aSecond.CTR_DRBG_Update (cipher E) c c.2.2 x Key V := by
  simp only [Sp80090a.CTR_DRBG_Update, nextBlock, whileShort_eq]; rfl

variable {E} in
def ctrState (W : Sp80090a.CTR_DRBG.State E) : CTR_DRBG.WorkingState (cipher E) := ⟨W.V, W.Key, W.reseed_counter⟩

theorem CTR_DRBG_Instantiate_algorithm.noDf (e p h) : ctrState (Sp80090a.CTR_DRBG_Instantiate_algorithm E c e p h) =
    Sp80090aSecond.CTR_DRBG_Instantiate_algorithm.noDf (cipher E) c c.2.2 e p h := by
  simp only [Sp80090a.CTR_DRBG_Instantiate_algorithm, CTR_DRBG_Update, padToSeedlen]; rfl

theorem CTR_DRBG_Instantiate_algorithm.df (e n p h) :
    ctrState (Sp80090a.CTR_DRBG_Instantiate_algorithm_df E c e n p h) =
      Sp80090aSecond.CTR_DRBG_Instantiate_algorithm.df (cipher E) c c.2.2 e n p h := by
  simp only [Sp80090a.CTR_DRBG_Instantiate_algorithm_df, CTR_DRBG_Update, Agree.df]; rfl

theorem CTR_DRBG_Reseed_algorithm.noDf (W e a h) : ctrState (Sp80090a.CTR_DRBG_Reseed_algorithm E c W e a h) =
    Sp80090aSecond.CTR_DRBG_Reseed_algorithm.noDf (cipher E) c c.2.2 (ctrState W) e a h := by
  simp only [Sp80090a.CTR_DRBG_Reseed_algorithm, CTR_DRBG_Update, padToSeedlen]; rfl

theorem CTR_DRBG_Reseed_algorithm.df (W e a h) : ctrState (Sp80090a.CTR_DRBG_Reseed_algorithm_df E c W e a h) =
    Sp80090aSecond.CTR_DRBG_Reseed_algorithm.df (cipher E) c c.2.2 (ctrState W) e a h := by
  simp only [Sp80090a.CTR_DRBG_Reseed_algorithm_df, CTR_DRBG_Update, Agree.df]; rfl

theorem CTR_DRBG_Generate_algorithm.noDf (r W n a h) :
    (Sp80090a.CTR_DRBG_Generate_algorithm E c r W n a h).map (Prod.map id ctrState) =
      Sp80090aSecond.CTR_DRBG_Generate_algorithm.noDf (cipher E) c c.2.2 r (ctrState W) n a h := by
  simp only [Sp80090a.CTR_DRBG_Generate_algorithm, Sp80090aSecond.CTR_DRBG_Generate_algorithm.noDf, ctrState,
    CTR_DRBG_Update, nextBlock, whileShort_eq, padToSeedlen]
  exact (apply_ite ..).trans (ite_congr rfl (fun _ => rfl) fun _ => rfl)

theorem CTR_DRBG_Generate_algorithm.df (r W n a h) :
    (Sp80090a.CTR_DRBG_Generate_algorithm_df E c r W n a h).map (Prod.map id ctrState) =
      Sp80090aSecond.CTR_DRBG_Generate_algorithm.df (cipher E) c c.2.2 r (ctrState W) n a h := by
  simp only [Sp80090a.CTR_DRBG_Generate_algorithm_df, Sp80090aSecond.CTR_DRBG_Generate_algorithm.df, ctrState,
    CTR_DRBG_Update, nextBlock, whileShort_eq, Agree.df]
  exact (apply_ite ..).trans (ite_congr rfl (fun _ => rfl) fun _ => rfl)

/-! ## 9 -/

def error : Flag → Error
  | .ERROR_FLAG => .ERROR_FLAG
  | .CATASTROPHIC_ERROR_FLAG => .CATASTROPHIC_ERROR_FLAG

def limits (P : Sp80090a.Limits) : Limits :=
  ⟨P.highest_supported_security_strength, P.prediction_resistance_supported, P.max_length, P.max_nonce_length,
    P.max_personalization_string_length, P.max_additional_input_length, P.max_number_of_bits_per_request,
    P.reseed_interval⟩

/-- Two mechanisms have the same limits, and their algorithms agree along `state` on equal strings. -/
structure Same (M : Sp80090a.Mechanism) (m : Mechanism) where
  state : M.WorkingState → m.WorkingState
  limits : limits M.toLimits = m.toLimits
  unit : M.unit = m.unit
  min_length : M.min_length = m.min_length
  instantiate : ∀ s e n p e' n' p', e.val = e'.val → n.val = n'.val → p.val = p'.val →
    state (M.Instantiate_algorithm s e n p) = m.Instantiate_algorithm s e' n' p'
  reseed : ∀ s W e a e' a', e.val = e'.val → a.val = a'.val →
    state (M.Reseed_algorithm (security_strength := s) W e a) = m.Reseed_algorithm s (state W) e' a'
  generate : ∀ W n a a', a.val = a'.val →
    (M.Generate_algorithm W n a).map (Prod.map id state) = m.Generate_algorithm (state W) n a'

theorem Table2 (P : Sp80090a.Limits) :
    Sp80090a.Table2 P ∧ P.max_nonce_length ≤ 2 ^ 63 ↔ Sp80090aSecond.Table2 (limits P) := by
  have := P.interval
  simp only [Sp80090a.Table2, Sp80090aSecond.Table2, limits, ← strengths, P.strength, true_and]; omega

theorem Table3.noDf (P : Sp80090a.Limits) : Sp80090a.Table3 E c false P ↔
    Sp80090aSecond.Table3 (cipher E) c (limits P) ∧ Sp80090aSecond.Table3.noDf (cipher E) (limits P) := by
  simp only [Sp80090a.Table3, Sp80090aSecond.Table3, Sp80090aSecond.Table3.noDf, limits, ← strengths, P.strength,
    P.interval, c.2, true_and, Bool.false_eq_true, ite_false]
  exact And.comm

theorem Table3.df (P : Sp80090a.Limits) : Sp80090a.Table3 E c true P ∧
      P.max_length + P.max_nonce_length + P.max_personalization_string_length < 2 ^ 35 ∧
      P.max_length + P.max_additional_input_length < 2 ^ 35 ↔
    Sp80090aSecond.Table3 (cipher E) c (limits P) ∧ Sp80090aSecond.Table3.df (limits P) := by
  simp only [Sp80090a.Table3, Sp80090aSecond.Table3, Sp80090aSecond.Table3.df, limits, ← strengths, P.strength,
    P.interval, c.2, true_and, ite_true]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨by omega, h.1⟩, h.2⟩⟩

def Hash_DRBG (P h) : Same (Sp80090a.Hash_DRBG H P h) (Sp80090aSecond.Hash_DRBG (hash H) (limits P) ((Table2 P).1 h)) where
  state := hashState
  limits := rfl
  unit := rfl
  min_length := rfl
  instantiate := by rintro _ _ _ _ ⟨⟩ ⟨⟩ ⟨⟩ rfl rfl rfl; dsimp only [Sp80090a.Hash_DRBG]; apply Hash_DRBG_Instantiate_algorithm
  reseed := by rintro _ _ _ _ ⟨⟩ ⟨⟩ rfl rfl; dsimp only [Sp80090a.Hash_DRBG]; apply Hash_DRBG_Reseed_algorithm
  generate := by rintro _ _ _ ⟨⟩ rfl; dsimp only [Sp80090a.Hash_DRBG]; apply Hash_DRBG_Generate_algorithm

def HMAC_DRBG (P h) : Same (Sp80090a.HMAC_DRBG H P h) (Sp80090aSecond.HMAC_DRBG (hash H) (limits P) ((Table2 P).1 h)) where
  state := hmacState
  limits := rfl
  unit := rfl
  min_length := rfl
  instantiate := by rintro _ _ _ _ ⟨⟩ ⟨⟩ ⟨⟩ rfl rfl rfl; dsimp only [Sp80090a.HMAC_DRBG]; apply HMAC_DRBG_Instantiate_algorithm
  reseed := by rintro _ _ _ _ ⟨⟩ ⟨⟩ rfl rfl; dsimp only [Sp80090a.HMAC_DRBG]; apply HMAC_DRBG_Reseed_algorithm
  generate := by rintro _ _ _ ⟨⟩ rfl; dsimp only [Sp80090a.HMAC_DRBG]; apply HMAC_DRBG_Generate_algorithm

def CTR_DRBG.noDf (P h) : Same (Sp80090a.CTR_DRBG E c P h)
    (Sp80090aSecond.CTR_DRBG.noDf (cipher E) c (limits P) ((Table3.noDf E c P).1 h)) where
  state := ctrState
  limits := rfl
  unit := rfl
  min_length := rfl
  instantiate := by rintro _ _ _ _ ⟨⟩ ⟨⟩ ⟨⟩ rfl rfl rfl; apply CTR_DRBG_Instantiate_algorithm.noDf
  reseed := by rintro _ _ _ _ ⟨⟩ ⟨⟩ rfl rfl; apply CTR_DRBG_Reseed_algorithm.noDf
  generate := by rintro _ _ _ ⟨⟩ rfl; apply CTR_DRBG_Generate_algorithm.noDf

def CTR_DRBG.df (P h) : Same (Sp80090a.CTR_DRBG_df E c P h)
    (Sp80090aSecond.CTR_DRBG.df (cipher E) c (limits P) ((Table3.df E c P).1 h)) where
  state := ctrState
  limits := rfl
  unit := rfl
  min_length := rfl
  instantiate := by rintro _ _ _ _ ⟨⟩ ⟨⟩ ⟨⟩ rfl rfl rfl; dsimp only [Sp80090a.CTR_DRBG_df]; apply CTR_DRBG_Instantiate_algorithm.df
  reseed := by rintro _ _ _ _ ⟨⟩ ⟨⟩ rfl rfl; dsimp only [Sp80090a.CTR_DRBG_df]; apply CTR_DRBG_Reseed_algorithm.df
  generate := by rintro _ _ _ ⟨⟩ rfl; dsimp only [Sp80090a.CTR_DRBG_df]; apply CTR_DRBG_Generate_algorithm.df

/-- The four mechanisms, for all limits that the first text admits. -/
theorem mechanisms (P : Sp80090a.Limits) :
    (∀ h, Nonempty (Same (Sp80090a.Hash_DRBG H P h) (Sp80090aSecond.Hash_DRBG (hash H) _ ((Table2 P).1 h)))) ∧
    (∀ h, Nonempty (Same (Sp80090a.HMAC_DRBG H P h) (Sp80090aSecond.HMAC_DRBG (hash H) _ ((Table2 P).1 h)))) ∧
    (∀ h, Nonempty (Same (Sp80090a.CTR_DRBG E c P h)
      (Sp80090aSecond.CTR_DRBG.noDf (cipher E) c _ ((Table3.noDf E c P).1 h)))) ∧
    (∀ h, Nonempty (Same (Sp80090a.CTR_DRBG_df E c P h)
      (Sp80090aSecond.CTR_DRBG.df (cipher E) c _ ((Table3.df E c P).1 h)))) :=
  ⟨fun h => ⟨Hash_DRBG H P h⟩, fun h => ⟨HMAC_DRBG H P h⟩, fun h => ⟨CTR_DRBG.noDf E c P h⟩, fun h => ⟨CTR_DRBG.df E c P h⟩⟩

section
variable {M : Sp80090a.Mechanism} {m : Mechanism} (S : Same M m) {σ α : Type} {k : Nat}

def internal (s : Sp80090a.InternalState M) : InternalState m :=
  ⟨S.state s.working_state, s.security_strength, s.prediction_resistance_flag⟩

def drbg (D : Sp80090a.DRBG M k σ) : DRBG (InternalState m) σ k :=
  ⟨D.internal_state.map (·.map (internal S)), D.source⟩

def result (r : Except Flag α × Sp80090a.DRBG M k σ) : Except Error α × DRBG (InternalState m) σ k :=
  (r.1.mapError error, drbg S r.2)

def entropy {u u'} (hu : u = u') (G : Sp80090a.Source u σ) : Get_entropy_input Error σ u' := fun s e lo hi p =>
  (G e lo hi p s).map (fun | .ok X => .ok ⟨X, X.2.2.1, X.2.2.2, hu ▸ X.2.1⟩ | .error f => .error (error f)) id

/-- Every source of the second text comes from one of the first. -/
theorem entropy_onto {u} (g : Get_entropy_input Error σ u) : ∃ G, entropy rfl G = g := by
  refine ⟨fun e lo hi p s => (g s e lo hi p).map (fun
    | .ok X => .ok ⟨X, X.2.2.2, X.2.1, X.2.2.1⟩
    | .error .ERROR_FLAG => .error .ERROR_FLAG
    | .error .CATASTROPHIC_ERROR_FLAG => .error .CATASTROPHIC_ERROR_FLAG) id, ?_⟩
  funext s e lo hi p
  dsimp only [entropy]
  rcases g s e lo hi p with ⟨(_ | _) | _, _⟩ <;> rfl

/-- The sources of nonces of the second text. -/
abbrev Nonces (m : Mechanism) (σ : Type) := σ → (security_strength : Nat) → Input m.unit 0 m.max_nonce_length × σ

def source (G : Sp80090a.Source M.unit σ) (N : Nonces m σ) : Source m σ := ⟨entropy S.unit G, N⟩

/-- The first text takes the nonce as an argument. Here it is the value that `N` gives after step 6 of 9.1. -/
def nonce (G : Sp80090a.Source M.unit σ) (N : Nonces m σ) (t : Nat) (p : Bool) (s : σ) :
    Sp80090a.Input M.unit 0 M.max_nonce_length :=
  let n := (N (G t (M.min_length t) M.max_length p s).2 t).1
  ⟨n, by rw [S.unit]; exact n.2.2.2, n.2.1, Nat.le_trans n.2.2.1 (Nat.le_of_eq (congrArg (·.max_nonce_length) S.limits.symm))⟩

/-- `G`, left in the state after step 8 of 9.1 where it does not fail. -/
def thenNonce (G : Sp80090a.Source M.unit σ) (N : Nonces m σ) : Sp80090a.Source M.unit σ := fun t lo hi p s =>
  match G t lo hi p s with
  | (.ok e, s) => (.ok e, (N s t).2)
  | (.error f, s) => (.error f, s)

theorem DRBG.obtain (D : Sp80090a.DRBG M k σ) (i) :
    (D.obtain i).map (Prod.map id (internal S)) = (drbg S D).obtain i := by
  unfold Sp80090a.DRBG.obtain Sp80090aSecond.DRBG.obtain
  split <;> simp [drbg, Function.comp_def]

theorem DRBG.set (D : Sp80090a.DRBG M k σ) (i s) :
    drbg S (D.set i s) = (drbg S D).set i (s.map (internal S)) := by
  simp [drbg, Sp80090a.DRBG.set, Sp80090aSecond.DRBG.set]

theorem lowestStrength (s h h') : (Sp80090a.strengths.filter (· ≥ s)).min h = Sp80090aSecond.lowestStrength s h' := by
  rw [List.min_eq_iff]
  simp only [Sp80090aSecond.lowestStrength, Sp80090a.strengths, Sp80090aSecond.strengths, List.filter]
  by_cases s ≤ 112 <;> by_cases s ≤ 128 <;> by_cases s ≤ 192 <;> simp [*] <;> omega

/-- A call of the source, in both texts. -/
theorem entropy_cases (G : Sp80090a.Source M.unit σ) {t t'} (ht : t = t') (p s) :
    (∃ f s', G t (M.min_length t) M.max_length p s = (.error f, s') ∧
      entropy S.unit G s t' (m.min_length t') m.max_length p = (.error (error f), s')) ∨
    ∃ e e' s', G t (M.min_length t) M.max_length p s = (.ok e, s') ∧
      entropy S.unit G s t' (m.min_length t') m.max_length p = (.ok e', s') ∧ e.val = e'.val := by
  subst ht
  rw [← S.min_length, ← S.limits]
  rcases h : G t (M.min_length t) M.max_length p s with ⟨f | e, s'⟩
  · exact .inl ⟨f, s', rfl, by simp [entropy, limits, h]⟩
  · exact .inr ⟨e, ⟨e, e.2.2.1, e.2.2.2, S.unit ▸ e.2.1⟩, s', rfl, by simp [entropy, limits, h], rfl⟩

variable (G : Sp80090a.Source M.unit σ) (N : Nonces m σ) (D : Sp80090a.DRBG M k σ)

/-- The strength is that of step 4. A request above 256 is refused in step 1. -/
theorem Instantiate_function (s p x h) :
    result S (Sp80090a.Instantiate_function (thenNonce G N) D
      (nonce S G N (Sp80090aSecond.lowestStrength (min s 256)) p D.source) s p x h) =
      Sp80090aSecond.Instantiate_function (source S G N) (drbg S D) s p x (S.unit ▸ h) := by
  have L := S.limits
  unfold Sp80090a.Instantiate_function Sp80090aSecond.Instantiate_function
  refine (apply_dite ..).trans (dite_congr (by rw [← L]; rfl) (fun _ => rfl) fun h1 => ?_)
  refine (apply_ite ..).trans (ite_congr (by rw [← L]; rfl) (fun _ => rfl) fun _ => ?_)
  refine (apply_dite ..).trans (dite_congr (by rw [← L]; rfl) (fun _ => rfl) fun _ => ?_)
  have := m.highest
  have ht := lowestStrength s (Sp80090a.lowest_exists M.toLimits (by rw [← L] at h1; exact h1))
    (by simp [Sp80090aSecond.strengths] at this; omega)
  have find : (D.internal_state.map (·.map (internal S))).findFinIdx? (·.isNone) =
      D.internal_state.findFinIdx? (·.isNone) := by
    rcases D.internal_state with ⟨a, rfl⟩
    refine Option.map_injective (f := Fin.val) (fun _ _ => Fin.ext) ?_
    simp [Vector.findFinIdx?, ← Array.findIdx?_eq_map_findFinIdx?_val, Function.comp_def]
  rw [show Sp80090aSecond.lowestStrength (min s 256) = _ from
    .trans (by congr 1; simp [Sp80090aSecond.strengths] at this; omega) ht.symm]
  have inst {t t'} (ht : t = t') (e e' n n' y y') (he : e.val = e'.val) (hn : n.val = n'.val) (hy : y.val = y'.val) :
      S.state (M.Instantiate_algorithm t e n y) = m.Instantiate_algorithm t' e' n' y' :=
    by subst ht; exact S.instantiate _ _ _ _ _ _ _ he hn hy
  obtain ⟨f, s', e1, e2⟩ | ⟨e, e', s', e1, e2, he⟩ := entropy_cases S G ht p D.source
  · simp only [source, thenNonce, drbg, e1, e2]; rfl
  · simp only [source, thenNonce, drbg, e1, e2, find, congrArg (N s') ht]
    cases D.internal_state.findFinIdx? (·.isNone)
    · rfl
    · simp only [result, DRBG.set, Option.map_some, internal]
      rw [inst ht e e' _ (N s' (Sp80090aSecond.lowestStrength s _)).1 _ ⟨x, by omega, by omega, S.unit ▸ h⟩ he
        (by simp only [nonce, e1, congrArg (N s') ht]) (by rfl), ht]; rfl

theorem Reseed_function (i p x h) : result S (Sp80090a.Reseed_function G D i p x h) =
    Sp80090aSecond.Reseed_function (source S G N) (drbg S D) i p x (S.unit ▸ h) := by
  have L := S.limits
  unfold Sp80090a.Reseed_function Sp80090aSecond.Reseed_function
  rw [← DRBG.obtain]
  rcases D.obtain i with _ | ⟨i, state⟩
  · rfl
  simp only [Option.map, Prod.map, id]
  refine (apply_ite ..).trans (ite_congr rfl (fun _ => rfl) fun _ => ?_)
  refine (apply_dite ..).trans (dite_congr (by rw [← L]; rfl) (fun _ => rfl) fun _ => ?_)
  obtain ⟨f, s', e1, e2⟩ | ⟨e, e', s', e1, e2, he⟩ := entropy_cases S G (t := state.security_strength) rfl p D.source
  · simp only [source, drbg, internal, e1, e2]; rfl
  · simp only [source, drbg, internal, e1, e2]
    simp only [result, DRBG.set, Option.map_some, internal]
    rw [S.reseed _ _ e _ e' ⟨x, by omega, by omega, S.unit ▸ h⟩ he (by rfl)]; rfl

/-- The additional input, in the type of the second text. -/
def input (a : Sp80090a.Input M.unit 0 M.max_additional_input_length) : Input m.unit 0 m.max_additional_input_length :=
  ⟨a, a.2.2.1, S.limits ▸ a.2.2.2, S.unit ▸ a.2.1⟩

theorem Generate_function.checks (i n s p x h) :
    (Sp80090a.Generate_function.check D i n s p x h).map (fun (i, state, a) => (i, internal S state, input S a)) =
      Sp80090aSecond.Generate_function.checks (drbg S D) i n s p x (S.unit ▸ h) := by
  have L := S.limits
  unfold Sp80090a.Generate_function.check Sp80090aSecond.Generate_function.checks
  rw [← DRBG.obtain]
  rcases D.obtain i with _ | ⟨i, state⟩
  · rfl
  refine (apply_ite ..).trans (ite_congr (by rw [← L]; rfl) (fun _ => rfl) fun _ => ?_)
  refine (apply_ite ..).trans (ite_congr rfl (fun _ => rfl) fun _ => ?_)
  refine (apply_dite ..).trans (dite_congr (by rw [← L]; rfl) (fun _ => rfl) fun _ => ?_)
  exact (apply_ite ..).trans (ite_congr rfl (fun _ => rfl) fun _ => rfl)

theorem Generate_function.step7 (i state p a flag) :
    (result S (Sp80090a.Generate_function.reseed G D i state p a flag)).map
        (·.map fun (state, a) => (internal S state, input S a)) id =
      Sp80090aSecond.Generate_function.step7 (source S G N) (drbg S D) i (internal S state) p flag (input S a) := by
  unfold Sp80090a.Generate_function.reseed Sp80090aSecond.Generate_function.step7
  split
  · have R := Reseed_function S G N D i p a a.2.1
    split <;> rename_i e <;> rw [e] at R <;> split <;> rename_i e' <;> cases R.trans e'
    · rfl
    · simp [result, Except.mapError, Except.map, internal, input, drbg, Sp80090aSecond.DRBG.obtain]
  · rfl

theorem Generate_function.loop (i state n p a flag) :
    result S (Sp80090a.Generate_function.from7 G D i state n p a flag) =
      Sp80090aSecond.Generate_function.loop (source S G N) (drbg S D) i (internal S state) n p flag (input S a) := by
  fun_induction Sp80090a.Generate_function.from7 G D i state n p a flag with
  | case1 D state p a flag f D' h7 =>
    have h7 := h7 ▸ Generate_function.step7 S G N D i state p a flag
    rw [Sp80090aSecond.Generate_function.loop]
    split <;> rename_i e <;> cases h7.trans e
    rfl
  | case2 D state p a flag state' a' D' h7 h8 _ _ ih =>
    have h7 := h7 ▸ Generate_function.step7 S G N D i state p a flag
    have h8 := h8 ▸ S.generate state'.working_state n a' (input S a') rfl
    rw [Sp80090aSecond.Generate_function.loop]
    split <;> rename_i e <;> cases h7.trans e
    split <;> rename_i e <;> cases h8.trans e
    exact ih
  | case3 D state p a flag state' a' D' h7 bits W h8 =>
    have h7 := h7 ▸ Generate_function.step7 S G N D i state p a flag
    have h8 := h8 ▸ S.generate state'.working_state n a' (input S a') rfl
    rw [Sp80090aSecond.Generate_function.loop]
    split <;> rename_i e <;> cases h7.trans e
    split <;> rename_i e <;> cases h8.trans e
    simp only [result, DRBG.set]; rfl

theorem Generate_function (i n s p x h) : result S (Sp80090a.Generate_function G D i n s p x h) =
    Sp80090aSecond.Generate_function (source S G N) (drbg S D) i n s p x (S.unit ▸ h) := by
  unfold Sp80090a.Generate_function Sp80090aSecond.Generate_function
  rw [← Generate_function.checks S D i n s p x h]
  cases Sp80090a.Generate_function.check D i n s p x h
  · rfl
  · exact Generate_function.loop ..

theorem Uninstantiate_function (i) : result S (Sp80090a.Uninstantiate_function D i) =
    Sp80090aSecond.Uninstantiate_function (drbg S D) i :=
  (apply_dite ..).trans (dite_congr rfl (fun _ => rfl) fun _ => by simp only [result, DRBG.set]; rfl)

theorem Generate_function.withoutReseed (i n s p x h) :
    result S (Sp80090a.Generate_function_without_reseed D i n s p x h) =
      Sp80090aSecond.Generate_function.withoutReseed (drbg S D) i n s p x (S.unit ▸ h) := by
  unfold Sp80090a.Generate_function_without_reseed Sp80090aSecond.Generate_function.withoutReseed
  rw [← Generate_function.checks S D i n s p x h]
  rcases hc : Sp80090a.Generate_function.check D i n s p x h with _ | ⟨j, state, a⟩
  · rfl
  have hj : j = i := by
    unfold Sp80090a.Generate_function.check Sp80090a.DRBG.obtain at hc
    repeat' split at hc
    all_goals simp at hc
    rename_i e _ _ _ _
    split at e <;> simp at e
    obtain ⟨_, _, rfl, _⟩ := e
    rw [← hc.1]
  simp only [Option.map, internal, ← S.generate state.working_state n a (input S a) rfl]
  cases M.Generate_algorithm state.working_state n a
  · simp only [← Uninstantiate_function, hj]; rfl
  · simp only [result, DRBG.set]; rfl

/-! ## 11 -/

def withErrorState (X : Sp80090a.Guarded M k σ) : WithErrorState (DRBG (InternalState m) σ k) :=
  ⟨drbg S X.toDRBG, X.error_state⟩

variable (X : Sp80090a.Guarded M k σ)

theorem guarded (f : _ → Except Flag α × _) (f') (h : ∀ D, result S (f D) = f' (drbg S D)) :
    (X.perform f).map (·.mapError error) (withErrorState S) = Sp80090aSecond.guarded f' (withErrorState S X) := by
  unfold Sp80090a.Guarded.perform Sp80090aSecond.guarded
  refine (apply_ite ..).trans (ite_congr rfl (fun _ => rfl) fun _ => ?_)
  simp only [withErrorState, ← h]
  rcases f X.toDRBG with ⟨(_ | _) | _, _⟩ <;> rfl

theorem intervention : withErrorState S X.intervene = Sp80090aSecond.intervention (withErrorState S X) := by
  simp [withErrorState, Sp80090a.Guarded.intervene, Sp80090aSecond.intervention, drbg]

theorem knownAnswerTest [DecidableEq α] (a b : α) :
    (X.known_answer_test a b).map (·.mapError error) (withErrorState S) =
      Sp80090aSecond.knownAnswerTest a b (withErrorState S X) := by
  by_cases h : a = b <;> simp [Sp80090a.Guarded.known_answer_test, Sp80090aSecond.knownAnswerTest, h] <;>
    first | rfl | exact ⟨rfl, rfl⟩

end

/-! ## A.5 -/

theorem inRange : Sp80090a.shifted = Sp80090aSecond.inRange := rfl

theorem simpleDiscard (r) [NeZero r] (b j h) : Sp80090a.simple_discard r b j h = Sp80090aSecond.simpleDiscard r b j := by
  refine Option.ext fun y => ⟨fun e => ?_, fun e => ?_⟩
  · refine Sp80090a.simple_discard.partial_correctness r b h
      (fun j y => Sp80090aSecond.simpleDiscard r b j = some y) (fun f ih j y e => ?_) j y e
    refine (Sp80090aSecond.simpleDiscard.eq_def ..).trans ?_
    rcases hb : b j with _ | x <;> simp only [hb] at e ⊢
    · exact e
    · split at e
      · exact (dif_yes ‹_› ..).trans e
      · exact (dif_no ‹_› ..).trans (ih _ _ e)
  · refine Sp80090aSecond.simpleDiscard.partial_correctness r b
      (fun j y => Sp80090a.simple_discard r b j h = some y) (fun f ih j y e => ?_) j y e
    rw [Sp80090a.simple_discard]
    rcases hb : b j with _ | x <;> simp only [hb] at e ⊢
    · exact e
    · split at e
      · exact (dif_yes ‹_› ..).trans e
      · exact (dif_no ‹_› ..).trans (ih _ _ e)

theorem complexDiscard (r t) [NeZero r] [NeZero t] (b j h) :
    Sp80090a.complex_discard r t b j h = Sp80090aSecond.complexDiscard r t b j := by
  have digit (c : Nat) : (⟨c % r, Nat.mod_lt _ h.1⟩ : Fin r) = c mod r := Fin.ext (by simp; omega)
  refine Option.ext fun y => ⟨fun e => ?_, fun e => ?_⟩
  · refine Sp80090a.complex_discard.partial_correctness r t b h
      (fun j y => Sp80090aSecond.complexDiscard r t b j = some y) (fun f ih j y e => ?_) j y e
    refine (Sp80090aSecond.complexDiscard.eq_def ..).trans ?_
    rcases hb : b j with _ | x <;> simp only [hb, digit] at e ⊢
    · exact e
    · split at e
      · exact (if_yes ‹_› ..).trans e
      · exact (if_no ‹_› ..).trans (ih _ _ e)
  · refine Sp80090aSecond.complexDiscard.partial_correctness r t b
      (fun j y => Sp80090a.complex_discard r t b j h = some y) (fun f ih j y e => ?_) j y e
    rw [Sp80090a.complex_discard]
    rcases hb : b j with _ | x <;> simp only [hb, digit] at e ⊢
    · exact e
    · split at e
      · exact (if_yes ‹_› ..).trans e
      · exact (if_no ‹_› ..).trans (ih _ _ e)

theorem simpleModular (r s) [NeZero r] (b h) :
    Sp80090a.simple_modular r s b h = Sp80090aSecond.simpleModular r s b h.2 := rfl

end Standards.Sp80090aSecond.Agree
