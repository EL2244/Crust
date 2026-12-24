import Standards.Basic.Lemmas
import Standards.Rfc10032
import Standards.Rfc10032Second

/-! The two texts of RFC 10032 are equal, definition by definition. The left sides are those of the second. -/
namespace Standards.Rfc10032Second

/-! ## 2 Conventions and definitions -/

theorem and_eq : @Rfc10032Second.and = @Rfc10032.instAndOpVectorBool_standards := rfl
theorem bits_eq {n : Nat} (x : Vector Standards.Byte n) : bits x = first _ (bitsOfBytesMsb x) := rfl
theorem LE64_eq : @LE64 = @Rfc10032.LE64 := rfl
theorem Byte_eq : @Byte = @Rfc10032.Byte := rfl
theorem Zeros_eq : Zeros = Rfc10032.Zeros := rfl
theorem ZeroPad_eq : @ZeroPad = @Rfc10032.ZeroPad := rfl
theorem Truncate_eq : @Truncate = @Rfc10032.Truncate := rfl
theorem Split_eq (x : Bits) (n : Nat) [NeZero n] : Split x n = Rfc10032.Split x n := rfl
theorem Tail_eq : @Tail = @Rfc10032.Tail := rfl
theorem Block_eq : Block = Rfc10032.Block := rfl
theorem AESRound_eq : AESRound = Rfc10032.AESRound := rfl
theorem CtEq_eq : @CtEq = @Rfc10032.CtEq := rfl
theorem C0_eq : C0 = Rfc10032.C0 := rfl
theorem C1_eq : C1 = Rfc10032.C1 := rfl

theorem Repeat_eq : @Repeat = @Rfc10032.Repeat := by
  funext σ n F S
  have {α : Type} (l : List α) (S : σ) : l.foldr (fun _ S => F S) S = l.length.repeat F S := by
    induction l <;> simp_all [Nat.repeat]
  simp [Repeat, Rfc10032.Repeat, ← List.foldr_reverse, this]

theorem tagLength_iff (t : Nat) : TagLength t ↔ Rfc10032.TagLength t := ⟨fun h => ⟨h.1⟩, fun h => ⟨h.1⟩⟩

theorem SplitInTwo_eq (x : Bits) (n : Nat) [NeZero n] (h h') :
    SplitInTwo x n h = Rfc10032.pair (Rfc10032.Split x n) h' := rfl

theorem ZeroPadBlock_eq (x : Bits) (n : Nat) [NeZero n] (h h') :
    ZeroPadBlock x n h = (Rfc10032.ZeroPad x n).cast h' := rfl

/-! ## 3 and 4 AEGIS-128L and AEGIS-256 -/

theorem limits_eq : P_MAX = Rfc10032.P_MAX ∧ A_MAX = Rfc10032.A_MAX ∧ C_MAX = Rfc10032.C_MAX := ⟨rfl, rfl, rfl⟩

theorem lengths_iff (msg ad : Bits) :
    Lengths msg ad ↔ msg.length ≤ 8 * Rfc10032.P_MAX ∧ ad.length ≤ 8 * Rfc10032.A_MAX := .rfl

variable (t : Nat) [TagLength t] [Rfc10032.TagLength t]

namespace AEGIS_128L
theorem State_eq : State = Rfc10032.AEGIS128L.State := rfl
theorem sizes_eq : K_LEN = Rfc10032.AEGIS128L.K_LEN ∧ N_MAX = Rfc10032.AEGIS128L.K_LEN := ⟨rfl, rfl⟩
theorem Update_eq : Update = Rfc10032.AEGIS128L.Update := rfl
theorem Init_eq : Init = Rfc10032.AEGIS128L.Init := by
  funext key nonce; simp only [Init, Repeat_eq]; rfl
theorem Absorb_eq : Absorb = Rfc10032.AEGIS128L.Absorb := rfl
theorem Enc_eq : Enc = Rfc10032.AEGIS128L.Enc := rfl
theorem Dec_eq : Dec = Rfc10032.AEGIS128L.Dec := rfl
theorem DecPartial_eq {n : Nat} (S : State) (cn : Vector Bool n) (h) :
    DecPartial S cn h = (Rfc10032.AEGIS128L.DecPartial S cn (by simpa)).map id (·.cast (by simp)) := by
  obtain ⟨⟨cn⟩, rfl⟩ := cn
  rfl
theorem Finalize_eq (S : State) : @Finalize S t _ = @Rfc10032.AEGIS128L.Finalize S t _ := by
  funext a m h; simp only [Finalize, Repeat_eq]; rfl
end AEGIS_128L

namespace AEGIS_256
theorem State_eq : State = Rfc10032.AEGIS256.State := rfl
theorem sizes_eq : K_LEN = Rfc10032.AEGIS256.K_LEN ∧ N_MAX = Rfc10032.AEGIS256.K_LEN := ⟨rfl, rfl⟩
theorem Update_eq : Update = Rfc10032.AEGIS256.Update := rfl
theorem Init_eq : Init = Rfc10032.AEGIS256.Init := by
  funext key nonce; simp only [Init, Repeat_eq]; rfl
theorem Absorb_eq : Absorb = Rfc10032.AEGIS256.Absorb := rfl
theorem Enc_eq : Enc = Rfc10032.AEGIS256.Enc := rfl
theorem Dec_eq : Dec = Rfc10032.AEGIS256.Dec := rfl
theorem DecPartial_eq {n : Nat} (S : State) (cn : Vector Bool n) (h) :
    DecPartial S cn h = (Rfc10032.AEGIS256.DecPartial S cn (by simpa)).map id (·.cast (by simp)) := by
  obtain ⟨⟨cn⟩, rfl⟩ := cn
  rfl
theorem Finalize_eq (S : State) : @Finalize S t _ = @Rfc10032.AEGIS256.Finalize S t _ := by
  funext a m h; simp only [Finalize, Repeat_eq]; rfl
end AEGIS_256

/-! ## 5 Parallel modes -/

theorem degree_iff (D : Nat) : Degree D ↔ Rfc10032.Degree D := ⟨fun h => ⟨h.1⟩, fun h => ⟨h.1⟩⟩

variable {D : Nat}

theorem concat_eq (f : Fin D → Block) : concat f = Rfc10032.concat f := rfl

/-- A loop that sets each element from its old value gives the array of the new values. -/
theorem foldl_set {α : Type} (g : Fin D → α → α) (V : Vector α D) :
    (List.finRange D).foldl (fun V (i : Fin D) => V.set i (g i V[i])) V = .ofFn fun i => g i V[i] := by
  have (l : List (Fin D)) (hl : l.Nodup) (V : Vector α D) (j : Fin D) :
      (l.foldl (fun V (i : Fin D) => V.set i (g i V[i])) V)[j] = if j ∈ l then g j V[j] else V[j] := by
    induction l generalizing V with
    | nil => simp
    | cons i l ih => rw [List.foldl_cons, ih (List.nodup_cons.1 hl).2]; grind
  ext j hj
  simpa using this _ (List.nodup_finRange D) V ⟨j, hj⟩

theorem AEGIS_128X.R_eq : AEGIS_128X.R = Rfc10032.AEGIS128X.R := rfl
theorem AEGIS_128X.State_eq : AEGIS_128X.State = Rfc10032.AEGIS128X.State := rfl
theorem AEGIS_256X.R_eq : AEGIS_256X.R = Rfc10032.AEGIS256X.R := rfl
theorem AEGIS_256X.State_eq : AEGIS_256X.State = Rfc10032.AEGIS256X.State := rfl

theorem AEGIS_128X.Update_eq : @AEGIS_128X.Update D = @Rfc10032.AEGIS128X.Update D := by
  funext V M0 M1
  simp only [AEGIS_128X.Update, List.forIn_pure_yield_eq_foldl, bind_pure, Id.run_pure]
  exact foldl_set (fun i S => #v[AESRound S[7] (S[0] ^^^ _), AESRound S[0] S[1], AESRound S[1] S[2],
    AESRound S[2] S[3], AESRound S[3] (S[4] ^^^ _), AESRound S[4] S[5], AESRound S[5] S[6], AESRound S[6] S[7]]) V

theorem AEGIS_256X.Update_eq : @AEGIS_256X.Update D = @Rfc10032.AEGIS256X.Update D := by
  funext V M
  simp only [AEGIS_256X.Update, List.forIn_pure_yield_eq_foldl, bind_pure, Id.run_pure]
  exact foldl_set (fun i S => #v[AESRound S[5] (S[0] ^^^ _), AESRound S[0] S[1], AESRound S[1] S[2],
    AESRound S[2] S[3], AESRound S[3] S[4], AESRound S[4] S[5]]) V

variable [Degree D] [Rfc10032.Degree D]

theorem ctx_eq : ctx D = Rfc10032.ctx := rfl

namespace AEGIS_128X
theorem Init_eq : Init D = Rfc10032.AEGIS128X.Init := by
  funext key nonce; simp only [Init, Repeat_eq, Update_eq]; rfl
theorem Absorb_eq : @Absorb D _ = Rfc10032.AEGIS128X.Absorb := by
  funext V ai; simp only [Absorb, Update_eq]; rfl
theorem Enc_eq : @Enc D _ = Rfc10032.AEGIS128X.Enc := by
  funext V xi; simp only [Enc, Update_eq]; rfl
theorem Dec_eq : @Dec D _ = Rfc10032.AEGIS128X.Dec := by
  funext V ci; simp only [Dec, Update_eq]; rfl
theorem DecPartial_eq {n : Nat} (V : State D) (cn : Vector Bool n) (h) :
    DecPartial V cn h = (Rfc10032.AEGIS128X.DecPartial V cn (by simpa)).map id (·.cast (by simp)) := by
  obtain ⟨⟨cn⟩, rfl⟩ := cn
  simp only [DecPartial, Update_eq]; rfl
omit [Degree D] [Rfc10032.Degree D] in
theorem Finalize_eq (V : State D) : @Finalize D V t _ = @Rfc10032.AEGIS128X.Finalize D V t _ := by
  funext a m h; simp only [Finalize, Repeat_eq, Update_eq]; rfl
end AEGIS_128X

namespace AEGIS_256X
theorem addContext_eq : @addContext D _ = Rfc10032.AEGIS256X.addContext := rfl
theorem Init_eq : Init D = Rfc10032.AEGIS256X.Init := by
  funext key nonce; simp only [Init, Repeat_eq, Update_eq]; rfl
omit [Degree D] [Rfc10032.Degree D] in
theorem Absorb_eq : @Absorb D = Rfc10032.AEGIS256X.Absorb := Update_eq
omit [Degree D] [Rfc10032.Degree D] in
theorem Enc_eq : @Enc D = Rfc10032.AEGIS256X.Enc := by
  funext V xi; simp only [Enc, Update_eq]; rfl
omit [Degree D] [Rfc10032.Degree D] in
theorem Dec_eq : @Dec D = Rfc10032.AEGIS256X.Dec := by
  funext V ci; simp only [Dec, Update_eq]; rfl
theorem DecPartial_eq {n : Nat} (V : State D) (cn : Vector Bool n) (h) :
    DecPartial V cn h = (Rfc10032.AEGIS256X.DecPartial V cn (by simpa)).map id (·.cast (by simp)) := by
  obtain ⟨⟨cn⟩, rfl⟩ := cn
  simp only [DecPartial, Update_eq]; rfl
omit [Degree D] [Rfc10032.Degree D] in
theorem Finalize_eq (V : State D) : @Finalize D V t _ = @Rfc10032.AEGIS256X.Finalize D V t _ := by
  funext a m h; simp only [Finalize, Repeat_eq, Update_eq]; rfl
end AEGIS_256X

/-! ## Encryption and decryption: 3.1, 3.2, 4.1, 4.2, 5.2, 5.3 -/

/-- A variant of the first text as a mode of the second. -/
abbrev Mode.of (X : Rfc10032.Variant) : Mode (8 * X.K_LEN) :=
  { X with
    DecPartial S cn h := (X.DecPartial S cn (by simpa)).map id (·.cast (by simp))
    Finalize S t h := @X.Finalize S t ((tagLength_iff t).1 h) }

theorem Mode.Encrypt_eq (X : Rfc10032.Variant) : @Mode.Encrypt _ (.of X) t _ = @X.Encrypt t _ := by
  funext msg ad key nonce h
  simp only [Mode.Encrypt, Rfc10032.Variant.Encrypt, Vector.map_const']; rfl

theorem Mode.Decrypt_eq (X : Rfc10032.Variant) : @Mode.Decrypt _ (.of X) t _ = @X.Decrypt t _ := by
  funext ct tag ad key nonce h
  simp only [Mode.Decrypt, Rfc10032.Variant.Decrypt, Vector.map_const', Vector.length_toList, Tail_eq]
  split
  · rfl
  · rename_i e
    have : Zeros (ct.length % X.R) = Rfc10032.Tail ct (ct.length % X.R) (Nat.mod_le ..) := by
      have := congrArg List.length (Classical.not_not.1 e)
      ext i hi; simp at this; omega
    rw [this]; rfl

theorem AEGIS_128X_eq : AEGIS_128X D = .of (Rfc10032.AEGIS128X D) := by
  open AEGIS_128X in
  simp only [AEGIS_128X, Mode.of, Init_eq, Absorb_eq, Enc_eq, Dec_eq]
  congr
  · funext n V cn h; exact AEGIS_128X.DecPartial_eq ..
  · funext V t h; exact @AEGIS_128X.Finalize_eq t h ((tagLength_iff t).1 h) D V

theorem AEGIS_256X_eq : AEGIS_256X D = .of (Rfc10032.AEGIS256X D) := by
  open AEGIS_256X in
  simp only [AEGIS_256X, Mode.of, Init_eq, Absorb_eq, Enc_eq, Dec_eq]
  congr
  · funext n V cn h; exact AEGIS_256X.DecPartial_eq ..
  · funext V t h; exact @AEGIS_256X.Finalize_eq t h ((tagLength_iff t).1 h) D V

theorem named_eq : AEGIS_128X2 = .of Rfc10032.AEGIS128X2 ∧ AEGIS_128X4 = .of Rfc10032.AEGIS128X4 ∧
    AEGIS_256X2 = .of Rfc10032.AEGIS256X2 ∧ AEGIS_256X4 = .of Rfc10032.AEGIS256X4 :=
  ⟨AEGIS_128X_eq, AEGIS_128X_eq, AEGIS_256X_eq, AEGIS_256X_eq⟩

theorem AEGIS_128L.Encrypt_eq : @AEGIS_128L.Encrypt t _ = @Rfc10032.Variant.Encrypt t _ Rfc10032.AEGIS128L := by
  rw [← Mode.Encrypt_eq]; funext msg ad key nonce h
  simp only [Encrypt, Init_eq, Finalize_eq]; rfl

theorem AEGIS_128L.Decrypt_eq : @AEGIS_128L.Decrypt t _ = @Rfc10032.Variant.Decrypt t _ Rfc10032.AEGIS128L := by
  rw [← Mode.Decrypt_eq]; funext ct tag ad key nonce h
  simp only [Decrypt, Init_eq, DecPartial_eq, Finalize_eq]; rfl

theorem AEGIS_256.Encrypt_eq : @AEGIS_256.Encrypt t _ = @Rfc10032.Variant.Encrypt t _ Rfc10032.AEGIS256 := by
  rw [← Mode.Encrypt_eq]; funext msg ad key nonce h
  simp only [Encrypt, Init_eq, Finalize_eq]; rfl

theorem AEGIS_256.Decrypt_eq : @AEGIS_256.Decrypt t _ = @Rfc10032.Variant.Decrypt t _ Rfc10032.AEGIS256 := by
  rw [← Mode.Decrypt_eq]; funext ct tag ad key nonce h
  simp only [Decrypt, Init_eq, DecPartial_eq, Finalize_eq]; rfl

theorem AEGIS_128X.Encrypt_eq :
    @Mode.Encrypt _ (AEGIS_128X D) t _ = @Rfc10032.Variant.Encrypt t _ (Rfc10032.AEGIS128X D) := by
  rw [AEGIS_128X_eq]; exact Mode.Encrypt_eq t (Rfc10032.AEGIS128X D)

theorem AEGIS_128X.Decrypt_eq :
    @Mode.Decrypt _ (AEGIS_128X D) t _ = @Rfc10032.Variant.Decrypt t _ (Rfc10032.AEGIS128X D) := by
  rw [AEGIS_128X_eq]; exact Mode.Decrypt_eq t (Rfc10032.AEGIS128X D)

theorem AEGIS_256X.Encrypt_eq :
    @Mode.Encrypt _ (AEGIS_256X D) t _ = @Rfc10032.Variant.Encrypt t _ (Rfc10032.AEGIS256X D) := by
  rw [AEGIS_256X_eq]; exact Mode.Encrypt_eq t (Rfc10032.AEGIS256X D)

theorem AEGIS_256X.Decrypt_eq :
    @Mode.Decrypt _ (AEGIS_256X D) t _ = @Rfc10032.Variant.Decrypt t _ (Rfc10032.AEGIS256X D) := by
  rw [AEGIS_256X_eq]; exact Mode.Decrypt_eq t (Rfc10032.AEGIS256X D)

/-! ## 6 and 7 Encoding, and the stream cipher -/

omit [TagLength t] [Rfc10032.TagLength t] in
/-- The first text has the bound by `C_MAX` as a precondition. -/
theorem combined_ct_eq {n : Nat} (ct : Vector Bool n) (tag h) : combined_ct ct tag = Rfc10032.combined_ct t ct tag h := rfl

omit [TagLength t] in
/-- The first text fixes the length of the tag that it discards, and the second takes either. -/
theorem Stream_eq (X : Rfc10032.Variant) (len : Nat) (key nonce : Vector Bool (8 * X.K_LEN)) (h) :
    Stream (@X.Encrypt t _) len key (some nonce) h = X.Stream len key nonce h ∧
    Stream (@X.Encrypt t _) len key none h = X.Stream len key (h := h) :=
  ⟨rfl, rfl⟩

/-! ## 8 Message authentication codes -/

theorem AEGIS_128L.Mac_eq : @AEGIS_128L.Mac t _ = @Rfc10032.AEGISMAC128L.Mac t _ := by
  funext data key nonce h; simp only [Mac, Init_eq, Finalize_eq]; rfl

theorem AEGIS_256.Mac_eq : @AEGIS_256.Mac t _ = @Rfc10032.AEGISMAC256.Mac t _ := by
  funext data key nonce h; simp only [Mac, Init_eq, Finalize_eq]; rfl

namespace AEGIS_128X
omit [Degree D] [Rfc10032.Degree D] in
theorem finalizeLanes_eq (V : State D) :
    @finalizeLanes D V t _ = @Rfc10032.AEGISMAC128X.finalizeInstances t _ D V := by
  funext len h; simp only [finalizeLanes, Repeat_eq, Update_eq]; rfl
theorem FinalizeMac_eq (V : State D) : @FinalizeMac D _ V t _ = @Rfc10032.AEGISMAC128X.FinalizeMac t _ D _ V := by
  funext len h
  unfold FinalizeMac; rw [finalizeLanes_eq]
  simp only [Repeat_eq, Update_eq, Absorb_eq]; rfl
theorem Mac_eq : @Mac D _ t _ = @Rfc10032.AEGISMAC128X.Mac t _ D _ := by
  funext data key nonce h; simp only [Mac, Init_eq, Absorb_eq, FinalizeMac_eq]; rfl
end AEGIS_128X

namespace AEGIS_256X
omit [Degree D] [Rfc10032.Degree D] in
theorem finalizeLanes_eq (V : State D) :
    @finalizeLanes D V t _ = @Rfc10032.AEGISMAC256X.finalizeInstances t _ D V := by
  funext len h; simp only [finalizeLanes, Repeat_eq, Update_eq]; rfl
theorem FinalizeMac_eq (V : State D) : @FinalizeMac D _ V t _ = @Rfc10032.AEGISMAC256X.FinalizeMac t _ D _ V := by
  funext len h
  unfold FinalizeMac; rw [finalizeLanes_eq]
  simp only [Repeat_eq, Update_eq, Absorb_eq]; rfl
theorem Mac_eq : @Mac D _ t _ = @Rfc10032.AEGISMAC256X.Mac t _ D _ := by
  funext data key nonce h; simp only [Mac, Init_eq, Absorb_eq, FinalizeMac_eq]; rfl
end AEGIS_256X

/-! ## 10 IANA considerations -/

theorem aead_eq (X : Rfc10032.Variant) (h) : aead X.K_LEN t (@X.Encrypt t _) (@X.Decrypt t _) h = X.aead t := by
  have (N : Bytes) (h) : bits (first X.K_LEN N h) = first (8 * X.K_LEN) (bitsOfBytesMsb N) :=
    Vector.toList_inj.1 (by simp [bits, bitsOfBytesMsb_take, List.take_take])
  simp only [aead, this]; rfl

theorem registry_eq (id : Nat) : registry t id = Rfc10032.registry t id := by
  unfold registry
  split
  · rw [AEGIS_128L.Encrypt_eq, AEGIS_128L.Decrypt_eq]; exact congrArg some (aead_eq t Rfc10032.AEGIS128L _)
  · rw [AEGIS_256.Encrypt_eq, AEGIS_256.Decrypt_eq]; exact congrArg some (aead_eq t Rfc10032.AEGIS256 _)
  · rw [AEGIS_128X.Encrypt_eq, AEGIS_128X.Decrypt_eq]; exact congrArg some (aead_eq t Rfc10032.AEGIS128X2 _)
  · rw [AEGIS_128X.Encrypt_eq, AEGIS_128X.Decrypt_eq]; exact congrArg some (aead_eq t Rfc10032.AEGIS128X4 _)
  · rw [AEGIS_256X.Encrypt_eq, AEGIS_256X.Decrypt_eq]; exact congrArg some (aead_eq t Rfc10032.AEGIS256X2 _)
  · rw [AEGIS_256X.Encrypt_eq, AEGIS_256X.Decrypt_eq]; exact congrArg some (aead_eq t Rfc10032.AEGIS256X4 _)
  · unfold Rfc10032.registry; split <;> first | contradiction | rfl

end Standards.Rfc10032Second
