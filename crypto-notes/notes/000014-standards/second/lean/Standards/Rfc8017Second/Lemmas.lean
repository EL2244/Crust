import Standards.Basic.Lemmas
import Standards.Rfc8017Second

/-! Decoding is the inverse of the DER encoding. -/
namespace Standards.Rfc8017Second
open Syntax

theorem OS2IP_append (X : Bytes) (b : Byte) : OS2IP (X ++ [b]) = b.toNat + 256 * OS2IP X := by
  simp [OS2IP, natOfBytesBE, natOfBytesLE]

theorem OS2IP_I2OSP {x n : Nat} {X : Vector Byte n} (h : I2OSP x n = some X) : OS2IP X = x := by
  unfold I2OSP at h; split at h <;> cases h
  rw [OS2IP, ← natOfBitsMsb_bitsOfBytesMsb, bitsOfBytesMsb_bytesBE]
  simp [natOfBitsMsb, bitsMsb, natOfBitsLsb_bitsLsb]

theorem readLength_lengthOctets {n : Nat} {L : Bytes} (h : lengthOctets n = some L) (Y : Bytes) :
    readLength (L ++ Y) = some (L.length, n) := by
  unfold lengthOctets at h
  split at h
  · cases h; simp [readLength, BitVec.le_def, *]
  split at h
  · obtain ⟨X, hX, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    have : octetLength n ≠ 0 := fun e => by
      have := OS2IP_I2OSP hX
      rw [show X.toList = [] from List.eq_nil_of_length_eq_zero (by simp [e])] at this
      have : n = 0 := this.symm
      omega
    simp [readLength, BitVec.le_def, show ¬128 + octetLength n ≤ 127 by omega, OS2IP_I2OSP hX, Nat.add_comm]
  · cases h

theorem integerOctets_spec (i : Int) :
    let n := (integerOctets i).length
    2 ∣ 2 ^ (8 * n) ∧ -(2 ^ (8 * n) : Nat) ≤ 2 * i ∧ 2 * i < (2 ^ (8 * n) : Nat) ∧
      (OS2IP (integerOctets i) : Int) = if i < 0 then i + (2 ^ (8 * n) : Nat) else i := by
  fun_induction integerOctets i with
  | case1 i h => simp [OS2IP, natOfBytesBE, natOfBytesLE, BitVec.toNat_ofInt]; omega
  | case2 i h ih =>
    dsimp only at *
    rw [List.length_append, List.length_singleton, OS2IP_append, BitVec.toNat_ofInt, Nat.mul_succ, Nat.pow_add]
    generalize 2 ^ (8 * (integerOctets (i / 256)).length) = N at *
    omega

theorem toInt_integerOctets (i : Int) :
    (BitVec.ofNat (8 * (integerOctets i).length) (OS2IP (integerOctets i))).toInt = i := by
  obtain ⟨-, h1, h2, h3⟩ := integerOctets_spec i
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem read_subidentifier (x : Nat) (b : Byte) (hb : b = 0 ∨ b = 0x80) (Y : Bytes) :
    readSubidentifiers 0 (subidentifier x b ++ Y) =
      if b = 0 then x :: readSubidentifiers 0 Y else readSubidentifiers x Y := by
  have octet : ∀ y : Fin 128, ((0 : Byte) ||| .ofNat 8 y).toNat = y ∧ ((0x80 : Byte) ||| .ofNat 8 y).toNat = 128 + y := by
    decide +kernel
  fun_induction subidentifier x b generalizing Y with
  | case1 x b o h =>
    have := octet (x mod 128)
    have e : (x mod 128).val = x := by simp; omega
    rcases hb with rfl | rfl <;>
      simp +zetaDelta only [List.singleton_append, readSubidentifiers, BitVec.le_def, this] <;>
      rw [e] <;> simp [show x ≤ 127 by omega, show ¬128 + x ≤ 127 by omega]
  | case2 x b o h ih =>
    have := octet (x mod 128)
    have e : (x mod 128).val = x % 128 := by simp; omega
    rw [List.append_assoc, ih (.inr rfl), if_no (by decide)]
    rcases hb with rfl | rfl <;>
      simp +zetaDelta only [List.singleton_append, readSubidentifiers, BitVec.le_def, this] <;>
      rw [e] <;> simp [show x % 128 ≤ 127 by omega, show ¬128 + x % 128 ≤ 127 by omega, Nat.div_add_mod]

theorem readOID_octets (o : OID) :
    readOID (((o.X * 40 + o.Y) :: o.arcs).flatMap (subidentifier ·)) = some o := by
  have (xs : List Nat) : readSubidentifiers 0 (xs.flatMap (subidentifier ·)) = xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.flatMap_cons, read_subidentifier _ _ (.inl rfl), if_yes rfl, ih]
  obtain ⟨X, Y, arcs, h⟩ := o
  have hX := X.isLt
  simp only [readOID, this] at *
  split <;> simp [Fin.ext_iff] at * <;> omega

/-- One encoding at the head of a string is cut into its parts. -/
theorem read_encoding {id : Byte} {C E : Bytes} (h : encoding id C = some E) (Y : Bytes) :
    read (E ++ Y) = (do
      let v : Value ←
        if id = 0x02 then some (.integer (BitVec.ofNat (8 * C.length) (OS2IP C)).toInt)
        else if id = 0x04 then some (.octetString C)
        else if id = 0x05 then some .null
        else if id = 0x06 then .oid <$> readOID C
        else if id = 0x30 then .sequence <$> read C
        else if h : 0xA0 ≤ id.toNat ∧ id.toNat ≤ 0xBE then do
          let [base] ← read C | none
          some (.explicit ⟨id.toNat - 0xA0, by omega⟩ base)
        else none
      some (v :: (← read Y))) := by
  obtain ⟨L, hL, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  rw [List.append_assoc, List.cons_append, read, readLength_lengthOctets hL]
  simp [← List.drop_drop]
  rfl

mutual
theorem read_encode (v : Value) {E : Bytes} (h : v.encode = some E) (Y : Bytes) :
    read (E ++ Y) = (read Y).bind fun vs => some (v :: vs) := by
  match v with
  | .integer i | .octetString i | .null => rw [read_encoding h]; simp [toInt_integerOctets]
  | .oid o => rw [read_encoding h, readOID_octets]; simp
  | .sequence vs =>
    obtain ⟨C, hC, h⟩ := Option.bind_eq_some_iff.1 h
    rw [read_encoding h, read_encodeAll vs hC]; simp
  | .explicit t v =>
    obtain ⟨C, hC, h⟩ := Option.bind_eq_some_iff.1 h
    have := read_encode v hC []
    have ht := t.isLt
    simp [read] at this
    rw [read_encoding h, this]
    simp [← BitVec.toNat_inj, show ∀ k, 160 + t.val = k ↔ 160 ≤ k ∧ t.val = k - 160 by omega,
      show 160 + t.val ≤ 190 by omega]

theorem read_encodeAll (vs : List Value) {E : Bytes} (h : Value.encodeAll vs = some E) : read E = some vs := by
  match vs with
  | [] => cases h; rw [read]
  | v :: vs =>
    obtain ⟨A, hA, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨B, hB, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    rw [read_encode v hA, read_encodeAll vs hB]; rfl
end

/-- Every value of the type is read back. -/
class Lawful (α : Type) [Syntax α] : Prop where
  ofValue_value (a : α) : ofValue (value a) = some a
open Lawful

variable {α : Type} [Syntax α] [Lawful α]

theorem decode_eq_some {X : Bytes} {a : α} : decode α X = some a ↔ DER a = some X := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [decode, bind, Option.bind_eq_some_iff] at h
    obtain ⟨vs, -, h⟩ := h
    split at h
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨b, -, h⟩ := h
      split at h <;> simp_all
    · cases h
  · have := read_encode _ h []
    simp [read] at this
    simp [decode, this, ofValue_value, h]

theorem DER_inj {X : Bytes} {a b : α} (ha : DER a = some X) (hb : DER b = some X) : a = b :=
  Option.some.inj ((decode_eq_some.2 ha).symm.trans (decode_eq_some.2 hb))

/-- Components with other tags do not begin with this one. -/
def Above (tag : Fin 31) (vs : List Value) : Prop := ∀ t v rest, vs = .explicit t v :: rest → tag < t

theorem read_component [DecidableEq α] (tag : Fin 31) (d a : α) {vs : List Value} (h : Above tag vs) :
    readComponent tag d (component tag d a ++ vs) = some (a, vs) := by
  unfold component; split
  · subst a
    rw [List.nil_append]; unfold readComponent; split
    · rw [if_no (Fin.ne_of_gt (h _ _ _ rfl))]
    · rfl
  · simp [readComponent, ofValue_value]

omit [Lawful α] in
theorem above_component [DecidableEq α] {s t : Fin 31} (hst : s < t) (d a : α) {vs : List Value} (h : Above t vs) :
    Above s (component t d a ++ vs) := by
  unfold component; split
  · exact fun _ _ _ e => Fin.lt_trans hst (h _ _ _ e)
  · rintro _ _ _ ⟨⟩; exact hst

theorem above_nil (t : Fin 31) : Above t [] := nofun

instance : Lawful Int := ⟨fun _ => rfl⟩
instance : Lawful OID := ⟨fun _ => rfl⟩
instance : Lawful RSAPublicKey := ⟨fun _ => rfl⟩
instance : Lawful OtherPrimeInfo := ⟨fun _ => rfl⟩

instance : Lawful OtherPrimeInfos := ⟨fun ⟨infos, h⟩ => by
  have (l : List OtherPrimeInfo) : (l.map value).mapM ofValue = some l := by
    induction l <;> simp_all [ofValue_value]
  simp only [ofValue, value] at *
  simp [this, h]⟩

instance : Lawful RSAPrivateKey := ⟨fun ⟨v, n, e, d, p, q, dP, dQ, qInv, o, h⟩ => by
  cases o with
  | none => simp [ofValue, value, h]
  | some o =>
    have := ofValue_value o
    simp only [ofValue, value] at *
    simp_all⟩

instance {set : List OID} : Lawful (HashIdentifier set) := ⟨fun ⟨a, p, h⟩ => by
  cases p <;> simp_all [ofValue, value]⟩

instance : Lawful MaskGenAlgorithm := ⟨fun ⟨a⟩ => by
  show (if id_mgf1 = id_mgf1 then _ <$> ofValue (value a) else none) = _
  simp [ofValue_value]⟩

instance : Lawful PSourceAlgorithm := ⟨fun ⟨_⟩ => by simp [ofValue, value]⟩
instance : Lawful TrailerField := ⟨fun ⟨_, h⟩ => by simp [ofValue, value, h]⟩

instance : Lawful RSAES_OAEP_params := ⟨fun ⟨a, b, c⟩ => by
  have h2 := above_nil 2
  have h1 := above_component (show 1 < 2 by decide) pSpecifiedEmpty c h2
  have h0 := above_component (show 0 < 1 by decide) mgf1SHA1 b h1
  show (readComponent 0 sha1 (_ ++ _ ++ _) >>= _) = _
  rw [← List.append_nil (component 2 _ _), List.append_assoc]
  simp only [read_component _ _ _ h0, read_component _ _ _ h1, read_component _ _ _ h2, bind, Option.bind_some]⟩

instance : Lawful RSASSA_PSS_params := ⟨fun ⟨a, b, c, d⟩ => by
  have h3 := above_nil 3
  have h2 := above_component (show 2 < 3 by decide) trailerFieldBC d h3
  have h1 := above_component (show 1 < 2 by decide) 20 c h2
  have h0 := above_component (show 0 < 1 by decide) mgf1SHA1 b h1
  show (readComponent 0 sha1 (_ ++ _ ++ _ ++ _) >>= _) = _
  rw [← List.append_nil (component 3 _ _), List.append_assoc, List.append_assoc]
  simp only [read_component _ _ _ h0, read_component _ _ _ h1, read_component _ _ _ h2, read_component _ _ _ h3,
    bind, Option.bind_some]⟩

instance : Lawful DigestInfo := ⟨fun ⟨a, d⟩ => by
  show (ofValue (value a) >>= _) = _
  simp [ofValue_value]⟩

instance : Lawful PKCS1Algorithm := ⟨fun
  | .null a h => dif_yes h _ _
  | .RSAES_OAEP a => by
    show (if _ then _ <$> ofValue (value a) else _) = _
    rw [if_yes rfl, ofValue_value]; rfl
  | .pSource (.pSpecified L) => by
    show (if _ then _ else if _ then _ else _ <$> ofValue (value (PSourceAlgorithm.pSpecified L))) = _
    rw [if_no (by decide), if_no (by decide), ofValue_value]; rfl
  | .RSASSA_PSS a => by
    show (if _ then _ else if _ then _ <$> ofValue (value a) else _) = _
    rw [if_no (by decide), if_yes rfl, ofValue_value]; rfl⟩

end Standards.Rfc8017Second
