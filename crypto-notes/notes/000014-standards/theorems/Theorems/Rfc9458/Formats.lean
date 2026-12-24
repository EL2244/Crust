import Standards.Modes.Lemmas
import Standards.Rfc9458
import Theorems.Rfc9180.Protocol

/-! Sections 2 and 3, and parsing in 4.3: each format is read back, and nothing else is read. -/
namespace Standards.Rfc9458
variable {n Npk : ℕ} {X rest : Bytes}

theorem encode_eq (x : BitVec (8 * n)) (h) : encode n x.toNat h = bytesBE x := by
  simp [encode, Rfc9180.I2OSP, Rfc8017.I2OSP, Nat.not_le.2 h]

theorem field_eq_some {x : Vector Byte n} : field n X = some (x, rest) ↔ X = x ++ rest := by
  unfold field
  constructor
  · split <;> rintro ⟨⟩
    simp
  · rintro rfl
    simp [← Vector.toList_inj]

private theorem bytesBE_two (x : BitVec 16) : (bytesBE (n := 2) x).toList = [x.extractLsb' 8 8, x.extractLsb' 0 8] := by
  simp [bytesBE, bytesLE, Vector.toList_ofFn, List.ofFn_succ]

private theorem join_eq (a b : Byte) (x : BitVec 16) : a ++ b = x ↔ a = x.extractLsb' 8 8 ∧ b = x.extractLsb' 0 8 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt]
  simp only [← BitVec.toNat_inj, BitVec.extractLsb'_toNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

theorem field16_eq_some {x : BitVec 16} : field16 X = some (x, rest) ↔ X = bytesBE (n := 2) x ++ rest := by
  simp only [field16, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, field_eq_some, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq, join_eq]
  constructor
  · rintro ⟨⟨⟨_ | ⟨a, _ | ⟨b, _ | _⟩⟩⟩, ⟨⟩⟩, _, rfl, ⟨rfl, rfl⟩, rfl⟩
    rw [bytesBE_two]; rfl
  · rintro rfl
    exact ⟨#v[_, _], _, by rw [bytesBE_two]; rfl, ⟨rfl, rfl⟩, rfl⟩

private theorem exists_one {p : Vector Byte 1 → Prop} : (∃ x, p x) ↔ ∃ b, p #v[b] :=
  ⟨fun | ⟨⟨⟨[b]⟩, _⟩, h⟩ => ⟨b, h⟩, fun ⟨_, h⟩ => ⟨_, h⟩⟩

/-! ## Key configurations -/

private theorem symmetric_eq {l : List SymmetricAlgorithms} (h : 4 ∣ X.length) :
    ((List.finRange _).map fun i => SymmetricAlgorithms.decode (block 4 X i)) = l ↔ X = l.flatMap (·.encode.toList) := by
  have one (Y : Vector Byte 4) (s) : SymmetricAlgorithms.decode Y = s ↔ Y = s.encode := by
    obtain ⟨⟨_ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩⟩, ⟨⟩⟩ := Y
    cases s
    simp [SymmetricAlgorithms.decode, SymmetricAlgorithms.encode, join_eq, ← Vector.toList_inj, and_assoc,
      Vector.toList_append (m := 2) (n := 2), bytesBE_two]
  have back : X = ((List.finRange _).map fun i => SymmetricAlgorithms.decode (block 4 X i)).flatMap (·.encode.toList) := by
    simp only [List.flatMap_map, ← (one _ _).1 rfl, flatten_blocks, Nat.mul_div_cancel' h, List.take_length]
  refine ⟨fun e => e ▸ back, fun e => ?_⟩
  generalize List.map _ _ = l' at back
  rw [back] at e
  clear back
  induction l' generalizing l with
  | nil => cases l <;> simp_all [← List.length_eq_zero_iff]
  | cons a l' ih =>
    cases l with
    | nil => simp [← List.length_eq_zero_iff] at e
    | cons b l =>
      obtain ⟨e₁, e₂⟩ := List.append_inj e (by simp)
      rw [ih e₂, ← (one _ a).2 rfl, (one _ b).2 (Vector.toList_inj.1 e₁)]

private theorem length_symmetric (l : List SymmetricAlgorithms) : (l.flatMap (·.encode.toList)).length = 4 * l.length := by
  simp [List.length_flatMap, Nat.mul_comm]

theorem KeyConfig.length_encode (c : KeyConfig Npk) : c.encode.length = 5 + Npk + 4 * c.symmetric.length := by
  simp only [encode, List.length_append, length_symmetric, Vector.length_toList]; omega

theorem KeyConfig.decode_eq_some {c : KeyConfig Npk} : decode Npk X = some c ↔ X = c.encode := by
  obtain ⟨key_id, kem_id, public_key, symmetric, range⟩ := c
  have e : Rfc9458.encode 2 (4 * symmetric.length) = bytesBE (.ofNat 16 (4 * symmetric.length)) := by
    rw [← encode_eq _ (BitVec.isLt _)]; congr; simp; omega
  simp only [decode, encode, e, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, field_eq_some, field16_eq_some,
    exists_one, Vector.toList_append, List.append_assoc]
  constructor
  · rintro ⟨_, _, rfl, _, _, rfl, _, _, rfl, length, X, rfl, h⟩
    split_ifs at h with ok
    simp only [Option.pure_def, Option.some.injEq, mk.injEq, symmetric_eq (ok.2.2.2 ▸ ok.2.2.1)] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    simp [← length_symmetric, ok.2.2.2]
  · rintro rfl
    refine ⟨key_id, _, rfl, _, _, rfl, _, _, rfl, _, _, rfl, ?_⟩
    rw [dif_yes (by simp; omega)]
    simp [symmetric_eq]

/-- Figure 2 admits configurations that 3.2 cannot prefix with their length. -/
theorem KeyConfig.too_long : ∃ c : KeyConfig 32, ¬c.encode.length < 256 ^ 2 :=
  ⟨⟨0, 0x0020, .replicate _ 0, .replicate 16383 ⟨1, 1⟩, by rw [List.length_replicate]; omega⟩, by
    rw [length_encode, List.length_replicate]; omega⟩

private theorem number_inj (x y : Vector Byte n) (e : natOfBytesBE x = natOfBytesBE y) : x.toList = y := by
  have (z : Vector Byte n) : (bitsMsb (.ofNat (8 * n) (natOfBytesBE z))).toList = bitsOfBytesMsb z := by
    simpa [natOfBitsMsb_bitsOfBytesMsb, ← Vector.toList_inj, List.take_of_length_le] using
      bitsMsb_natOfBitsMsb (first (8 * n) (bitsOfBytesMsb z))
  exact bitsOfBytesMsb_inj (by rw [← this, ← this, e])

theorem unprefixed_eq_some {l : List Bytes} : unprefixed X = some l ↔ ∃ h, X = prefixed l h := by
  have value (x : Bytes) (h) : natOfBytesBE (encode 2 x.length h) = x.length := Rfc9180.OS2IP_I2OSP ..
  constructor
  · fun_induction unprefixed X generalizing l with
    | case1 => rintro ⟨⟩; exact ⟨nofun, rfl⟩
    | case2 X _ _ length le ih =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
      rintro ⟨l, e, rfl⟩
      obtain ⟨h, e⟩ := ih e
      have lt : length < 256 ^ 2 := by
        simpa [int, natOfBitsMsb_bitsOfBytesMsb, min_eq_left ‹2 ≤ X.length›] using int_lt (bitsOfBytesMsb (first 2 X))
      refine ⟨List.forall_mem_cons.2 ⟨Vector.length_toList.trans_lt lt, h⟩, ?_⟩
      have (k h) (e : k = length) : (encode 2 k h).toList = X.take 2 :=
        number_inj _ (first 2 X) ((Rfc9180.OS2IP_I2OSP ..).trans e)
      rw [prefixed, ← e, this _ _ Vector.length_toList, toList_first, ← List.take_add, List.take_append_drop]
    | case3 => nofun
    | case4 => nofun
  · rintro ⟨h, rfl⟩
    induction l with
    | nil => simp [unprefixed, prefixed]
    | cons x l ih =>
      rw [unprefixed, prefixed]
      simp [value, ih, ← List.length_eq_zero_iff, List.drop_append, List.drop_of_length_le]

variable {Npk : BitVec 16 → Option ℕ}

theorem decodeKeys_encodeKeys {configs} (h) (known : ∀ c ∈ configs, Npk c.2.kem_id = some c.1) :
    decodeKeys Npk (encodeKeys configs h) = some configs := by
  simp only [decodeKeys, encodeKeys, unprefixed_eq_some.2 ⟨_, rfl⟩, Option.bind_eq_bind, Option.bind_some,
    List.map_eq_nil_iff, h.1, ↓reduceIte]
  clear h
  induction configs with
  | nil => rfl
  | cons c _ ih =>
    obtain ⟨known, ih⟩ := (List.forall_mem_cons.1 known).imp id ih
    obtain ⟨rest, e⟩ : ∃ rest, c.2.encode = #v[c.2.key_id].toList ++ ((bytesBE (n := 2) c.2.kem_id).toList ++ rest) :=
      ⟨_, by simp only [KeyConfig.encode, Vector.toList_append, List.append_assoc]; rfl⟩
    simp only [List.map_cons, List.filterMapM_cons, ih]
    simp [field_eq_some.2 e, field16_eq_some.2 rfl, known, KeyConfig.decode_eq_some.2 rfl]

/-- One configuration for a known KEM that is not well formed discards the collection. -/
theorem decodeKeys_error {list : List Bytes} (h) {key_id kem_id n} (mem : X ∈ list)
    (start : X = key_id :: bytesBE (n := 2) kem_id ++ rest) (known : Npk kem_id = some n)
    (error : ∀ c : KeyConfig n, X ≠ c.encode) : decodeKeys Npk (prefixed list h) = none := by
  have error := Option.eq_none_iff_forall_ne_some.2 fun c => mt KeyConfig.decode_eq_some.1 (error c)
  have start : field 1 X = some (#v[key_id], bytesBE (n := 2) kem_id ++ rest) := field_eq_some.2 start
  simp only [decodeKeys, unprefixed_eq_some.2 ⟨_, rfl⟩, Option.bind_eq_bind, Option.bind_some, List.ne_nil_of_mem mem,
    ↓reduceIte]
  clear h
  induction mem with
  | head => simp [List.filterMapM_cons, start, field16_eq_some.2 rfl, known, error]
  | tail _ _ ih =>
    simp only [List.filterMapM_cons, ih]
    exact Option.bind_eq_none_iff.2 (by rintro (_ | _) - <;> rfl)

/-- What is read stands in the collection in that order, and what is passed over is for a KEM that is not known. -/
theorem decodeKeys_some {configs} (e : decodeKeys Npk X = some configs) : ∃ list h, X = prefixed list h ∧ list ≠ [] ∧
    (configs.map (·.2.encode)).Sublist list ∧ (∀ c ∈ configs, Npk c.2.kem_id = some c.1) ∧
    ∀ x ∈ list, x ∈ configs.map (·.2.encode) ∨
      ∃ key_id kem_id rest, x = key_id :: bytesBE (n := 2) kem_id ++ rest ∧ Npk kem_id = none := by
  simp only [decodeKeys, Option.bind_eq_bind, Option.bind_eq_some_iff, unprefixed_eq_some] at e
  obtain ⟨list, ⟨h, rfl⟩, e⟩ := e
  split_ifs at e with ne <;> [simp at e; skip]
  refine ⟨list, h, rfl, ne, ?_⟩
  clear h ne
  induction list generalizing configs with
  | nil => cases e; simp
  | cons x list ih =>
    simp only [List.filterMapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, field_eq_some,
      field16_eq_some, exists_one] at e
    obtain ⟨y, ⟨key_id, _, rfl, kem_id, rest, rfl, hy⟩, e⟩ := e
    split at hy
    · next n known =>
      simp only [Option.bind_eq_some_iff, KeyConfig.decode_eq_some, Option.pure_def, Option.some.injEq] at hy
      obtain ⟨c, hc, rfl⟩ := hy
      obtain ⟨_, e', ⟨⟩⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨sub, known', all⟩ := ih e'
      have : kem_id = c.kem_id := by
        simp only [KeyConfig.encode, Vector.toList_append, List.append_assoc] at hc
        have := field16_eq_some.2 (List.append_inj hc rfl).2
        rw [field16_eq_some.2 rfl] at this; cases this; rfl
      rw [hc]
      exact ⟨sub.cons_cons _, List.forall_mem_cons.2 ⟨this ▸ known, known'⟩,
        List.forall_mem_cons.2 ⟨.inl (.head _), fun x m => (all x m).imp_left (.tail _)⟩⟩
    · next unknown =>
      cases hy
      obtain ⟨sub, known', all⟩ := ih e
      exact ⟨sub.cons _, known', List.forall_mem_cons.2
        ⟨.inr ⟨_, _, _, rfl, Option.eq_none_iff_forall_ne_some.2 unknown⟩, all⟩⟩

/-! ## Requests -/

theorem parse_eq_some {r : EncapsulatedRequest n} : parse n X = some r ↔ X = r.key_id ::
    (bytesBE (n := 2) r.kem_id ++ bytesBE (n := 2) r.kdf_id ++ bytesBE (n := 2) r.aead_id ++ r.enc).toList ++ r.ct := by
  cases r
  simp only [parse, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, field_eq_some, field16_eq_some,
    Option.pure_def, Option.some.injEq, EncapsulatedRequest.mk.injEq, exists_one, Vector.toList_append, List.append_assoc,
    List.cons_append]
  constructor
  · rintro ⟨_, _, rfl, _, _, rfl, _, _, rfl, _, _, rfl, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl
  · rintro rfl
    exact ⟨_, _, rfl, _, _, rfl, _, _, rfl, _, _, rfl, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Standards.Rfc9458
