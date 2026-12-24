import Theorems.Rfc9458
import Theorems.Rfc9458Second

/-! The two texts of RFC 9458 agree. -/
namespace Standards.Rfc9458Second.Agree
open Rfc9180
open Rfc9458 (SymmetricAlgorithms Strings Retained Key Combination field_eq_some field16_eq_some)

theorem field (n : ℕ) (X : Bytes) (i : ℕ) (h) : Rfc9458.field n (X.drop i) = some (slice X i n h, X.drop (i + n)) :=
  field_eq_some.2 (by rw [toList_slice, ← List.drop_drop, List.take_append_drop])

theorem field16 (X : Bytes) (i : ℕ) (h) : Rfc9458.field16 (X.drop i) = some (word X i 2 h, X.drop (i + 2)) :=
  field16_eq_some.2 (by rw [bytesBE_word, toList_slice, ← List.drop_drop, List.take_append_drop])

/-! ## 3 Key configuration -/

def algorithms : SymmetricAlgorithms ≃ BitVec 32 where
  toFun s := symmetricAlgorithm s.kdf_id s.aead_id
  invFun w := ⟨w.extractLsb' 16 16, w.extractLsb' 0 16⟩
  left_inv _ := congrArg₂ _ BitVec.extractLsb'_append_eq_left BitVec.extractLsb'_append_eq_right
  right_inv _ := BitVec.extractLsb'_append_extractLsb' (w := 16) (len := 16)

def config : (Σ Npk, Rfc9458.KeyConfig Npk) ≃ KeyConfig where
  toFun c := ⟨c.2.key_id, c.2.kem_id, c.2.public_key, ⟨(c.2.symmetric.map algorithms).toArray, by simp; rfl⟩,
    by have := c.2.range; omega⟩
  invFun c := ⟨_, c.key_id, c.kem_id, c.publicKey, c.symmetric.toList.map algorithms.symm,
    by have := c.count; simp; omega⟩
  left_inv c := by simp [← Vector.toList_toArray]
  right_inv := fun ⟨_, _, _, ⟨⟨_⟩, rfl⟩, _⟩ => by simp [Vector.toList]; congr 1 <;> simp

theorem bytes (c) : (config c).bytes.toList = c.2.encode := by
  have (s : SymmetricAlgorithms) : bytesBE (n := 4) (algorithms s) = s.encode := bytesBE_append (m := 2) (n := 2) ..
  have one (b : Byte) : (bytesBE (n := 1) b).toList = [b] := by simp [bytesBE, bytesLE, Vector.toList_ofFn]
  have two (x h) : Rfc9458.encode 2 x h = bytesBE (.ofNat 16 x) := by
    rw [← Rfc9458.encode_eq _ (BitVec.isLt _)]; congr; exact (Nat.mod_eq_of_lt h).symm
  simp only [toList_bytes, Rfc9458.KeyConfig.encode, config, Equiv.coe_fn_mk, one, two, Vector.toList_append,
    List.append_assoc, Nat.mul_comm 4]
  simp [Vector.flatten, List.flatMap_def, Function.comp_def, this]; rfl

/-- The first text is given `Npk` here, and looks it up in `decodeKeys`. -/
theorem read (Npk X) : (Rfc9458.KeyConfig.decode Npk X).map (config ⟨Npk, ·⟩) =
    (KeyConfig.read (fun _ => some Npk) X).toOption := Option.ext fun c => by
  obtain ⟨⟨n, c⟩, rfl⟩ := config.surjective c
  have : (KeyConfig.read (fun _ => some Npk) X).toOption = some (config ⟨n, c⟩) ↔
      KeyConfig.read (fun _ => some Npk) X = .ok (config ⟨n, c⟩) := by
    cases KeyConfig.read _ X <;> simp [Except.toOption]
  rw [this, read_eq_ok, bytes]
  simp only [Option.map_eq_some_iff, Rfc9458.KeyConfig.decode_eq_some, config.apply_eq_iff_eq]
  exact ⟨by rintro ⟨_, rfl, ⟨⟩⟩; exact ⟨rfl, rfl⟩, by rintro ⟨⟨⟩, rfl⟩; exact ⟨_, rfl, rfl⟩⟩

theorem framed (parts h) : framed parts = Rfc9458.prefixed (parts.map (·.1)) h := by
  induction parts with
  | nil => rfl
  | cons x l ih =>
    rw [Rfc9458Second.framed, List.flatMap_cons, ← Rfc9458Second.framed, ih fun y m => h y (.tail _ m),
      ← Rfc9458.encode_eq _ (BitVec.isLt _)]; rfl

theorem frames (X) : frames X = Rfc9458.unprefixed X := Option.ext fun l => by
  rw [frames_eq_some, Rfc9458.unprefixed_eq_some]
  exact ⟨by rintro ⟨l, rfl, rfl⟩; exact ⟨List.forall_mem_map.2 fun x _ => x.2, framed ..⟩,
    fun ⟨h, e⟩ => ⟨l.attachWith _ h, by simp, by rw [e, framed _ (by simpa using h)]; simp⟩⟩

theorem collection (configs h h') : collection configs h = Rfc9458.encodeKeys (configs.map (config.symm ·.1)) h' := by
  have e : (configs.map (config.symm ·.1)).map (·.2.encode) = configs.map (·.1.bytes.toList) := by
    rw [List.map_map]; exact List.map_congr_left fun c _ => (bytes _).symm.trans (by rw [config.apply_symm_apply])
  rw [Rfc9458Second.collection, framed _ (List.forall_mem_map.2 fun c _ => c.2)]
  simp only [Rfc9458.encodeKeys, e, List.map_map, Function.comp_def]

/-- The first text passes over a KEM that is not known. -/
theorem readCollection (known X) : (Rfc9458.decodeKeys known X).map (·.map config) = readCollection known false X := by
  unfold Rfc9458.decodeKeys Rfc9458Second.readCollection
  generalize ef : (fun x : Bytes => (_ : Option (Option (Σ n, Rfc9458.KeyConfig n)))) = f
  have part (x) : (f x).map (·.map config) = match KeyConfig.read known x with
      | .ok c => some (some c) | .error .unknownKEM => some none | .error .malformed => none := by
    subst ef
    by_cases h : 3 ≤ x.length
    · have := field 1 x 0 (by omega)
      simp only [List.drop_zero, Nat.zero_add] at this
      simp only [this, field16 x 1 h, Option.bind_eq_bind, Option.bind_some]
      rcases e : known (word x 1 2 h) with _ | n
      · rw [read_eq_unknownKEM.2 ⟨h, e⟩]; rfl
      · have r := read n x
        have e' : KeyConfig.read known x = KeyConfig.read (fun _ => some n) x := by simp only [KeyConfig.read, h, e, ↓reduceDIte]
        have : KeyConfig.read (fun _ => some n) x ≠ .error .unknownKEM := by simp [read_eq_unknownKEM]
        rw [e']; dsimp only; generalize KeyConfig.read _ x = y, Rfc9458.KeyConfig.decode n x = z at *
        rcases y with (_ | _) | _ <;> cases z <;> first | rfl | cases this rfl | cases r
        rfl
    · rcases x with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> first | rfl | simp at h
  rw [frames]
  rcases Rfc9458.unprefixed X with _ | _ | ⟨x, l⟩ <;> try rfl
  simp only [Option.bind_eq_bind, Option.bind_some, reduceCtorEq, ↓reduceIte, ne_eq, List.map_eq_nil_iff, not_false_eq_true,
    true_and, guard]
  generalize x :: l = l
  induction l with
  | nil => rfl
  | cons x l ih =>
    have := part x
    simp only [List.filterMapM_cons, List.map_cons, List.forall_mem_cons, ite_and]
    generalize KeyConfig.read known x = y, f x = z at *
    rcases y with (_ | _) | _ <;> rcases z with _ | _ | _ <;> cases this
    · rfl
    · exact ih
    · simp only [Option.bind_eq_bind, Option.bind_some, true_or, ↓reduceIte] at ih ⊢
      split at ih <;> rename_i h <;> [rw [if_yes h]; rw [if_no h]] <;> cases e : l.filterMapM f <;>
        simp_all [Except.toOption]

/-! ## 4 HPKE encapsulation -/

abbrev strings (ℓ : Labels) : Strings := ⟨ℓ.request, ℓ.response⟩

theorem labels : strings bhttp = Rfc9458.bhttp ∧ strings (.of "application/dns-message") = Rfc9458.dns := ⟨rfl, rfl⟩

variable {ℓ : Labels}

def suite : Suite ℓ ≃ {C // Rfc9458.Admits C (strings ℓ)} :=
  ⟨fun C => ⟨_, C.fits⟩, fun C => ⟨_, C.2⟩, fun _ => rfl, fun _ => rfl⟩

variable {C : Suite ℓ}

/-- The first text keeps the context, from which the secret is exported. -/
def exchange {ROLE} (r : Retained C.toCiphersuite ROLE) : Exchange C :=
  ⟨r.enc, r.context.Export ℓ.response _ C.exportLengths⟩

theorem header (key_id h₀ h₁ h₂ h₃) : Rfc9458.encode 1 key_id.toNat h₀ ++ Rfc9458.encode 2 C.KEM.kem_id.toNat h₁ ++
    Rfc9458.encode 2 C.KDF.kdf_id.toNat h₂ ++ Rfc9458.encode 2 C.AEAD.aead_id.toNat h₃ = hdr key_id C := by
  rw [← Vector.toList_inj, toList_hdr, Rfc9458.encode_eq (n := 1)]
  simp only [Rfc9458.encode_eq (n := 2), Vector.toList_append]

theorem encapsulateRequest (key_id pkR request random) :
    (Rfc9458.Pseudocode.encapsulateRequest (strings ℓ) C.toCiphersuite key_id pkR request random C.fits).map
      (fun (X, r) => (X, exchange r)) =
    (encapsulateRequest C key_id pkR request random).map fun (X, e) => (X.toList, e) := by
  have i : ℓ.request ++ Rfc9458.encode 1 0 ++ hdr key_id C = info ℓ (hdr key_id C) := List.append_assoc ..
  simp only [Rfc9458.Pseudocode.encapsulateRequest, Rfc9458Second.encapsulateRequest, header, i, Seal, SendExport]
  rcases SetupBaseS _ _ _ _ _ with _ | ⟨enc, s⟩ <;> [rfl; skip]
  simp only [Option.bind_eq_bind, Option.bind_some, ContextS.Seal]
  cases C.AEAD.Seal .. <;> [rfl; skip]
  simp only [Option.bind_some, Context.IncrementSeq]
  split <;> rfl

theorem pkR (c : Rfc9458.KeyConfig C.KEM.Npk) : (config ⟨_, c⟩).pkR C =
    if Rfc9458.Selects C.toCiphersuite c then C.KEM.DeserializePublicKey c.public_key else none := by
  have : symmetricAlgorithm C.KDF.kdf_id C.AEAD.aead_id ∈ (config ⟨_, c⟩).symmetric ↔ ⟨C.KDF.kdf_id, C.AEAD.aead_id⟩ ∈ c.symmetric := by
    rw [← List.mem_map_of_injective algorithms.injective, ← Vector.mem_toList_iff]; rfl
  simp only [KeyConfig.pkR, this, Rfc9458.Selects]
  simp [config, eq_comm]

theorem client (c request random h) :
    (Rfc9458.encapsulateRequest (strings ℓ) C.toCiphersuite c request random h).map (fun (X, r) => (X, exchange r)) =
    (((config ⟨_, c⟩).pkR C).bind (Rfc9458Second.encapsulateRequest C c.key_id · request random)).map
      fun (X, e) => (X.toList, e) := by
  rw [pkR, if_yes h.2, Rfc9458.encapsulateRequest_eq, Option.map_bind, Option.map_bind]
  exact congrArg _ (funext fun _ => encapsulateRequest ..)

private theorem one (X h) : slice X 0 1 h = #v[word X 0 1 h] := by
  rw [← bytesBE_word]; simp [bytesBE, bytesLE, Vector.toList_ofFn, ← Vector.toList_inj]

theorem parse {n} {X : Bytes} (h : 7 + n ≤ X.length) : Rfc9458.parse n X =
    some ⟨word X 0 1, word X 1 2, word X 3 2, word X 5 2, slice X 7 n, X.drop (7 + n)⟩ := by
  have := field 1 X 0 (by omega)
  simp only [List.drop_zero, Nat.zero_add] at this
  simp only [Rfc9458.parse, this, field16 X 1 (by omega), field16 X 3 (by omega), field16 X 5 (by omega), field n X 7 h,
    one, Option.bind_eq_bind, Option.bind_some]; rfl

abbrev row (key_id : Byte) (key : Key (strings ℓ)) (x : Combination (strings ℓ) key.KEM) : Row ℓ :=
  ⟨key_id, ⟨x.suite, x.admits⟩, key.skR⟩

/-- The table of a gateway that has at most one key for each identifier. -/
def rows (keys : Byte → Option (Key (strings ℓ))) : List (Row ℓ) :=
  (List.finRange 256).flatMap fun i => (keys (.ofFin i)).toList.flatMap fun key => key.willing.map (row (.ofFin i) key)

theorem find_rows (keys : Byte → Option (Key (strings ℓ))) (X h) :
    (rows keys).find? (fun r => hdr r.key_id r.suite = slice X 0 7 h) = (keys (word X 0 1)).bind fun key =>
      if word X 1 2 = key.KEM.kem_id then
        (key.willing.find? fun x => x.KDF.kdf_id = word X 3 2 ∧ x.AEAD.aead_id = word X 5 2).map (row (word X 0 1) key)
      else none := by
  have fields (i) (C : Suite ℓ) : hdr i C = slice X 0 7 h ↔ word X 0 1 = i ∧ word X 1 2 = C.KEM.kem_id ∧
      C.KDF.kdf_id = word X 3 2 ∧ C.AEAD.aead_id = word X 5 2 := by
    have : (slice X 0 7 h).toList = slice X 0 1 ++ slice X 1 2 ++ slice X 3 2 ++ slice X 5 2 := by
      simp [show 7 = 1 + (2 + (2 + 2)) from rfl, List.take_add, -Nat.reduceAdd]
    rw [← Vector.toList_inj, toList_hdr, this, eq_comm (a := C.KDF.kdf_id), eq_comm (a := C.AEAD.aead_id), eq_comm,
      word_eq_iff (w := 1), word_eq_iff (w := 2), word_eq_iff (w := 2), word_eq_iff (w := 2)]
    refine ⟨fun e => ?_, fun ⟨a, b, c, d⟩ => by simp only [toList_slice, a, b, c, d]⟩
    obtain ⟨e, d⟩ := List.append_inj' e (by simp only [Vector.length_toList])
    obtain ⟨e, c⟩ := List.append_inj' e (by simp only [Vector.length_toList])
    obtain ⟨a, b⟩ := List.append_inj' e (by simp only [Vector.length_toList])
    exact ⟨a, b, c, d⟩
  have only {α β} {g : α → Option β} {k} {l : List α} (hk : k ∈ l) (h : ∀ i ≠ k, g i = none) : l.findSome? g = g k := by
    refine Option.ext fun b => ⟨fun e => ?_, fun e => ?_⟩
    · obtain ⟨i, -, e⟩ := List.exists_of_findSome?_eq_some e; grind
    · induction l <;> grind
  rw [rows, List.find?_flatMap, only (List.mem_finRange (word X 0 1).toFin)]
  · rcases keys _ with _ | key <;> [rfl; skip]
    simp only [Option.toList_some, List.flatMap_singleton, List.find?_map, Function.comp_def, fields, Option.bind_some]
    split <;> simp [*]
  · simp only [List.find?_eq_none, List.mem_flatMap, List.mem_map, fields]
    rintro i ne _ ⟨_, -, _, -, rfl⟩ e
    exact ne (congrArg BitVec.toFin (of_decide_eq_true e).1).symm

theorem decapsulateRequest (keys X) :
    (Rfc9458.decapsulateRequest (strings ℓ) keys X).map
      (fun ⟨_, x, request, r⟩ => ⟨⟨x.suite, x.admits⟩, request, exchange r⟩) =
    (decapsulateRequest (rows keys) X).toOption := by
  have short {n} (h : ¬7 + n ≤ X.length) : Rfc9458.parse n X = none :=
    Option.eq_none_iff_forall_ne_some.2 fun r e => h (by rw [Rfc9458.parse_eq_some.1 e]; simp; omega)
  unfold Rfc9458.decapsulateRequest Rfc9458Second.decapsulateRequest
  by_cases h : 7 ≤ X.length
  swap
  · simp only [h, ↓reduceDIte]
    split <;> [rw [short (by omega)]; skip] <;> rfl
  have one := one X (by omega)
  have head : X.head? = some (word X 0 1) := by
    rcases X with _ | ⟨a, X⟩ <;> simp at h
    simpa using congrArg (·.toList.head?) one
  have i : ℓ.request ++ [0] ++ [word X 0 1] ++ (bytesBE (word X 1 2)).toList ++ (bytesBE (word X 3 2)).toList ++
      (bytesBE (word X 5 2)).toList = info ℓ (slice X 0 7) := by
    rw [show [word X 0 1] = (slice X 0 1).toList by rw [one]; rfl]
    simp [info, bytesBE_word, show 7 = 1 + (2 + (2 + 2)) from rfl, List.take_add, -Nat.reduceAdd]
  have find {g : List (Row ℓ)} {header} {F : Row ℓ → Except RequestError (Received ℓ)} : (findRow g header >>= F).toOption =
      (g.find? fun r => hdr r.key_id r.suite = header).bind (F · |>.toOption) := by
    unfold findRow; split <;> rename_i e <;> rw [e] <;> [rfl; split <;> rfl]
  simp only [h, ↓reduceDIte, head, find, find_rows, Option.bind_some]
  rcases keys _ with _ | key <;> [rfl; skip]
  by_cases hn : 7 + key.KEM.Nenc ≤ X.length
  · simp only [parse hn, Option.bind_some, i]
    by_cases hk : word X 1 2 = key.KEM.kem_id <;> simp only [hk, ne_eq, not_true, not_false_eq_true, ↓reduceIte] <;> [skip; rfl]
    rcases key.willing.find? _ with _ | x <;> [rfl; skip]
    simp only [Option.map_some, Option.bind_some, hn, ↓reduceDIte, Open, ReceiveExport]
    rcases SetupBaseR _ _ _ _ _ with _ | r <;> [rfl; skip]
    simp only [Option.bind_eq_bind, Option.bind_some, ContextR.Open]
    cases x.AEAD.Open .. <;> [rfl; skip]
    simp only [Option.bind_some, Context.IncrementSeq]
    split_ifs <;> rfl
  · simp only [short hn, Option.bind_some]
    split <;> [skip; rfl]
    cases key.willing.find? _ <;> simp [hn, Except.toOption]

theorem keyed {ROLE α} (r : Retained C.toCiphersuite ROLE) (nonce h) (F : _ → _ → _ → α) : (exchange r).keyed nonce F =
    F (Rfc9458.derive (strings ℓ) r nonce h).1 (Rfc9458.derive (strings ℓ) r nonce h).2 [] := rfl

theorem encapsulate (r : Retained C.toCiphersuite .R) (response random h) :
    Rfc9458.encapsulateResponse (strings ℓ) r response random h = (exchange r).encapsulate response random := by
  simp only [Rfc9458.encapsulateResponse, Exchange.encapsulate, keyed r _ h]
  congr; ext1; cases C.AEAD.Seal .. <;> rfl

theorem decapsulate (r : Retained C.toCiphersuite .S) (X h) :
    Rfc9458.decapsulateResponse (strings ℓ) r X h = (exchange r).decapsulate X := by
  simp only [Rfc9458.decapsulateResponse, Exchange.decapsulate, Rfc9458.field, keyed r _ h]
  split <;> rfl

end Standards.Rfc9458Second.Agree
