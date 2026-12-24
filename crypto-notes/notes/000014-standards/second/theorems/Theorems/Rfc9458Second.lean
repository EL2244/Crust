import Standards.Rfc8554.Lemmas
import Standards.Rfc9458Second
import Theorems.Rfc9180

/-! # RFC 9458, second text: the readers as inverses of the formats, and the readings compared -/
namespace Standards.Rfc9458Second
open Rfc8554 (bytesBE_natOfBytesBE)
open Rfc9180

@[simp] theorem toList_slice (X i w h) : (slice X i w h).toList = (X.drop i).take w := rfl

theorem bytesBE_word (X i w h) : bytesBE (word X i w h) = slice X i w h := bytesBE_natOfBytesBE _

theorem word_eq_iff {X i w h x} : word X i w h = x ↔ (X.drop i).take w = (bytesBE x).toList :=
  ⟨fun e => by rw [← e, bytesBE_word, toList_slice], fun e => by
    rw [word, toList_slice, e, natOfBytesBE_bytesBE, BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩

private theorem take_drop (X : Bytes) (i w : Nat) : (X.drop i).take w ++ X.drop (i + w) = X.drop i := by
  rw [← List.drop_drop, List.take_append_drop]

/-- Fields side by side are encoded one after the other. -/
theorem bytesBE_append {m n} (x : BitVec (8 * m)) (y : BitVec (8 * n)) :
    bytesBE (n := m + n) ((x ++ y).cast (by omega)) = bytesBE x ++ bytesBE y := by
  apply Vector.toList_inj.1; apply bitsOfBytesMsb_inj
  have cast {a b} (e : a = b) (z : BitVec a) : (bitsMsb (z.cast e)).toList = (bitsMsb z).toList := by subst e; rfl
  simp only [Vector.toList_append, bitsOfBytesMsb_append, bitsOfBytesMsb_bytesBE, cast, bitsMsb_append]

/-! ## 3 Key configuration -/

theorem toList_bytes (c : KeyConfig) : c.bytes.toList = (bytesBE (n := 1) c.key_id).toList ++ (bytesBE (n := 2) c.kem_id ++
    (c.publicKey ++ ((bytesBE (n := 2) (.ofNat _ (c.n * 4))).toList ++ (c.symmetric.map (bytesBE (n := 4))).flatten))) := by
  have := bytesBE_append (m := 1) (n := 2) c.key_id c.kem_id
  simp only [KeyConfig.bytes, Vector.toList_append, List.append_assoc, BitVec.ofNatLT_eq_ofNat]
  rw [← List.append_assoc (bytesBE (n := 1) _).toList]; congr 1
  exact (congrArg Vector.toList this).trans Vector.toList_append

/-- A string encodes at most one configuration whose public key has the length that its KEM fixes. -/
theorem read_eq_ok {known X c} : KeyConfig.read known X = .ok c ↔ known c.kem_id = some c.Npk ∧ X = c.bytes := by
  constructor
  · intro e
    unfold KeyConfig.read at e
    split at e <;> [split at e; cases e] <;> [cases e; split at e] <;> [skip; cases e]
    dsimp only at e; split at e <;> cases e
    rename_i n hk _ h
    refine ⟨hk, ?_⟩
    have l : (word X (3 + n) 2).toNat / 4 * 4 = (word X (3 + n) 2).toNat := by omega
    have : X.drop (3 + n + 2) = (Vector.map (bytesBE (n := 4))
        (.ofFn (n := (word X (3 + n) 2).toNat / 4) fun j => word X (3 + n + 2 + 4 * j) 4)).flatten.toList :=
      List.ext_getElem (by simp; omega) fun i _ _ => by simp [bytesBE_word, slice, Nat.add_assoc, Nat.div_add_mod]
    simp only [toList_bytes, l, BitVec.ofNat_toNat, BitVec.setWidth_eq, bytesBE_word, toList_slice, ← this]
    rw [take_drop, take_drop, take_drop X 1 2, take_drop X 0 1, List.drop_zero]
  · rintro ⟨hk, rfl⟩
    have count := c.count
    have w₀ (h) : word c.bytes 0 1 h = c.key_id := word_eq_iff.2 (by simp [toList_bytes])
    have w₁ (h) : word c.bytes 1 2 h = c.kem_id := word_eq_iff.2 (by simp [toList_bytes])
    have w₂ (h) : (word c.bytes (3 + c.Npk) 2 h).toNat = c.n * 4 := by
      rw [word_eq_iff (x := .ofNat _ (c.n * 4)).2 (by
        simp [toList_bytes, show 3 + c.Npk = 1 + (2 + c.Npk) by omega, ← List.drop_drop])]
      exact Nat.mod_eq_of_lt (by omega)
    have ext {a b : KeyConfig} (e₀ : a.key_id = b.key_id) (e₁ : a.kem_id = b.kem_id)
        (e₂ : a.publicKey.toList = b.publicKey) (e₃ : a.symmetric.toList = b.symmetric) : a = b := by
      obtain ⟨_, _, ⟨⟨_⟩, rfl⟩, ⟨⟨_⟩, rfl⟩, _⟩ := a; obtain ⟨_, _, ⟨⟨_⟩, rfl⟩, ⟨⟨_⟩, rfl⟩, _⟩ := b
      cases e₀; cases e₁; cases e₂; cases e₃; rfl
    rw [KeyConfig.read, dif_yes (by simp; omega)]
    simp only [w₁, hk]
    rw [dif_yes (by simp), dif_yes (by simp [w₂]; omega)]
    refine congrArg _ (ext (w₀ _) rfl (by simp [toList_bytes, List.drop_append, List.drop_of_length_le]) ?_)
    refine List.ext_getElem (by simp [w₂]) fun j _ hj => ?_
    simp only [Vector.getElem_toList, Vector.getElem_ofFn]
    refine word_eq_iff.2 (List.ext_getElem (by simp at hj ⊢; omega) fun i hi _ => ?_)
    have : i < 4 := by simp at hi; omega
    simp [KeyConfig.bytes, Nat.add_assoc, show (4 * j + i) / 4 = j by omega,
      show (4 * j + i) % 4 = i by omega]

theorem read_eq_unknownKEM {known X} :
    KeyConfig.read known X = .error .unknownKEM ↔ ∃ h, known (word X 1 2 h) = none := by
  unfold KeyConfig.read; grind

theorem frames_eq_some {X parts} : frames X = some parts ↔ ∃ l, parts = l.map (·.1) ∧ X = framed l := by
  constructor
  · fun_induction frames X generalizing parts with
    | case1 => rintro ⟨⟩; exact ⟨[], rfl, rfl⟩
    | case2 X _ _ n h ih =>
      intro e
      obtain ⟨_, e', rfl⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨l, rfl, e''⟩ := ih e'
      refine ⟨⟨(slice X 2 n).toList, Vector.length_toList.trans_lt (word X 0 2).isLt⟩ :: l, rfl, ?_⟩
      simp only [framed, List.flatMap_cons] at e'' ⊢
      simp only [← e'', Vector.length_toList]
      simp only [n, BitVec.ofNatLT_toNat, bytesBE_word, toList_slice]
      rw [List.append_assoc, take_drop, take_drop X 0 2, List.drop_zero]
    | case3 | case4 => nofun
  · rintro ⟨l, rfl, rfl⟩
    induction l with
    | nil => simp [frames, framed]
    | cons x l ih =>
      have e : framed (x :: l) = (bytesBE (n := 2) (.ofNatLT x.1.length x.2)).toList ++ (x.1 ++ framed l) := by simp [framed]
      have w (h) : word (framed (x :: l)) 0 2 h = .ofNatLT x.1.length x.2 := word_eq_iff.2 (by simp [e])
      have : 2 + x.1.length ≤ (framed (x :: l)).length := by simp [e]
      rw [frames, if_no (by rintro h; simp [h] at this), dif_yes (by omega)]
      simp only [w, BitVec.toNat_ofNatLT, dif_yes this]
      rw [show (framed (x :: l)).drop _ = framed l by simp [e, ← List.drop_drop], ih]
      simp only [toList_slice, w]; simp [e]

theorem readCollection_collection (known strict configs h) (hk : ∀ c ∈ configs, known c.1.kem_id = some c.1.Npk) :
    readCollection known strict (collection configs h) = some (configs.map (·.1)) := by
  have : (configs.map (·.1.bytes.toList)).map (KeyConfig.read known) = configs.map (.ok ·.1) :=
    List.map_map.trans (List.map_congr_left fun c m => read_eq_ok.2 ⟨hk c m, rfl⟩)
  have e : frames (collection configs h) = some (configs.map (·.1.bytes.toList)) :=
    frames_eq_some.2 ⟨_, by rw [List.map_map]; rfl, rfl⟩
  simp only [readCollection, e, Option.bind_eq_bind, Option.bind_some, this, guard]
  rw [if_yes ⟨mt List.map_eq_nil_iff.1 h, List.forall_mem_map.2 fun _ _ => .inl rfl⟩, List.filterMap_map]
  exact congrArg some (congrFun List.filterMap_eq_map _)

/-- What the strict Client accepts, the other accepts alike. -/
theorem readCollection_strict {known X configs} (e : readCollection known true X = some configs) :
    readCollection known false X = some configs := by
  simp only [readCollection, Option.bind_eq_bind, Option.bind_eq_some_iff, guard] at *
  grind

theorem readings_differ : (readCollection (fun _ => none) false [0, 3, 1, 0, 0]).isSome ∧
    (readCollection (fun _ => none) true [0, 3, 1, 0, 0]).isNone := by
  decide +kernel

/-! ## 4 HPKE encapsulation -/

variable {ℓ : Labels} {C : Suite ℓ}

theorem toList_hdr (key_id) (C : Suite ℓ) : (hdr key_id C).toList = (bytesBE (n := 1) key_id).toList ++
    bytesBE (n := 2) C.KEM.kem_id ++ bytesBE (n := 2) C.KDF.kdf_id ++ bytesBE (n := 2) C.AEAD.aead_id := by
  simp only [← Vector.toList_append, ← bytesBE_append]; rfl

/-- Steps 1a and 1b. -/
theorem findRow_eq_error {gateway : List (Row ℓ)} {key_id} :
    (findRow gateway (hdr key_id C) = .error .unknownKey ↔
      ∀ r ∈ gateway, ¬(r.key_id = key_id ∧ r.suite.KEM.kem_id = C.KEM.kem_id)) ∧
    (findRow gateway (hdr key_id C) = .error .unwilling ↔
      (∃ r ∈ gateway, r.key_id = key_id ∧ r.suite.KEM.kem_id = C.KEM.kem_id) ∧
        ∀ r ∈ gateway, hdr r.key_id r.suite ≠ hdr key_id C) := by
  have three (r : Row ℓ) : first 3 (hdr r.key_id r.suite).toList = first 3 (hdr key_id C).toList ↔
      r.key_id = key_id ∧ r.suite.KEM.kem_id = C.KEM.kem_id := by
    have inj {n} {x y : BitVec (8 * n)} : (bytesBE x).toList = (bytesBE y).toList ↔ x = y :=
      ⟨fun e => BitVec.eq_of_toNat_eq (by rw [← natOfBytesBE_bytesBE, e, natOfBytesBE_bytesBE]), (· ▸ rfl)⟩
    simp only [← Vector.toList_inj, toList_first, toList_hdr, List.append_assoc]
    simp only [← List.append_assoc (bytesBE (n := 1) _).toList]
    rw [List.take_left' (by simp), List.take_left' (by simp), ← inj (n := 1), ← inj (n := 2)]
    exact ⟨(List.append_inj · (by simp)), fun e => by rw [e.1, e.2]⟩
  simp only [findRow, three]
  split
  · rename_i r e
    have e' := of_decide_eq_true (List.find?_some e :)
    have m := List.mem_of_find?_eq_some e
    exact ⟨⟨nofun, fun h => (h r m ((three r).1 (by rw [e']))).elim⟩, nofun, fun h => (h.2 r m e').elim⟩
  · rename_i e
    simp only [List.find?_eq_none, decide_eq_true_eq] at e
    split <;> rename_i h
    · exact ⟨⟨nofun, fun h' => h.elim fun r ⟨m, x⟩ => (h' r m x).elim⟩, fun _ => ⟨h, e⟩, fun _ => rfl⟩
    · exact ⟨⟨fun _ r m x => h ⟨r, m, x⟩, fun _ => rfl⟩, nofun, fun h' => (h h'.1).elim⟩

/-- The gateway finds the request, and both ends keep the same values. -/
theorem decapsulate_encapsulateRequest [C.KEM.Correct] [C.AEAD.Correct] {gateway key_id skR pkR request random X e}
    (pk : C.KEM.pk skR = some pkR) (row : findRow gateway (hdr key_id C) = .ok ⟨key_id, C, skR⟩)
    (h : encapsulateRequest C key_id pkR request random = some (X, e)) :
    decapsulateRequest gateway X = .ok ⟨C, request, e⟩ := by
  simp only [encapsulateRequest, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨⟨enc, ct⟩, hs, ⟨enc', secret⟩, he, rfl, rfl⟩ := h
  obtain rfl : enc = enc' := by
    simp only [Seal, SendExport, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs he; grind
  have a := SetupBase_agree (random := random) pk (C.lengths (hdr key_id C))
  simp only [Vector.toList_append, List.append_assoc]
  have s₁ (h) : slice ((hdr key_id C).toList ++ (enc.toList ++ ct)) 0 7 h = hdr key_id C := Vector.toList_inj.1 (by simp)
  have s₂ (h) : slice ((hdr key_id C).toList ++ (enc.toList ++ ct)) 7 _ h = enc := Vector.toList_inj.1 (by simp)
  have s₃ : ((hdr key_id C).toList ++ (enc.toList ++ ct)).drop (7 + C.KEM.Nenc) = ct := by simp [← List.drop_drop]
  simp [decapsulateRequest, s₁, row, bind, Except.bind, s₂, s₃, Open_Seal a hs, ReceiveExport_SendExport a he]

theorem decapsulate_encapsulate [c : C.AEAD.Correct] {e : Exchange C} {response random X}
    (h : e.encapsulate response random = some X) : e.decapsulate X = some response := by
  simp only [Exchange.encapsulate, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨nonce, -, ct, h, rfl⟩ := h
  have : first _ (nonce ++ ct).toList (by simp) = nonce := Vector.toList_inj.1 (by simp)
  rw [Exchange.decapsulate, dif_yes (by simp), this]
  rw [Vector.toList_append, List.drop_left' (by simp)]; exact c.Open_Seal h

end Standards.Rfc9458Second
