import Standards.Rfc8391.Requirements
import Theorems.Rfc8391.Keys
import Theorems.Rfc8391.Numbers

/-! RFC 8391: the formats, and XMSS as XMSS^MT with one layer. -/
namespace Standards.Rfc8391

/-- 2.5: the setters that Algorithms 9, 11 and 13 call give addresses of the three types, and keep the first three
words of the address from which Algorithms 10, 12 and 14 start. -/
theorem Address.types (A : Address) (x y : BitVec 32) :
    ((A.setType 0).setOTSAddress x).IsOTS ∧ ((A.setType 1).setLTreeAddress x).IsLTree ∧
    (((A.setType 2).setTreeHeight x).setTreeIndex y).IsHashTree ∧
    zero.IsSingleTree ∧ (A.IsSingleTree → (A.setType x).IsSingleTree) := by
  simp [IsOTS, IsLTree, IsHashTree, IsSingleTree, setType, setOTSAddress, setLTreeAddress, setTreeHeight,
    setTreeIndex, Address.set, zero]

/-- 4.1.8: a signature is the concatenation of its parts. -/
theorem XMSS.parts_append [P : XMSS] (Sig : XMSS.Signature) :
    let Sig' : ReducedSignature P.h := part Sig (4 + n) ((len + P.h) * n)
    part Sig 0 4 ++ part Sig 4 n ++ (getSig_ots Sig' ++ getAuth Sig').flatten = Sig := by
  ext1 i hi
  simp [getSig_ots, getAuth, Vector.getElem_append, -Vector.append_assoc]
  grind

/-- 4.2.3: the same for XMSS^MT. -/
theorem XMSSMT.parts_append [P : XMSSMT] (Sig : XMSSMT.Signature) : part Sig 0 (ceilDiv P.h 8) ++ getR Sig ++
    (Vector.ofFn fun i : Fin P.d => getXMSSSignature Sig i).flatten.cast XMSSMT.length_reduced = Sig := by
  rw [show Vector.ofFn _ = array ((part Sig (ceilDiv h 8 + n) _).cast length_reduced.symm) by
    ext1; rw [Vector.getElem_ofFn]; rfl, flatten_array]
  ext1 i hi
  simp [getR, Vector.getElem_append, -Vector.append_assoc]
  grind

private theorem find?_attach {α : Type} {l : List α} {f : α → BitVec 32} (hl : (l.map f).Nodup) {a} (ha : a ∈ l) :
    l.attach.find? (f ·.1 = f a) = some ⟨a, ha⟩ := by
  obtain ⟨⟨b, hb⟩, e⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨⟨a, ha⟩, by simp, by simp⟩ :
    (l.attach.find? (f ·.1 = f a)).isSome)
  obtain rfl := List.inj_on_of_nodup_map hl hb ha (by simpa using List.find?_some e)
  exact e

private theorem first_toList {k : ℕ} (X : 𝔹 k) (h) : first k X.toList h = X := by simp [← Vector.toList_inj]

/-- 4.1.10, B.2, B.3: strings are accepted if and only if the key begins with a registered identifier, the lengths
are those of its parameter set and Algorithm 14 accepts. -/
theorem XMSS.verify_iff {registry : List XMSS} (nodup : (registry.map (·.OID)).Nodup) (Sig M PK hM) :
    XMSS.verify registry Sig M PK hM ↔ ∃ P : XMSS, ∃ hP : P ∈ registry, ∃ (Sig' : XMSS.Signature) (PK' : PublicKey),
      Sig = Sig' ∧ PK = PK' ∧ getOID PK' = P.OID ∧ XMSS_verify Sig' M PK' (hM P hP) := by
  constructor
  · intro e
    simp only [XMSS.verify] at e
    repeat' split at e
    any_goals cases e
    rename_i P hP find l
    have all {k} {X : Bytes} {h} (e : X.length = k) : X = (first k X h).toList := by simp [← e]
    refine ⟨P, hP, _, _, all (by omega), all (by omega), ?_, e⟩
    simpa only [← all (X := PK) (k := 4 + n + n) (by omega), decide_eq_true_eq, @eq_comm _ P.OID] using List.find?_some find
  · rintro ⟨P, hP, Sig, PK, rfl, rfl, e, v⟩
    simp [XMSS.verify, e, find?_attach nodup hP, first_toList, v, show ¬4 + n + n < 4 by omega]

/-- 4.2.5, C.2, C.3: the same with Algorithm 17. -/
theorem XMSSMT.verify_iff {registry : List XMSSMT} (nodup : (registry.map (·.OID)).Nodup) (Sig M PK hM) :
    XMSSMT.verify registry Sig M PK hM ↔ ∃ P : XMSSMT, ∃ hP : P ∈ registry, ∃ (Sig' : XMSSMT.Signature) (PK' : PublicKey),
      Sig = Sig' ∧ PK = PK' ∧ getOID PK' = P.OID ∧ XMSSMT_verify Sig' M PK' (hM P hP) := by
  constructor
  · intro e
    simp only [XMSSMT.verify] at e
    repeat' split at e
    any_goals cases e
    rename_i P hP find l
    have all {k} {X : Bytes} {h} (e : X.length = k) : X = (first k X h).toList := by simp [← e]
    refine ⟨P, hP, _, _, all (by omega), all (by omega), ?_, e⟩
    simpa only [← all (X := PK) (k := 4 + n + n) (by omega), decide_eq_true_eq, @eq_comm _ P.OID] using List.find?_some find
  · rintro ⟨P, hP, Sig, PK, rfl, rfl, e, v⟩
    simp [XMSSMT.verify, e, find?_attach nodup hP, first_toList, v, show ¬4 + n + n < 4 by omega]

/-- B.2: the verifier that asks less of `M` is defined wherever the other is, and agrees with it. -/
theorem XMSS.verifySelected_eq (registry : List XMSS) (Sig M PK hM) :
    ∃ hM', XMSS.verifySelected registry Sig M PK hM' = XMSS.verify registry Sig M PK hM := by
  have mem : ∀ P ∈ XMSS.select registry PK, P ∈ registry := fun P e => by
    unfold XMSS.select at e; split at e
    · cases e
    · exact List.mem_of_find?_eq_some e
  refine ⟨fun P e => hM P (mem P e), ?_⟩
  unfold XMSS.verifySelected XMSS.verify
  by_cases l : PK.length < 4
  · have : XMSS.select registry PK = none := by simp [XMSS.select, l]
    split <;> simp_all
  · have e : XMSS.select registry PK =
        (registry.attach.find? (·.1.OID = getOID PK (by omega))).map (·.1) := by
      simp only [XMSS.select, l, ↓reduceDIte]
      conv_lhs => rw [← List.attach_map_subtype_val registry, List.find?_map]
      rfl
    simp only [l, ↓reduceDIte]
    split <;> rename_i h <;> rw [e] at h
    · simp only [Option.map_eq_none_iff] at h
      simp only [h]; rfl
    · obtain ⟨⟨Q, hQ⟩, f, rfl⟩ := Option.map_eq_some_iff.1 h
      simp only [f]; split <;> rfl

/-- C.2: the verifier that asks less of `M` is defined wherever the other is, and agrees with it. -/
theorem XMSSMT.verifySelected_eq (registry : List XMSSMT) (Sig M PK hM) :
    ∃ hM', XMSSMT.verifySelected registry Sig M PK hM' = XMSSMT.verify registry Sig M PK hM := by
  have mem : ∀ P ∈ XMSSMT.select registry PK, P ∈ registry := fun P e => by
    unfold XMSSMT.select at e; split at e
    · cases e
    · exact List.mem_of_find?_eq_some e
  refine ⟨fun P e => hM P (mem P e), ?_⟩
  unfold XMSSMT.verifySelected XMSSMT.verify
  by_cases l : PK.length < 4
  · have : XMSSMT.select registry PK = none := by simp [XMSSMT.select, l]
    split <;> simp_all
  · have e : XMSSMT.select registry PK =
        (registry.attach.find? (·.1.OID = getOID PK (by omega))).map (·.1) := by
      simp only [XMSSMT.select, l, ↓reduceDIte]
      conv_lhs => rw [← List.attach_map_subtype_val registry, List.find?_map]
      rfl
    simp only [l, ↓reduceDIte]
    split <;> rename_i h <;> rw [e] at h
    · simp only [Option.map_eq_none_iff] at h
      simp only [h]; rfl
    · obtain ⟨⟨Q, hQ⟩, f, rfl⟩ := Option.map_eq_some_iff.1 h
      simp only [f]; split <;> rfl

/-- 8: the registries meet the hypotheses above, and the identifier 0 is reserved. -/
theorem registries {ℓ : ℕ} (hℓ : 128 + ℓ < 2 ^ 61) :
    ((XMSS.registry.map (·.OID)).Nodup ∧ ∀ P ∈ XMSS.registry, P.fits ℓ ∧ P.OID ≠ 0) ∧
    (XMSSMT.registry.map (·.OID)).Nodup ∧ ∀ P ∈ XMSSMT.registry, P.fits ℓ ∧ P.OID ≠ 0 := by
  have fit : ∀ P ∈ [SHA2_256, SHA2_512, SHAKE_256, SHAKE_512], P.fits ℓ := by simp [fits]; omega
  refine ⟨⟨by decide, fun P hP => ⟨fit _ ?_, by revert P; decide⟩⟩, by decide,
    fun P hP => ⟨fit _ ?_, by revert P; decide⟩⟩
  · have := families.1 ▸ List.mem_map_of_mem (f := @XMSS.toFunctions) hP; grind
  · have := families.2.1 ▸ List.mem_map_of_mem (f := @XMSSMT.toFunctions) hP; grind

section
variable [P : XMSSMT] (hd : P.d = 1)

/-- The XMSS parameter set of the trees. -/
abbrev XMSSMT.single (P : XMSSMT) : XMSS := {P with h := P.h / P.d, height := Height.le}

include hd

private theorem place_top : (Address.zero.setLayerAddress (.ofNat 32 (P.d - 1))).setTreeAddress 0 = .zero := by
  rw [hd]; exact Address.bytes_injective (by decide +kernel)

/-- 5.4.1: with one layer, XMSS^MT has the public key of XMSS. -/
theorem one_layer_keyGen (SK_PRF SEED wots_sk) : (XMSSMT_keyGen.delayed SK_PRF SEED fun _ _ => wots_sk).2 =
    (@XMSS_keyGen.delayed P.single wots_sk SK_PRF SEED).2 := by
  simp only [XMSSMT_keyGen.delayed, XMSSMT_keyGen.root, XMSS_keyGen.delayed, BitVec.ofNatLT_eq_ofNat, place_top hd]
  rfl

/-- 5.4.1: the signatures differ only in the number of bytes of the index. -/
theorem one_layer_sign (M : Bytes) (SK : PrivateKey (P.h / P.d)) (hM hi hi') :
    let SK_MT : XMSSMT.PrivateKey := {SK with xmss_sk _ _ := SK.wots_sk}
    (XMSSMT_sign M SK_MT hM hi).2.toList.drop (ceilDiv P.h 8) =
      (@XMSS_sign P.single M SK hM hi').2.toList.drop 4 := by
  intro SK_MT
  have := two_pow_n
  have : 2 ^ P.h ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) P.layers.2.1
  have : 2 ^ P.h ≤ 2 ^ (8 * ceilDiv P.h 8) := Nat.pow_le_pow_right (by omega) (by unfold ceilDiv; omega)
  obtain ⟨idx, Sig, (e : _ = SK.idx), all⟩ := XMSSMT.sign_eq M SK_MT hM hi
  replace hi : SK.idx < _ := hi
  obtain ⟨s, all⟩ := all (show SK.idx < _ by omega) (show SK.idx < _ by omega) (by omega) (show SK.idx < _ by omega)
  have one : Sig.flatten.toList = (Sig[0]).toList := List.ext_getElem (by simp [hd]) fun i _ h => by
    simp at h; simp [Vector.getElem_flatten, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
  have tree : XMSSMT.tree idx 0 = 0 := BitVec.eq_of_toNat_eq
    (by simpa [hd] using XMSSMT.tree_lt (j := 0) (e ▸ hi) (by omega))
  have leaf : XMSSMT.leaf idx 0 = ⟨SK.idx, hi'⟩ := by
    ext; simp only [XMSSMT.leaf, leastSignificant, val_mod, Nat.zero_mul, BitVec.ushiftRight_zero, e]
    norm_cast; exact Nat.mod_eq_of_lt hi'
  have place : XMSSMT.place idx 0 = .zero := by
    rw [XMSSMT.place, tree]; exact Address.bytes_injective (by decide +kernel)
  have auth : buildAuth (XMSSMT.key SK_MT idx 0 (by omega)) ⟨_, hi'⟩ .zero =
      buildAuth {SK with idx := SK.idx + 1} ⟨_, hi'⟩ .zero := Vector.ext fun j hj => by
    rw [getElem_buildAuth, getElem_buildAuth]; exact Node_key (by rfl) (by rfl) ..
  simp only [s, XMSS_sign, Vector.toList_append, List.append_assoc, Vector.toList_cast, one,
    all, leaf, place, treeSig, auth]
  simp [XMSSMT.signed, XMSSMT.key, SK_MT]

/-- 5.4.1: verification gives the same answer for an index below `2 ^ h`. -/
theorem one_layer_verify {idx} (hi : idx < 2 ^ P.h) (r : 𝔹 n) (Sig : Vector (ReducedSignature (P.h / P.d)) P.d)
    (M PK hM h₁ h₂) : XMSSMT_verify (toByte idx _ h₁ ++ r ++ Sig.flatten.cast XMSSMT.length_reduced) M PK hM =
      @XMSS_verify P.single (toByte idx 4 h₂ ++ r ++ Sig[0]) M PK hM := by
  have lt : idx < 2 ^ 64 := by omega
  have none : between 1 (P.d - 1) = [] := by simp [between, hd]
  have tree : mostSignificant (P.h - P.h / P.d) P.h (.ofNatLT idx lt) = 0 := by
    simp [mostSignificant, hd, ← BitVec.toNat_inj, Nat.shiftRight_eq_div_pow, hi]
  have leaf : (leastSignificant (P.h / P.d) (.ofNatLT idx lt)).val = idx := by
    rw [leastSignificant, val_mod, hd, Nat.div_one]; norm_cast; exact Nat.mod_eq_of_lt hi
  have place : (Address.zero.setLayerAddress 0).setTreeAddress 0 = .zero := Address.bytes_injective (by decide +kernel)
  simp only [XMSSMT_verify, XMSS_verify, XMSSMT.parts_signature lt, part_three, none, tree, leaf, place, toInt_toByte,
    List.forIn_nil, pure_bind, Id.run_pure, BitVec.toNat_ofNatLT]
  erw [part_second (Y := Sig[0])]

end
end Standards.Rfc8391
