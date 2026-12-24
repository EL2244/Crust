import Theorems.Rfc9846Second.Agree

/-! The two texts of RFC 9846 agree on groups, key shares and shared secrets. -/
namespace Standards.Rfc9846Second.Agree
open Rfc9846 hiding Group width

/-- `G` computes what `F` computes, for the keys of `F` whose public part belongs to the secret. -/
structure Same (G : Group) (F : Rfc9846.Group) (secret : F.Key → G.Secret) (Valid : F.Key → Prop) : Prop where
  shareLength : G.shareLength = F.shareLength
  secretLength : G.secretLength = F.secretLength
  share : ∀ k, Valid k → (G.share (secret k)).map (·.toList) = some (F.key_exchange k).toList
  agree : ∀ k Y Y', Y.toList = Y'.toList →
    (G.agree (secret k) Y).map (·.toList) = (F.sharedSecret k Y').map (·.toList)

theorem Same.receive {G F secret Valid} (h : Same G F secret Valid) (k Y) :
    (G.receive (secret k) Y).toOption.map (·.toList) = (F.receive k Y).map (·.toList) := by
  have := h.shareLength
  unfold Group.receive Rfc9846.Group.receive
  split
  · rw [dif_yes (this ▸ ‹_›), ← h.agree k (first _ Y) _ (by simp [this])]
    cases G.agree .. <;> rfl
  · rw [dif_no (this ▸ ‹_›)]; rfl

open Sp80056a

theorem integerToByteString (C n h) : integerToByteString C n h = digits n C := by
  have (i J : ℕ) : value (integerToByteString.for i J) = J % 256 ^ i := by
    induction i generalizing J with
    | zero => simp [integerToByteString.for, Nat.mod_one]
    | succ i ih =>
      rw [integerToByteString.for, Vector.toList_push, value_append, ih, pow_succ', Nat.mod_mul]
      simp; omega
  exact Vector.toList_inj.1 (value_injective (by simp) ((this ..).trans (value_digits ..).symm))

theorem finiteField (v) (D : FFC) (g) (hg : D.g = .ofNat D.p g) (h : Rfc9846Second.width D.p = byteLength D.p) :
    Same (finiteField D.p g true) (ffdhe v D) (·.val) fun _ => True where
  shareLength := h
  secretLength := h
  share k _ := by
    simp only [FFC.byteString, integerToByteString, hg]
    rw [← h]; rfl
  agree k (Y : Vector Byte (Rfc9846Second.width D.p)) Y' e := by
    have := Nat.mod_lt (value Y ^ k.val) (NeZero.pos D.p)
    refine (congrArg _ (finiteField_agree ..)).trans ?_
    simp only [FFC.DH, FFC.byteString, integerToByteString, Rfc7919.validate, ← value_eq, show value Y' = value Y from
      congrArg value e.symm, GF.val_pow,
      GF.val_ofNat, ← Nat.pow_mod, decide_eq_true_eq]
    split_ifs <;> first | rfl | (rw [← h]; rfl) | (exfalso; simp at *; omega)

theorem nist (v) (E : NistCurve) :
    Same E.group (ecdhe v E.domain) (·.d) fun k => E.domain.mul k.d E.domain.G = some k.Q := by
  have n : E.coordinateLength = byteLength E.field.q := by cases E <;> decide +kernel
  have bytes (a : E.field) : (fieldElementToByteString a).toList = digits E.coordinateLength (Fq.val a) := by
    rw [n]; cases E <;> simp only [fieldElementToByteString, NistCurve.field, integerToByteString] <;> rfl
  have represent (Q) : (E.represent Q).toList = UncompressedPointRepresentation Q := by
    have := E.represent_eq Q
    simp [Ty.write, E.val_lt] at this
    simp only [← this, UncompressedPointRepresentation, Vector.toList_append, bytes, List.append_assoc]; rfl
  refine ⟨by simp only [NistCurve.group, n, coordinate_length]; omega, n, fun k valid => ?_,
    fun k (Y : Vector Byte (1 + 2 * E.coordinateLength)) Y' e => ?_⟩
  · simp only [NistCurve.group, valid]
    exact congrArg some (represent _)
  · have : E.point Y = validatePoint E.domain Y' := by
      ext ⟨x, y⟩
      have whole : Y'.toList = Y'[0] :: first (coordinate_length E.field) (Y'.toList.drop 1) ++
          first (coordinate_length E.field) (Y'.toList.drop (1 + coordinate_length E.field)) := by
        rw [toList_first, toList_first, ← List.drop_drop, List.take_of_length_le (l := List.drop _ (List.drop ..))
          (by simp; omega), List.cons_append, List.take_append_drop, ← Vector.getElem_toList (by simp), List.getElem_cons_drop,
          List.drop_zero]
      rw [E.point_eq_some, ← Vector.toList_inj, represent, show Vector.toList Y = _ from e, whole, validatePoint]
      simp only [UncompressedPointRepresentation, Vector.toList_append, bytes]
      generalize first _ (Y'.toList.drop 1) _ = a; generalize first _ (Y'.toList.drop (1 + _)) _ = b
      have parts : a.toList ++ b.toList = (digits E.coordinateLength (Fq.val x)).toList ++
          (digits E.coordinateLength (Fq.val y)).toList ↔ value a = Fq.val x ∧ value b = Fq.val y := by
        refine ⟨fun h => ?_, fun h => by rw [← h.1, ← h.2, n, digits_value, digits_value]⟩
        simpa [eq_digits_iff (E.val_lt _), n] using List.append_inj h (by simp [n])
      simp [ECC.partialValidation, Option.bind_eq_some_iff, Fq.ofNat?_eq_some, guard, ← value_eq, parts, and_assoc]
    simp only [NistCurve.group, this, ECC.CDH, Option.map_bind, Option.bind_eq_bind, Function.comp_def]
    exact Option.bind_congr fun _ _ => Option.bind_congr fun _ _ => congrArg some (bytes _).symm

theorem montgomery {n} (v) (X : Vector Byte n → Vector Byte n → Vector Byte n) (u base) (h : base = (digits n u).reverse) :
    Same (montgomery X u) ⟨v, _, n, n, (X · base), fun k K => if Rfc7748.isAllZero (X k K) then none else X k K⟩ id
      fun _ => True := by
  have zero (K : Bytes) : Rfc7748.isAllZero K ↔ value K = 0 := by
    have (a : Byte) : K.foldl (· ||| ·) a = 0 ↔ a = 0 ∧ ∀ b ∈ K, b = 0 := by
      induction K generalizing a <;> simp_all [and_assoc]
    simpa [Rfc7748.isAllZero, value_eq_zero] using this 0
  refine ⟨rfl, rfl, fun _ _ => h ▸ rfl, fun k K K' e => ?_⟩
  cases Vector.toList_inj.1 e
  simp only [Rfc9846Second.montgomery, zero, Option.filter]
  split_ifs <;> simp_all

/-- The groups on elliptic curves, by their code points. -/
theorem curves (c) :
    (group c secp256r1.value.toNat = some NistCurve.secp256r1.group ∧ secp256r1 = ecdhe 0x17 NistCurve.secp256r1.domain) ∧
    (group c secp384r1.value.toNat = some NistCurve.secp384r1.group ∧ secp384r1 = ecdhe 0x18 NistCurve.secp384r1.domain) ∧
    (group c secp521r1.value.toNat = some NistCurve.secp521r1.group ∧ secp521r1 = ecdhe 0x19 NistCurve.secp521r1.domain) ∧
    group c x25519.value.toNat = some (Rfc9846Second.montgomery Rfc7748.X25519 9) ∧
    group c x448.value.toNat = some (Rfc9846Second.montgomery Rfc7748.X448 5) :=
  by refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, rfl, rfl⟩ <;> dsimp only [NistCurve.domain, NistCurve.field]

theorem x25519 : Same (Rfc9846Second.montgomery Rfc7748.X25519 9) x25519 id fun _ => True :=
  montgomery _ _ _ Rfc7748.base25519 (by decide +kernel)

theorem x448 : Same (Rfc9846Second.montgomery Rfc7748.X448 5) x448 id fun _ => True :=
  montgomery _ _ _ Rfc7748.base448 (by decide +kernel)

/-- The first text has `ffdhe G.value (parameters G h)` for each of these groups. -/
theorem ffdhe : ∀ G ∈ Rfc7919.groups, ∀ v h, have := (parameters G h).nonzero
    (∀ c, group c G.value = some (Rfc9846Second.finiteField (parameters G h).p G.g c)) ∧
    Same (Rfc9846Second.finiteField (parameters G h).p G.g true) (ffdhe v (parameters G h)) (·.val) fun _ => True := by
  have named : ∀ G ∈ Rfc7919.groups, Rfc9846Second.width G.p.toNat = byteLength G.p.toNat := by decide +kernel
  refine fun G m v h => ⟨fun c => ?_, finiteField v _ _ rfl (named G m)⟩
  have : Rfc7919.named G.value = some G ∧ 256 ≤ G.value := by
    simp only [Rfc7919.groups, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, by decide⟩
  unfold group
  split
  iterate 5 omega
  simp only [this, Option.elim, h.1, ↓reduceDIte]; rfl

theorem group_isSome (c code) : (group c code).isSome ↔ code ∈ [secp256r1, secp384r1, secp521r1, Rfc9846.x25519,
    Rfc9846.x448, ffdhe2048, ffdhe3072, ffdhe4096, ffdhe6144, ffdhe8192].map (·.value.toNat) := by
  have : ∀ G ∈ Rfc7919.groups, G.p.toNat ≠ 0 := by decide +kernel
  have named : ((Rfc7919.named code).elim none fun G => if h : G.p.toNat = 0 then none else
      have : NeZero G.p.toNat := ⟨h⟩; some (Rfc9846Second.finiteField G.p.toNat G.g c)).isSome ↔
      code ∈ Rfc7919.groups.map (·.value) := by
    cases e : Rfc7919.named code with
    | none => simpa [Rfc7919.named] using e
    | some G => simpa [this G (List.mem_of_find?_eq_some e)] using ⟨G, List.mem_of_find?_eq_some e, by simpa using List.find?_some e⟩
  unfold group
  split
  iterate 5 exact iff_of_true rfl (by decide)
  refine named.trans ?_
  change _ ∈ [256, 257, 258, 259, 260] ↔ _ ∈ [23, 24, 25, 29, 30, 256, 257, 258, 259, 260]
  grind

end Standards.Rfc9846Second.Agree
