import Standards.X690.Lemmas

/-! What the clauses of X.690 assert of each part of an encoding. Most of them determine that part. -/
namespace Standards.X690

/-! ## Order of octet strings -/

/-- 6.3, items a and b. -/
theorem greater_iff (S₁ S₂ : Bytes) : greater S₁ S₂ ↔ (∃ x X, S₁ = S₂ ++ x :: X) ∨
    ∃ P x X y Y, S₁ = P ++ x :: X ∧ S₂ = P ++ y :: Y ∧ x.toNat > y.toNat := by
  constructor
  · fun_induction greater S₁ S₂ <;> intro h
    · cases h
    · exact .inl ⟨_, _, rfl⟩
    · rename_i ih
      rcases ih h with ⟨y, Y, rfl⟩ | ⟨P, y, Y, z, Z, rfl, rfl, gt⟩
      · exact .inl ⟨y, Y, rfl⟩
      · exact .inr ⟨_ :: P, y, Y, z, Z, rfl, rfl, gt⟩
    · exact .inr ⟨[], _, _, _, _, rfl, rfl, by simpa [BitVec.lt_def] using h⟩
  · rintro (⟨x, X, rfl⟩ | ⟨P, x, X, y, Y, rfl, rfl, h⟩)
    · induction S₂ <;> simp [greater, *]
    · induction P <;> simp [greater, BitVec.lt_def, *]; left; rintro rfl; omega

/-! ## Identifier octets -/

/-- 8.1.2.2 and 8.1.2.5: two bits for the class, one bit that is set for constructed encodings, and the number. -/
theorem Value.identifier_eq (v : Value) : v.identifier = match v with
    | boolean _ => 0b00#2 ++ 0#1 ++ 1#5
    | integer _ => 0b00#2 ++ 0#1 ++ 2#5
    | bitString _ => 0b00#2 ++ 0#1 ++ 3#5
    | octetString _ => 0b00#2 ++ 0#1 ++ 4#5
    | null => 0b00#2 ++ 0#1 ++ 5#5
    | oid _ => 0b00#2 ++ 0#1 ++ 6#5
    | sequence _ => 0b00#2 ++ 1#1 ++ 16#5
    | set _ => 0b00#2 ++ 1#1 ++ 17#5
    | string x _ => 0b00#2 ++ 0#1 ++ BitVec.ofNatLT (w := 5) x (by omega)
    | primitive n _ => 0b10#2 ++ 0#1 ++ BitVec.ofNatLT (w := 5) n (by omega)
    | constructed n _ => 0b10#2 ++ 1#1 ++ BitVec.ofNatLT (w := 5) n (by omega) := by
  cases v <;> simp only [identifier]
  case string x _ => obtain ⟨x, -⟩ := x; decide +revert
  all_goals decide +revert

/-! ## Length octets -/

theorem length_unsigned_le (n k : Nat) : (unsigned n).length ≤ k ↔ 0 < k ∧ n < 256 ^ k := by
  fun_induction unsigned n generalizing k with
  | case1 n h => cases k <;> simp [Nat.pow_succ]; have := Nat.pow_pos (n := ‹Nat›) (show 0 < 256 by omega); omega
  | case2 n h ih => cases k <;> simp [Nat.pow_succ, ih]; rename_i k; cases k <;> simp <;> omega

/-- Any other octets for the number are longer. -/
theorem eq_unsigned {X : Bytes} (h : X.length ≤ (unsigned (natOfBytesBE X)).length) (h0 : X ≠ []) :
    unsigned (natOfBytesBE X) = X := by
  induction X using concat_induction with
  | nil => contradiction
  | concat X b ih =>
    have := b.isLt
    rw [unsigned, natOfBytesBE_concat] at h ⊢
    split at h <;> rename_i small <;> simp [small] at h ⊢
    · simp [h, natOfBytesBE, natOfBytesLE]
    · have e : (256 * natOfBytesBE X + b.toNat) / 256 = natOfBytesBE X := by omega
      rw [e] at h ⊢
      exact ⟨ih h (by rintro rfl; simp [natOfBytesBE, natOfBytesLE] at small; omega), by bv_omega⟩

/-- 8.1.3.4 and 8.1.3.5: the two definite forms of length octets. -/
inductive IsLength : Bytes → Nat → Prop
  | short (b : Byte) : b.msb = false → IsLength [b] (b.setWidth 7).toNat
  | long (b : Byte) (X : Bytes) :
    b.msb → (b.setWidth 7).toNat = X.length → X ≠ [] → b ≠ 0xff → IsLength (b :: X) (natOfBytesBE X)

/-- 10.1. -/
theorem lengthOctets_eq_some {L : Nat} {X : Bytes} :
    lengthOctets L = some X ↔ IsLength X L ∧ ∀ Y, IsLength Y L → X.length ≤ Y.length := by
  have short {L : Nat} (h : L ≤ 127) : IsLength [.ofNat 8 L] L := by
    simpa [show L % 128 = L by omega] using IsLength.short (.ofNat 8 L) (by simp [BitVec.msb_eq_decide]; omega)
  have sound {L X} (h : lengthOctets L = some X) : IsLength X L ∧ ∀ Y, IsLength Y L → X.length ≤ Y.length := by
    revert h
    fun_cases lengthOctets L <;> rintro ⟨⟩
    · exact ⟨short ‹_›, by rintro _ ⟨⟩ <;> simp⟩
    · have := (length_unsigned_le L 0).1
      refine ⟨?_, ?_⟩
      · have := IsLength.long (0x80 + .ofNat 8 (unsigned L).length) (unsigned L)
          (by simp [BitVec.msb_eq_decide]; omega) (by simp; omega) (by intro h; simp [h] at this) (by bv_omega)
        rwa [natOfBytesBE_unsigned] at this
      · rintro _ ⟨⟩
        · simp at *; omega
        · simpa [length_unsigned_le, natOfBytesBE_lt, List.length_pos_iff]
  refine ⟨sound, fun ⟨h, least⟩ => ?_⟩
  cases h with
  | short b hb => simp [lengthOctets, BitVec.msb_eq_decide] at *; rw [if_yes (by omega)]; congr; bv_omega
  | long b X hb hX h0 hff =>
    have big : ¬natOfBytesBE X ≤ 127 := fun h => by
      have := least _ (short h); have := List.length_pos_iff.2 h0; grind
    have fits : (unsigned (natOfBytesBE X)).length ≤ X.length := by
      simpa [length_unsigned_le, natOfBytesBE_lt, List.length_pos_iff]
    have : X.length ≤ 126 ∧ 0x80 + .ofNat 8 X.length = b := by simp [BitVec.msb_eq_decide] at *; bv_omega
    have e := if_no big _ _ ▸ if_yes (Nat.le_trans fits this.1) _ _ ▸ lengthOctets.eq_1 (natOfBytesBE X)
    rw [e, eq_unsigned (by simpa using least _ (sound e).1) h0, this.2]

theorem lengthOctets_isSome (L : Nat) : (lengthOctets L).isSome ↔ L < 256 ^ 126 := by
  fun_cases lengthOctets L <;> simp_all [length_unsigned_le]; omega

/-! ## Contents octets -/

/-- The note to 8.3.3. -/
theorem signed_cons (a : Byte) (C : Bytes) : signed (a :: C) =
    natOfBitsMsb (bitsOfBytesMsb (a :: C)).tail - if a.msb then 2 ^ (8 * C.length + 7) else 0 := by
  induction C using concat_induction with
  | nil => rw [signed_single]; decide +revert +kernel
  | concat C b ih =>
    rw [← List.cons_append, signed_concat (by simp), ih, bitsOfBytesMsb_append,
      List.tail_append_of_ne_nil (by simp [← List.length_pos_iff])]
    simp [natOfBitsMsb, natOfBitsLsb_append, bitsOfBytesMsb, bitsMsb, natOfBitsLsb_bitsLsb, Nat.mul_add, Int.pow_add]
    split <;> omega

/-- 8.3.2. -/
def FirstNineBitsDiffer (C : Bytes) : Prop :=
  ∀ a b rest, C = a :: b :: rest → ¬(a = 0xff ∧ b.msb = true) ∧ ¬(a = 0 ∧ b.msb = false)

/-- 8.3.1 to 8.3.3 hold of these octets only. -/
theorem twosComplement_eq_iff {i : Int} {C : Bytes} :
    twosComplement i = C ↔ C ≠ [] ∧ FirstNineBitsDiffer C ∧ signed C = i := by
  constructor
  · rintro rfl
    fun_induction twosComplement i with
    | case1 i h => simp [FirstNineBitsDiffer, signed_single, Int.bmod]; omega
    | case2 i h ih =>
      obtain ⟨h0, h1, h2⟩ := ih
      refine ⟨by simp, ?_, by simp [signed_concat h0, h2]; omega⟩
      match e : twosComplement (i / 256) with
      | [] => contradiction
      | [a] =>
        rw [e, signed_single] at h2
        rintro _ _ _ ⟨⟩
        simp [BitVec.msb_eq_decide]; constructor <;> rintro rfl <;> simp at h2 <;> omega
      | a :: b :: rest => rintro _ _ _ ⟨⟩; exact h1 _ _ _ e
  · rintro ⟨h0, h1, rfl⟩
    induction C using concat_induction with
    | nil => contradiction
    | concat C b ih =>
      have := b.isLt
      by_cases h : C = []
      · have := b.toInt_lt; have := b.le_toInt
        rw [h, List.nil_append, signed_single, twosComplement, if_yes (by omega), BitVec.ofInt_toInt]
      have ih := ih h fun _ _ _ e => h1 _ _ _ (by rw [e]; rfl)
      have e : (256 * signed C + b.toNat) / 256 = signed C := by omega
      rw [signed_concat h, twosComplement, if_no, e, ih]
      · congr; apply BitVec.eq_of_toNat_eq; simp; omega
      rcases C with _ | ⟨a, _ | _⟩
      · contradiction
      · have := h1 _ _ _ rfl
        simp [signed_single, BitVec.msb_eq_decide, ← BitVec.toInt_inj] at this ⊢; omega
      · rw [twosComplement] at ih
        split at ih
        · simp at ih
        · omega

/-- The note to 8.3.2: no fewer octets have the value. -/
theorem length_twosComplement_le {C : Bytes} (h : C ≠ []) : (twosComplement (signed C)).length ≤ C.length := by
  induction C using concat_induction with
  | nil => contradiction
  | concat C b ih =>
    rw [twosComplement]
    split
    · simp
    · have : C ≠ [] := by
        rintro rfl; have := b.toInt_lt; have := b.le_toInt; rw [List.nil_append, signed_single] at *; omega
      have e : signed (C ++ [b]) / 256 = signed C := by rw [signed_concat this]; omega
      simp [e, ih this]

/-- 8.6.2 and 11.2.1 hold of these octets only. -/
theorem bitStringContents_eq_iff {x : Bits} {C : Bytes} : bitStringContents x = C ↔ ∃ unused rest,
    C = unused :: rest ∧ unused.toNat ≤ 7 ∧ bitsOfBytesMsb rest = x ++ List.replicate unused.toNat false := by
  refine ⟨fun h => h ▸ bitStringContents_spec x, ?_⟩
  obtain ⟨u, X, e, hu, hX⟩ := bitStringContents_spec x
  rintro ⟨w, Y, rfl, hw, hY⟩
  have := congrArg List.length hX
  have := congrArg List.length hY
  obtain rfl : u = w := by simp at *; bv_omega
  rw [e, bitsOfBytesMsb_inj (hX.trans hY.symm)]

/-- 8.6.2.3. -/
theorem bitStringContents_nil : bitStringContents [] = [0] := by decide +kernel

/-- 8.9.2 and 8.10.3: the complete encodings of the components, in order. -/
theorem encodeAll_eq_some {l : List Value} {C : Bytes} :
    encodeAll l = some C ↔ ∃ X : List Bytes, l.map Value.encode = X.map some ∧ C = X.flatten := by
  induction l generalizing C with
  | nil => simp [encodeAll]
  | cons v l ih =>
    simp only [encodeAll_cons, bind, pure, Option.bind_eq_some_iff, Option.some.injEq, ih]
    constructor
    · rintro ⟨A, hA, _, ⟨X, hX, rfl⟩, rfl⟩; exact ⟨A :: X, by simp [*], rfl⟩
    · rintro ⟨_ | ⟨A, X⟩, h, rfl⟩ <;> simp at h
      exact ⟨A, h.1, _, ⟨X, h.2, rfl⟩, rfl⟩

/-- The number that bits 7 to 1 of the octets form. -/
abbrev groups (S : Bytes) : Nat := natOfBitsMsb (S.flatMap fun b => bitsMsb (b.setWidth 7))

private theorem groups_concat (S : Bytes) (b : Byte) : groups (S ++ [b]) = 128 * groups S + b.toNat % 128 := by
  simp [groups, natOfBitsMsb, natOfBitsLsb_append, bitsMsb, natOfBitsLsb_bitsLsb, Nat.add_comm]

private theorem subidentifier_spec (n : Nat) (c : Byte) : ∃ X, subidentifier n c = X ++ [c + .ofNat 8 (n % 128)] ∧
    (∀ x ∈ X, x.msb) ∧ groups X = n / 128 ∧ X.head? ≠ some 0x80 := by
  fun_induction subidentifier n c with
  | case1 n c h => exact ⟨[], by simp [Nat.mod_eq_of_lt h], by simp, by simp [Nat.div_eq_of_lt h]; rfl, by simp⟩
  | case2 n c h ih =>
    obtain ⟨X, e, msb, g, head⟩ := ih
    refine ⟨_, rfl, ?_, ?_, ?_⟩ <;> rw [e]
    · simp [or_imp, forall_and, BitVec.msb_eq_decide]; exact ⟨by simpa [BitVec.msb_eq_decide] using msb, by omega⟩
    · simp [groups_concat, g]; omega
    · cases X
      · have : 0 = n / 128 / 128 := g
        simp; bv_omega
      · exact head

private theorem subidentifier_groups {X : Bytes} (msb : ∀ x ∈ X, x.msb) (head : X.head? ≠ some 0x80) {k : Nat}
    (hk : k < 128) (c : Byte) : subidentifier (128 * groups X + k) c = X ++ [c + .ofNat 8 k] := by
  induction X using concat_induction generalizing k c with
  | nil => rw [subidentifier, show 128 * groups [] + k = k from Nat.zero_add k, if_yes hk]; rfl
  | concat X b ih =>
    have ih := ih (fun x h => msb x (by simp [h])) (by cases X <;> simp_all) (Nat.mod_lt b.toNat (by decide)) 0x80
    have hb : 0x80 + .ofNat 8 (b.toNat % 128) = b := by
      have := msb b (by simp); simp [BitVec.msb_eq_decide] at this; bv_omega
    rw [← groups_concat, hb] at ih
    have : groups (X ++ [b]) ≠ 0 := fun h => head (by rw [← ih, h, subidentifier]; rfl)
    rw [subidentifier, if_no (by omega), Nat.mul_add_div (by decide), Nat.mul_add_mod, Nat.div_eq_of_lt hk,
      Nat.mod_eq_of_lt hk, Nat.add_zero, ih]

/-- 8.19.2 holds of these octets only. -/
theorem subidentifier_eq_iff {n : Nat} {S : Bytes} : subidentifier n = S ↔ ∃ X b, S = X ++ [b] ∧
    (∀ x ∈ X, x.msb) ∧ b.msb = false ∧ groups S = n ∧ S.head? ≠ some 0x80 := by
  constructor
  · rintro rfl
    obtain ⟨X, e, msb, g, head⟩ := subidentifier_spec n 0
    refine ⟨_, _, e, msb, by simp [BitVec.msb_eq_decide]; omega, by rw [e, groups_concat, g]; simp; omega, ?_⟩
    rw [e]
    cases X
    · simp; bv_omega
    · exact head
  · rintro ⟨X, b, rfl, msb, hb, rfl, head⟩
    rw [groups_concat, subidentifier_groups msb (by cases X <;> simp_all) (Nat.mod_lt _ (by decide))]
    simp [BitVec.msb_eq_decide] at hb; congr; bv_omega

/-! ## Tags -/

/-- 8.14.3. -/
theorem Value.contents_tagged (n : Fin 31) (base : Value) : (tagged n base).contents = base.encode := by
  simp [contents, encodeAll, encode]

/-- 8.14.4: the class and number are those of the tag, and bit 6 and the contents those of the base encoding. -/
theorem Value.implicit_spec (n : Fin 31) {base : Value} (h : base.contents.isSome) :
    (base.implicit n).identifier = 0b10#2 ++ base.identifier.extractLsb' 5 1 ++ BitVec.ofNatLT (w := 5) n (by omega) ∧
    (base.implicit n).contents = base.contents := by
  refine ⟨?_, contents_implicit ..⟩
  obtain ⟨C, h⟩ := Option.isSome_iff_exists.1 h
  clear ‹_ = true›
  cases base <;> simp only [implicit, h, Option.elim, identifier] <;> clear h
  case string x _ => obtain ⟨x, -⟩ := x; decide +revert +kernel
  all_goals decide +revert +kernel

/-! ## Decoding -/

theorem Value.decode_iff (X : Bytes) (v : Value) : Value.decode X = some v ↔ v.encode = some X := decode_eq_some

theorem decode_iff {α : Type} [Syntax α] [Lawful α] (X : Bytes) (a : α) : decode X = some a ↔ encode a = some X :=
  decode_eq_some

/-- No encoding begins with the encoding of another value. -/
theorem Value.prefix_free {v w : Value} {X Y : Bytes} (hv : v.encode = some X) (hw : w.encode = some Y)
    (h : X <+: Y) : v = w := eq_of_prefix hv hw h

theorem Value.retag_eq {v : Value} (h : v.encode.isSome) (n : Fin 31) :
    (v.implicit n).retag v.identifier = some v := retag_implicit h n

/-- 8.14.4: nothing else under the tag `[n]` gives the base. -/
theorem Value.implicit_of_retag {v base : Value} {t : Byte} {n : Fin 31} (h : v.retag t = some base)
    (tag : (∃ C, v = primitive n C) ∨ ∃ l, v = constructed n l) : base.identifier = t ∧ base.implicit n = v := by
  unfold retag at h
  split at h <;> rename_i form
  case isFalse => cases h
  simp only [bind, Option.bind_eq_some_iff, decode_iff, encoding_eq_some, encode_eq_some] at h
  obtain ⟨C, hC, _, ⟨L, hL, rfl⟩, D, M, hD, hM, e⟩ := h
  simp only [List.cons_append, List.cons.injEq] at e
  obtain ⟨rfl, e⟩ := e
  obtain rfl : D = C := by
    simpa using (split_append hM []).symm.trans ((congrArg (split <| · ++ []) e).trans (split_append hL []))
  have spec := implicit_spec n (base := base) (by simp [hD])
  refine ⟨rfl, encode_inj (X := v.identifier :: L ++ D) (encode_eq_some.2 ⟨D, L, spec.2.trans hD, hL, ?_⟩)
    (encode_eq_some.2 ⟨D, L, hC, hL, rfl⟩)⟩
  rw [spec.1]; congr 2
  have (b : Byte) (n : Fin 31) (c) (hc : c = 0x80 ∨ c = 0xa0) (h : b &&& 0x20 = (c + .ofNat 8 n) &&& 0x20) :
      0b10#2 ++ b.extractLsb' 5 1 ++ BitVec.ofNatLT (w := 5) n (by omega) = c + .ofNat 8 n := by
    rcases hc with rfl | rfl <;> decide +revert +kernel
  rcases tag with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact this _ _ _ (by decide) form

/-- 11.5. -/
theorem withDefault_eq_nil {n : Fin 31} {d v : Value} : withDefault n d v = [] ↔ v = d := by simp [withDefault]

/-- 11.5, for a sequence of components that all have defaults. -/
theorem orDefault_three (a b c x y z : Value) :
    let l := withDefault 0 a x ++ withDefault 1 b y ++ withDefault 2 c z
    orDefault 0 a l = x ∧ orDefault 1 b l = y ∧ orDefault 2 c l = z := by simp

/-- 11.2.2 holds of these bits only. -/
theorem removeTrailingZeros_eq_iff {x y : Bits} :
    removeTrailingZeros x = y ↔ (∃ k, x = y ++ .replicate k false) ∧ y.getLast? ≠ some false := by
  refine ⟨fun h => h ▸ (removeTrailingZeros_spec x).elim fun k h => ⟨⟨k, h.1⟩, h.2⟩, ?_⟩
  rintro ⟨⟨k, rfl⟩, last⟩
  rw [removeTrailingZeros, List.reverse_append, List.dropWhile_append_of_pos (by simp), List.reverse_eq_iff]
  rw [← List.head?_reverse] at last
  rcases e : y.reverse with _ | ⟨_ | _, _⟩ <;> simp_all

/-- Note 2 to 11.2.2. -/
theorem NamedBits.encode_zeros (n : Nat) : encode (NamedBits.mk (zeros n)) = some [0x03, 0x01, 0x00] := by
  have : removeTrailingZeros (zeros n) = [] := removeTrailingZeros_eq_iff.2 ⟨⟨n, by simp⟩, by simp⟩
  simp only [encode, value, this]; decide +kernel

/-- 11.6: between encodings, the padding makes no difference. -/
theorem ordered_iff {v w : Value} {X Y : Bytes} (hv : v.encode = some X) (hw : w.encode = some Y) :
    ordered X Y ↔ ¬greater X Y := by
  rw [greater_iff_lt, ordered_iff_le hv hw, List.not_lt]

/-- 11.6: components that have encodings stand in exactly one order. -/
theorem SetOf.existsUnique_perm {α : Type} [Syntax α] [Lawful α] (l : List α) (h : ∀ a ∈ l, (encode a).isSome) :
    ∃ s : SetOf α, s.components.Perm l ∧ ∀ t : SetOf α, t.components.Perm l → t = s := by
  have iff {m : List α} (hm : m.Perm l) : (m.filterMap encode).Pairwise (ordered · ·) ↔
      m.Pairwise fun a b => (encode a).getD [] ≤ (encode b).getD [] := by
    rw [List.pairwise_filterMap]
    refine List.Pairwise.iff_of_mem fun {a b} ha hb => ?_
    obtain ⟨X, hX⟩ := Option.isSome_iff_exists.1 (h a (hm.subset ha))
    obtain ⟨Y, hY⟩ := Option.isSome_iff_exists.1 (h b (hm.subset hb))
    simp [hX, hY, ordered_iff_le hX hY]
  let le (a b : α) : Bool := (encode a).getD [] ≤ (encode b).getD []
  have sorted := List.pairwise_mergeSort (le := le) (by simp [le]; grind) (by simp [le]; grind) l
  have perm := List.mergeSort_perm l le
  refine ⟨⟨_, (iff perm).2 (by simpa [le] using sorted)⟩, perm, fun ⟨m, hm⟩ pm => ?_⟩
  congr
  refine List.Perm.eq_of_pairwise (fun a b ha hb ab ba => ?_) ((iff pm).1 hm) (by simpa [le] using sorted)
    (pm.trans perm.symm)
  obtain ⟨X, hX⟩ := Option.isSome_iff_exists.1 (h a (pm.subset ha))
  obtain ⟨Y, hY⟩ := Option.isSome_iff_exists.1 (h b (perm.subset hb))
  rw [hX, hY] at ab ba
  exact encode_inj hX (hY.trans (congrArg some (List.le_antisymm ba ab)))

end Standards.X690
