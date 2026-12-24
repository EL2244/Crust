import Standards.Rfc4648
import Theorems.Basic

/-! Decoding is the reverse of encoding, encoding proceeds quantum by quantum, and what the text says of padding
and of order. -/
namespace Standards.Rfc4648

theorem guard_eq_some (c : Prop) [Decidable c] (u : Unit) : (guard c : Option Unit) = some u ↔ c := by
  unfold guard; split <;> simp [*, failure]

namespace Encoding
variable (E : Encoding)

/-- What the five tables have in common. -/
structure Valid : Prop where
  nodup : E.alphabet.toList.Nodup
  pad : '=' ∉ E.alphabet.toList
  narrow : E.w ≤ 8

private def join (G : List (Fin (2 ^ E.w))) : Bits := G.flatMap fun g => bitsMsb (.ofFin g)

private def groups (bits : Bits) : List (Fin (2 ^ E.w)) :=
  (List.finRange (bits.length / E.w)).map fun i => (BitVec.ofNat E.w (natOfBitsMsb (block E.w bits i))).toFin

private def padded (X : Bytes) : Bits :=
  bitsOfBytesMsb X ++ .replicate (ceilDiv (8 * X.length) E.w * E.w - 8 * X.length) false

private theorem length_join (G) : (E.join G).length = G.length * E.w := by
  induction G <;> simp_all [join, Nat.add_mul, Nat.add_comm]

private theorem join_inj {G H} (h : E.join G = E.join H) : G = H := by
  have l : G.length = H.length :=
    Nat.eq_of_mul_eq_mul_right E.positive.1 (by rw [← length_join, h, length_join])
  induction G generalizing H with
  | nil => exact (List.length_eq_zero_iff.1 l.symm).symm
  | cons g G ih =>
    obtain _ | ⟨g', H⟩ := H; · simp at l
    have := List.append_inj (s₁ := (bitsMsb (.ofFin g)).toList) (s₂ := (bitsMsb (.ofFin g')).toList) h (by simp)
    rw [ih this.2 (by simpa using l), BitVec.ofFin.inj (bitsMsb_inj (Vector.toList_inj.1 this.1))]

private theorem join_groups {bits : Bits} {n} (h : bits.length = n * E.w) : E.join (E.groups bits) = bits := by
  have all (n) : (List.range n).flatMap (fun i => (bits.drop (E.w * i)).take E.w) = bits.take (E.w * n) := by
    induction n <;> simp_all [List.range_succ, Nat.mul_succ, List.take_add]
  have := all (bits.length / E.w)
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map, List.take_of_length_le
    (by rw [h, Nat.mul_div_cancel _ E.positive.1, Nat.mul_comm])] at this
  simp only [join, groups, List.flatMap_map, BitVec.ofFin_toFin, bitsMsb_ofNat_natOfBitsMsb]; exact this

private theorem length_padded (X : Bytes) : (E.padded X).length = ceilDiv (8 * X.length) E.w * E.w := by
  have := le_ceilDiv_mul (8 * X.length) E.w; simp [padded]; omega

/-- The encoding has the groups whose bits are the input and the pad bits. -/
private theorem toList_encode {X : Bytes} {G} (h : E.join G = E.padded X) :
    (E.encode X).toList = G.map (E.alphabet[·]) ++ E.padding G.length := by
  obtain rfl : G = E.groups (E.padded X) := E.join_inj (by rw [h, E.join_groups (E.length_padded X)])
  have : E.padded X = bitsOfBytesMsb X ++ zeros (ceilDiv (bitsOfBytesMsb X).length E.w * E.w - (bitsOfBytesMsb X).length) := by
    simp [padded]
  rw [this]; simp only [encode, groups, String.toList_ofList, List.map_map, List.length_map]; rfl

private theorem exists_groups (X : Bytes) : ∃ G, E.join G = E.padded X ∧ G.length = ceilDiv (8 * X.length) E.w :=
  ⟨_, E.join_groups (E.length_padded X), by simp [groups, length_padded, Nat.mul_div_cancel _ E.positive.1]⟩

/-- 4: characters of the alphabet, one for each group, and then the padding. -/
theorem encode_form (X : Bytes) : ∃ C : List Char, (∀ c ∈ C, c ∈ E.alphabet.toList) ∧
    C.length = ceilDiv (8 * X.length) E.w ∧ (E.encode X).toList = C ++ E.padding C.length := by
  obtain ⟨G, h, l⟩ := E.exists_groups X
  exact ⟨G.map (E.alphabet[·]), by simp, by simpa, by simpa using E.toList_encode h⟩

/-- 4: whole quanta at the start of the input are encoded by themselves. -/
theorem encode_append {X : Bytes} {k} (h : 8 * X.length = k * E.quantum * E.w) (Y : Bytes) :
    E.encode (X ++ Y) = E.encode X ++ E.encode Y := by
  have up (a b n : ℕ) [NeZero n] : ceilDiv (a * n + b) n = a + ceilDiv b n := by
    rw [ceilDiv, ceilDiv, add_assoc, add_comm, Nat.add_mul_div_right _ _ n.pos_of_neZero, add_comm]
  have whole (a n : ℕ) [NeZero n] : ceilDiv (a * n) n = a := by
    simpa [show ceilDiv 0 n = 0 from Nat.le_zero.1 (ceilDiv_le (by omega))] using up a 0 n
  obtain ⟨G, hG, lG⟩ := E.exists_groups X
  obtain ⟨H, hH, -⟩ := E.exists_groups Y
  have lG' : G.length = k * E.quantum := by rw [lG, h, whole]
  have : E.join (G ++ H) = E.padded (X ++ Y) := by
    rw [join, List.flatMap_append, ← join, ← join, hG, hH]
    simp [padded, mul_add, h, up, whole, add_mul, Nat.add_sub_add_left]
  rw [← String.toList_inj, String.toList_append, E.toList_encode this, E.toList_encode hG, E.toList_encode hH]
  simp [padding, lG', up, whole, add_mul, Nat.add_sub_add_left]

variable {E}

private theorem Valid.index (v : E.Valid) {c g} : E.alphabet.finIdxOf? c = some g ↔ E.alphabet[g] = c := by
  have := @List.finIdxOf?_eq_some_iff _ _ _ E.alphabet.toList c (g.cast (by simp))
  rw [Vector.finIdxOf?_toList, Option.map_eq_some_iff] at this
  refine ⟨fun h => by simpa using (this.1 ⟨g, h, rfl⟩).1, fun h => ?_⟩
  obtain ⟨_, e, e'⟩ := this.2 ⟨by simpa, fun j hj e => hj.ne (v.nodup.get_inj_iff.1 (by simpa [← h] using e))⟩
  rw [e, Fin.cast_injective _ e']

private theorem Valid.indices (v : E.Valid) {C : List Char} {G} :
    C.mapM E.alphabet.finIdxOf? = some G ↔ G.map (E.alphabet[·]) = C := by
  induction C generalizing G <;> cases G <;> simp_all [Option.bind_eq_some_iff, v.index]

theorem Valid.takeWhile (v : E.Valid) {C : List Char} (h : ∀ c ∈ C, c ∈ E.alphabet.toList) (n) :
    (C ++ E.padding n).takeWhile (· ≠ '=') = C := by
  rw [List.takeWhile_append_of_pos (by intro c hc; simp; rintro rfl; exact v.pad (h _ hc)), padding,
    List.takeWhile_replicate]
  simp

/-- 3.5: the canonical decoder accepts the output of the encoder and nothing else. -/
theorem Valid.decode_eq_some (v : E.Valid) {s X} : E.decode true s = some X ↔ E.encode X = s := by
  have fold (G) : (G.flatMap fun g => (bitsMsb (.ofFin g)).toList) = E.join G := rfl
  simp only [decode, fold, Option.bind_eq_bind, Option.bind_eq_some_iff, v.indices, guard_eq_some, exists_const,
    Option.pure_def, Option.some.injEq, ← String.toList_inj, forall_const]
  constructor
  · rintro ⟨G, hG, ⟨l, e⟩, z, rfl⟩
    rw [← hG, List.length_map] at l e
    rw [e]; apply E.toList_encode
    rw [padded, bitsOfBytesMsb_bytesOfBitsMsb, Vector.length_toList, toList_first, fold, ← l, ← length_join]
    conv_lhs => rw [← List.take_append_drop (8 * ((E.join G).length / 8)) (E.join G)]
    congr 1; exact List.eq_replicate_iff.2 ⟨List.length_drop, z⟩
  · intro e
    obtain ⟨G, h, l⟩ := E.exists_groups X
    rw [E.toList_encode h] at e
    have n : (E.join G).length / 8 = X.length := by
      have := le_ceilDiv_mul (8 * X.length) E.w; have := Nat.div_mul_le_self (8 * X.length + (E.w - 1)) E.w
      have := v.narrow; have := E.positive.1
      rw [length_join, l]; unfold ceilDiv at *; omega
    refine ⟨G, ?_⟩
    simp only [← e, v.takeWhile (C := G.map (E.alphabet[·])) (by simp), List.length_map, true_and]
    refine ⟨by rw [n, l]; simp, by rw [n, h]; simp +contextual [padded], bitsOfBytesMsb_inj ?_⟩
    rw [bitsOfBytesMsb_bytesOfBitsMsb, toList_first, fold, n, h, padded, List.take_left' (by simp)]

/-- 3.5: the other decoder accepts more, with the same result. -/
theorem decode_of_canonical {s X} (h : E.decode true s = some X) : E.decode false s = some X := by
  simp only [decode, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_eq_some] at *
  obtain ⟨G, hG, _, l, _, -, e⟩ := h
  exact ⟨G, hG, (), l, (), nofun, e⟩

end Encoding

theorem valid : base64.Valid ∧ base64url.Valid ∧ base32.Valid ∧ base32hex.Valid ∧ base16.Valid := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> decide +kernel

/-- 3.5: without the check, two strings have the same meaning. -/
theorem not_canonical : base64.decode false "Zh==" = base64.decode false "Zg==" ∧ base64.decode true "Zh==" = none ∧
    base64.decode true "Zg==" = some [0x66] := by
  decide +kernel

/-- A quantum has 24, 40 or 8 bits. -/
theorem quanta : base64.quantum * base64.w = 24 ∧ base64url.quantum * base64url.w = 24 ∧ base32.quantum * base32.w = 40 ∧
    base32hex.quantum * base32hex.w = 40 ∧ base16.quantum * base16.w = 8 := by
  decide

/-- 4, 6 and 8: the numbers of characters and of pad characters, by the number of octets in the final quantum. -/
theorem cases (q : ℕ) :
    (∀ E ∈ [base64, base64url], ∀ r ∈ [(0, 0, 0), (1, 2, 2), (2, 3, 1)],
      ceilDiv (8 * (3 * q + r.1)) E.w = 4 * q + r.2.1 ∧ (E.padding (4 * q + r.2.1)).length = r.2.2) ∧
    (∀ E ∈ [base32, base32hex], ∀ r ∈ [(0, 0, 0), (1, 2, 6), (2, 4, 4), (3, 5, 3), (4, 7, 1)],
      ceilDiv (8 * (5 * q + r.1)) E.w = 8 * q + r.2.1 ∧ (E.padding (8 * q + r.2.1)).length = r.2.2) ∧
    ceilDiv (8 * q) base16.w = 2 * q ∧ base16.padding (2 * q) = [] := by
  simp [base64, base64url, base32, base32hex, base16, Encoding.padding, ceilDiv]; omega

/-- 5: the alphabets differ in the last two characters only. -/
theorem table2 : ∀ i : Fin 64, base64.alphabet[i] = base64url.alphabet[i] ↔ i < 62 := by decide +kernel

private theorem append_lt {β} [LT β] {X Y X' Y' : List β} (h : X.length = Y.length) :
    X ++ X' < Y ++ Y' ↔ X < Y ∨ X = Y ∧ X' < Y' := by
  induction X generalizing Y <;> cases Y <;> simp_all [List.cons_lt_cons_iff, and_or_left, or_assoc, and_assoc]

private theorem flatMap_lt {α β} [LT α] [LT β] {f : α → List β} {k} (l : ∀ a, (f a).length = k)
    (mono : ∀ a b, (f a < f b ↔ a < b) ∧ (f a = f b ↔ a = b)) {A B : List α} (h : A.length = B.length) : A.flatMap f < B.flatMap f ↔ A < B := by
  induction A generalizing B with
  | nil => obtain rfl := List.length_eq_zero_iff.1 h.symm; simp
  | cons a A ih =>
    obtain _ | ⟨b, B⟩ := B; · simp at h
    rw [List.flatMap_cons, List.flatMap_cons, append_lt (by simp [l]), (mono a b).1, (mono a b).2, ih (by simpa using h),
      List.cons_lt_cons_iff]

private theorem bitsMsb_lt {n} (a b : Fin (2 ^ n)) :
    ((bitsMsb (.ofFin a)).toList < (bitsMsb (.ofFin b)).toList ↔ a < b) ∧
    ((bitsMsb (.ofFin a)).toList = (bitsMsb (.ofFin b)).toList ↔ a = b) := by
  have lt (X : Bits) : natOfBitsLsb X < 2 ^ X.length := by
    induction X with
    | nil => simp [natOfBitsLsb]
    | cons b X ih => have := b.toNat_le; simp only [natOfBitsLsb, List.foldr_cons, List.length_cons, pow_succ] at *; omega
  have value {X Y : Bits} (h : X.length = Y.length) :
      (X < Y ↔ natOfBitsMsb X < natOfBitsMsb Y) ∧ (X = Y ↔ natOfBitsMsb X = natOfBitsMsb Y) := by
    induction X generalizing Y with
    | nil => obtain rfl := List.length_eq_zero_iff.1 h.symm; simp
    | cons x X ih =>
      obtain _ | ⟨y, Y⟩ := Y; · simp at h
      have h : X.length = Y.length := by simpa using h
      have := lt X.reverse; have := lt Y.reverse
      simp only [List.cons_lt_cons_iff, List.cons.injEq, ih h, natOfBitsMsb, List.reverse_cons, natOfBitsLsb_append,
        List.length_reverse, h] at *
      have (b : Bool) : natOfBitsLsb [b] = b.toNat := rfl
      cases x <;> cases y <;> simp [this, show ¬true < false by decide, show false < true by decide] <;> omega
  have (a : Fin (2 ^ n)) : natOfBitsMsb (bitsMsb (.ofFin a)).toList = a := by
    simpa [natOfBitsMsb, bitsMsb] using natOfBitsLsb_bitsLsb (.ofFin a)
  simpa only [this, Fin.val_fin_lt, Fin.val_inj] using value (X := (bitsMsb (.ofFin a)).toList) (Y := (bitsMsb (.ofFin b)).toList) (by simp)

/-- 7: the sort order is maintained among inputs of one length. -/
theorem base32hex_lt {X Y : Bytes} (h : X.length = Y.length) :
    (base32hex.encode X).toList < (base32hex.encode Y).toList ↔ X.map (·.toFin) < Y.map (·.toFin) := by
  obtain ⟨G, hG, lG⟩ := base32hex.exists_groups X
  obtain ⟨H, hH, lH⟩ := base32hex.exists_groups Y
  have l : G.length = H.length := by rw [lG, lH, h]
  have bits (Z : Bytes) : bitsOfBytesMsb Z = (Z.map (·.toFin)).flatMap fun g => bitsMsb (.ofFin g) := by
    simp [bitsOfBytesMsb, List.flatMap_map]
  rw [base32hex.toList_encode hG, base32hex.toList_encode hH, l, append_lt (by simpa), List.map_eq_flatMap,
    List.map_eq_flatMap, flatMap_lt (k := 1) (by simp) (by decide +kernel) l,
    ← flatMap_lt (f := fun g : Fin (2 ^ 8) => (bitsMsb (.ofFin g)).toList) (k := 8) (by simp) bitsMsb_lt (by simpa),
    ← flatMap_lt (f := fun g : Fin (2 ^ base32hex.w) => (bitsMsb (.ofFin g)).toList) (k := 5) (fun _ => Vector.length_toList)
      bitsMsb_lt l, ← bits, ← bits, ← Encoding.join, ← Encoding.join, hG, hH, Encoding.padded, Encoding.padded, h,
    append_lt (by simpa)]
  simp

/-- 7: it is not maintained among all inputs, since the pad character comes after the digits. -/
theorem base32hex_not_lt : ([0] : Bytes) < [0, 0] ∧ ¬(base32hex.encode [0]).toList < (base32hex.encode [0, 0]).toList := by
  decide +kernel

end Standards.Rfc4648
