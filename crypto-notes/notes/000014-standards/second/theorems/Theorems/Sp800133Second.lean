import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.ZMod.Basic
import Standards.Modes.Lemmas
import Standards.Sp800133Second
import Theorems.Basic

/-! # SP 800-133, second text: the definitions as mathematics, and in the words of the text -/
namespace Standards.Sp800133Second
variable {len n m kLen : Nat}

/-! ## 2.1 and 2.3 Strings -/

theorem bitsMsb_number (x : Vector Bool n) : bitsMsb (number x) = x := bitsMsb_natOfBitsMsb x

theorem number_bitsMsb (x : BitVec n) : number (bitsMsb x) = x := bitsMsb_inj (bitsMsb_number _)

theorem length_bits (x : BitString) : x.bits.length = x.len := by simp [BitString.bits]

/-- A string of `n` bits as a vector over the field with two elements. -/
def vector (x : BitVec n) : Fin n → ZMod 2 := fun e => (x[e].toNat : ZMod 2)

theorem vector_injective : Function.Injective (vector (n := n)) := fun x y h => by
  ext e he
  have := congrFun h ⟨e, he⟩
  simp only [vector, Fin.getElem_fin] at this
  revert this; cases x[e] <;> cases y[e] <;> decide

theorem toNat_getElem_exclusiveOr (X : Vector (BitVec len) n) (e : Fin len) :
    (exclusiveOr X)[e].toNat = (X.map fun x => x[e].toNat).sum % 2 := by
  let b : Vector Bool len := .ofFn fun e => (X.map fun x => x[e].toNat).sum % 2 = 1
  have hb (e : Fin len) : b[e].toNat = (X.map fun x => x[e].toNat).sum % 2 := by
    rcases Nat.mod_two_eq_zero_or_one (X.map fun x => x[e].toNat).sum with h | h <;> simp_all [b]
  have : exclusiveOr X = .ofNat len (natOfBitsLsb b) := by
    rw [exclusiveOr, ← Vector.sum_toList, Vector.toList_ofFn, List.sum_ofFn, natOfBitsLsb_eq]
    exact congrArg _ (Fintype.sum_equiv (finCongr (by simp)) _ _ fun e => by rw [← hb, Nat.mul_comm]; simp)
  rw [← hb, this, ← congrArg (·[e]) (bitsLsb_natOfBitsLsb b)]; simp

/-- Exclusive-or is the sum of vectors. -/
theorem vector_exclusiveOr (X : Vector (BitVec len) n) : vector (exclusiveOr X) = ∑ j : Fin n, vector X[j] := by
  ext e
  have : X.map (fun x => x[e].toNat) = .ofFn fun j => X[j][e].toNat := by ext; simp
  simp only [vector, toNat_getElem_exclusiveOr, this, ← Vector.sum_toList, Vector.toList_ofFn, List.sum_ofFn]
  simp [vector]

theorem vector_xor (x y : BitVec len) : vector (x ^^^ y) = vector x + vector y := by
  ext e; simp only [vector, Fin.getElem_fin, BitVec.getElem_xor, Pi.add_apply]
  cases x[e.val] <;> cases y[e.val] <;> decide

theorem vector_zero : vector 0#len = 0 := by ext e; simp [vector]

theorem exclusiveOr_nil : exclusiveOr (#v[] : Vector (BitVec len) 0) = 0 :=
  vector_injective (by simp [vector_exclusiveOr, vector_zero])

theorem exclusiveOr_one (x : BitVec len) : exclusiveOr #v[x] = x := vector_injective (by simp [vector_exclusiveOr])

theorem exclusiveOr_two (x y : BitVec len) : exclusiveOr #v[x, y] = x ^^^ y :=
  vector_injective (by simp [vector_exclusiveOr, vector_xor])

theorem exclusiveOr_append (X : Vector (BitVec len) n) (Y : Vector (BitVec len) m) :
    exclusiveOr (X ++ Y) = exclusiveOr X ^^^ exclusiveOr Y :=
  vector_injective (by simp [vector_exclusiveOr, vector_xor, Fin.sum_univ_add])

theorem exclusiveOr_table : exclusiveOr #v[0#1, 0#1] = 0 ∧ exclusiveOr #v[0#1, 1#1] = 1 ∧
    exclusiveOr #v[1#1, 0#1] = 1 ∧ exclusiveOr #v[1#1, 1#1] = 0 := by simp [exclusiveOr_two]

theorem natOfBitsMsb_append (X Y : Bits) : natOfBitsMsb (X ++ Y) = natOfBitsMsb X * 2 ^ Y.length + natOfBitsMsb Y := by
  simp [natOfBitsMsb, natOfBitsLsb_append, Nat.mul_comm, Nat.add_comm]

/-- The sum that defines concatenation is the value of the bits of all strings in a row. -/
theorem sum_eq (X : Fin n → BitString) :
    ∑ i, (X i).value.toNat * 2 ^ (∑ j, if i < j then (X j).len else 0) =
      natOfBitsMsb (List.ofFn fun i => (X i).bits).flatten := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Fin.sum_univ_succ, List.ofFn_succ, List.flatten_cons, natOfBitsMsb_append, ← ih]
    simp [BitString.bits, natOfBitsMsb_bitsMsb, List.sum_ofFn, Function.comp_def]

theorem bits_concatenation (X : Vector BitString n) : (concatenation X).bits = (X.toList.map (·.bits)).flatten := by
  have e : X.toList.map (·.bits) = List.ofFn fun i => X[i].bits := by apply List.ext_getElem <;> simp
  have hl : (X.toList.map (·.bits)).flatten.length = (X.map (·.len)).sum := by
    simp [← Vector.sum_toList, Vector.toList_map, Function.comp_def, length_bits]
  have := congrArg Vector.toList (bitsMsb_number (first _ _ hl.ge))
  simp only [toList_first, List.take_of_length_le hl.le, number] at this
  rw [← this, e, ← sum_eq]
  simp only [concatenation, BitString.bits, lengthAfter, ← Vector.sum_toList, Vector.toList_ofFn, List.sum_ofFn]

theorem bitsMsb_T (x : BitVec len) (l h) : bitsMsb (T x l h) = first l (bitsMsb x) := by
  ext i hi
  simp only [T, getElem_bitsMsb, getElem_first, Vector.getElem_toList, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD,
    BitVec.toNat_ofNatLT, Nat.testBit_div_two_pow]
  congr 1; omega

theorem min_eq (x y : Nat) : min x y = if x < y then x else y := by split <;> omega

theorem isGreatest_max (x : List Nat) (h : x ≠ []) : IsGreatest {a | a ∈ x} (x.max h) :=
  ⟨List.max_mem h, fun _ => List.le_max_of_mem⟩

/-! ## 3.3 Strengths -/

theorem KeyHistory.supports_iff (k : KeyHistory) (s : Nat) : k.Supports s ↔ s ≤ k.ss_K :=
  (List.le_min_iff (by simp)).symm

theorem examples_AES_128 : KeyHistory.ss_K ⟨128, 128, []⟩ = 128 ∧ KeyHistory.ss_K ⟨128, 112, []⟩ = 112 := by decide

/-! ## 4 to 6.2 -/

theorem B_some (U V : BitVec len) : B (some U) V = some (U ^^^ V) := by simp [B, exclusiveOr_two]

theorem B_zero (U : Option (BitVec len)) : B U 0 = U := by cases U <;> simp [B, exclusiveOr_two]

theorem bitsMsb_hashedV (f : HashFunction) (V' : BitString) (bLen h) :
    bitsMsb (hashedV f V' bLen h) = first bLen (f.H V'.bits (by simp [length_bits, h.1])) (by simp [h.2]) := by
  simp [hashedV, bitsMsb_T, HashFunction.hash, bitsMsb_number]

/-- The generator in the example of 5.1 may meet the first requirement of section 4 and not the second. -/
theorem strongEnough_not_seededFor : ∃ g : Generator, g.strength ≤ g.seedEntropy ∧ g.StrongEnough 112 ∧ ¬g.SeededFor 224 :=
  ⟨⟨112, 112⟩, by decide⟩

theorem randomValues_eq (U : Nat → RBG n) (V : Nat → BitVec (8 * n)) (j : Nat) :
    randomValues U V j = (U j).map (· ^^^ bytesBE (V j)) := by
  have inj {x y : Vector Byte n} (h : bitsOfBytesMsb x = bitsOfBytesMsb y) : x = y :=
    Vector.toList_inj.1 (bitsOfBytesMsb_inj h)
  cases hU : U j with
  | none => simp [randomValues, hU, B]
  | some u =>
    have : bytesBE (.ofNat (8 * n) (natOfBytesBE u)) = u := inj (by
      have := congrArg Vector.toList (bitsMsb_number (first (8 * n) (bitsOfBytesMsb u)))
      simp only [toList_first, number] at this
      rw [List.take_of_length_le (by simp), natOfBitsMsb_bitsOfBytesMsb] at this
      rw [bitsOfBytesMsb_bytesBE, this])
    simp only [randomValues, hU, Option.map_some, B_some, Option.some.injEq]
    rw (occs := .pos [2]) [← this]
    ext1 i hi; simp [getElem_xor_bytes, bytesBE, bytesLE, BitVec.extractLsb'_xor]

theorem bounds_generated (a b s : Nat) : (Password.generated a b).Bounds s ↔ s ≤ min a b := by
  simp [Password.Bounds]

/-! ## 6.3 Combining keys -/
variable (K : Vector BitString n) (D : Vector BitString m)

theorem bits_concatenate (h) :
    (bitsMsb (Method.concatenate.combine K D kLen h)).toList = (K.toList.map (·.bits)).flatten := by
  obtain ⟨_, _, rfl⟩ := h; exact bits_concatenation K

theorem vector_xor_method (h) : vector (Method.xor.combine K D kLen h) =
    ∑ i : Fin n, vector (ofLength K h.1)[i] + ∑ j : Fin m, vector (ofLength D h.2.2.2.1)[j] := by
  simp [Method.combine, exclusiveOr_append, vector_xor, vector_exclusiveOr]

/-- The last item of note 2a: with one component key, the result is another key. -/
theorem xor_ne (K : Vector BitString 1) (h) : Method.xor.combine K D kLen h ≠ (ofLength K h.1)[0] := fun e => by
  have := vector_xor_method K D h
  rw [e, ← vector_exclusiveOr (ofLength D _)] at this
  exact h.2.2.2.2 rfl (vector_injective (by simpa [vector_zero] using this))

/-- The orderings of note 3h are the permutations. -/
theorem order_iff (order : Vector (Fin n) n) : (∀ i, i ∈ order) ↔ ∃ σ : Equiv.Perm (Fin n), order = .ofFn σ := by
  constructor
  · intro h
    have : Function.Surjective fun i : Fin n => order[i] := fun i => by
      obtain ⟨j, hj, e⟩ := Vector.mem_iff_getElem.1 (h i); exact ⟨⟨j, hj⟩, e⟩
    exact ⟨.ofBijective _ (Finite.surjective_iff_bijective.1 this), by ext; simp⟩
  · rintro ⟨σ, rfl⟩ i
    exact Vector.mem_iff_getElem.2 ⟨σ.symm i, by simp, by simp⟩

theorem bits_arranged (order) :
    (arranged K D order).bits = (order.toList.map fun i => (K ++ D)[i].bits).flatten := by
  simp [arranged, bits_concatenation, Vector.toList_map, Function.comp_def]

theorem bits_arranged_id :
    (arranged K D (.ofFn id)).bits = (K.toList.map (·.bits)).flatten ++ (D.toList.map (·.bits)).flatten := by
  have : (Vector.ofFn id).map (fun i : Fin (n + m) => (K ++ D)[i]) = K ++ D := by ext1; simp
  rw [arranged, this]; simp [bits_concatenation]

theorem bits_extract (f salt order h) : ∃ hK hT h', bitsMsb ((Method.extract f salt order).combine K D kLen h) =
    first kLen (Fips198.HMAC f.bitOrder (@f.H) (f.key salt) (arranged K D order).bits hK hT) h' := by
  obtain ⟨_, h3f, _, hK, h⟩ := h
  exact ⟨hK, by simp only [length_bits]; omega, by simpa, by simp [Method.combine, bitsMsb_T, bitsMsb_number]⟩

end Standards.Sp800133Second
