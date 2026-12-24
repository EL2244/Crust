import Mathlib.Tactic.CasesM
import Theorems.Rfc9420.Tree
import Standards.Rfc9846.Lemmas

/-! Reading and writing undo each other, so an encoding determines the value that it encodes. -/
namespace Standards.Rfc9420
open Rfc9846 (uint8 uint16 uint32 uint64 Reader fixed number elements bind_eq_some pure_eq_some lift_eq_some
  fixed_eq_some number_eq_some decode_eq_some)

/-- 2.1: the reader accepts the encoding of a value and nothing else. -/
class Lawful (T : Type) [Syntax T] : Prop where
  read_write {x : T} {X r : Bytes} : write x = some X → read (X ++ r) = some (x, r)
  write_read {x : T} {X r : Bytes} : read X = some (x, r) → ∃ Y, write x = some Y ∧ X = Y ++ r

/-- 2.1: no encoding is empty, as for the elements of a vector. -/
class Occupies (T : Type) [Syntax T] : Prop where
  ne_nil {x : T} : write x ≠ some []

section
variable {T : Type} [Syntax T] [Lawful T] {x y : T} {X Y r s : Bytes}

private theorem read_iff : read X = some (x, r) ↔ ∃ Y, write x = some Y ∧ X = Y ++ r :=
  ⟨Lawful.write_read, fun ⟨_, h, e⟩ => e ▸ Lawful.read_write h⟩

/-- 2.1. -/
theorem decode_write (h : write x = some X) : decode T X = some x :=
  decode_eq_some.2 (read_iff.2 ⟨X, h, by simp⟩)

/-- 2.1. -/
theorem write_decode (h : decode T X = some x) : write x = some X := by
  simpa using read_iff.1 (decode_eq_some.1 h)

/-- 2.1: an encoding determines the value and its own end. -/
theorem write_append_injective (hx : write x = some X) (hy : write y = some Y) (h : X ++ r = Y ++ s) :
    x = y ∧ r = s := by
  simpa [← h, Lawful.read_write hx] using Lawful.read_write (r := s) hy

/-- 2.1. -/
theorem write_injective (hx : write x = some X) (hy : write y = some X) : x = y :=
  (write_append_injective (r := []) hx hy rfl).1

end

private theorem Lawful.of_iff {T : Type} {w : T → Option Bytes} {f : Reader T}
    (h : ∀ X x r, f X = some (x, r) ↔ ∃ Y, w x = some Y ∧ X = Y ++ r) : @Lawful T ⟨w, f⟩ :=
  @Lawful.mk T ⟨w, f⟩ (fun e => (h ..).2 ⟨_, e, rfl⟩) (h ..).1

private theorem struct_nil {X : Bytes} : struct [] = some X ↔ X = [] := by simp [struct, eq_comm]

private theorem struct_cons {a : Option Bytes} {l X} :
    struct (a :: l) = some X ↔ ∃ A L, a = some A ∧ struct l = some L ∧ X = A ++ L := by
  cases a <;> simp [struct, Option.bind_eq_some_iff]
  grind

instance : Lawful uint8 := .of_iff fun _ _ _ => number_eq_some.trans (by simp)
instance : Lawful uint16 := .of_iff fun _ _ _ => number_eq_some.trans (by simp)
instance : Lawful uint32 := .of_iff fun _ _ _ => number_eq_some.trans (by simp)
instance : Lawful uint64 := .of_iff fun _ _ _ => number_eq_some.trans (by simp)
instance {n : Nat} : Lawful (Vector Byte n) := .of_iff fun _ _ _ => by simp [fixed_eq_some]
instance : Lawful Unit := .of_iff fun _ _ _ => by simp [pure_eq_some, struct_nil]

private theorem length_ne {n : Nat} (x : Vector Byte (n + 1)) : some x.toList ≠ some [] := by
  intro h; simpa using congrArg (Option.map List.length) h
instance : Occupies uint8 := ⟨length_ne _⟩
instance : Occupies uint16 := ⟨length_ne _⟩
instance : Occupies uint32 := ⟨length_ne _⟩

/-- Proves that a structure made by `fields` is lawful. -/
local macro "lawful_fields" : tactic => `(tactic| (
  refine .of_iff fun X x r => ?_
  simp only [bind_eq_some, pure_eq_some, read_iff]
  constructor <;> intro h
  · casesm* ∃ _, _, _ ∧ _
    subst_vars
    simp [struct, *]
  · simp only [struct_cons, struct_nil] at h
    casesm* ∃ _, _, _ ∧ _
    subst_vars
    simp only [List.append_assoc, List.nil_append]
    repeat refine ⟨_, _, ⟨_, by with_reducible assumption, rfl⟩, ?_⟩
    exact ⟨rfl, rfl⟩))

/-! ## 2.1.2 Variable-size vector length headers -/

private theorem WriteVarint_eq (v : Nat) : WriteVarint v =
    if v ≤ 63 then some [.ofNat 8 v] else if v ≤ 16383 then some [.ofNat 8 (64 + v / 256), .ofNat 8 v]
    else if v ≤ 1073741823 then
      some [.ofNat 8 (128 + v / 2 ^ 24), .ofNat 8 (v / 2 ^ 16), .ofNat 8 (v / 256), .ofNat 8 v] else none := by
  have e (w p : Nat) (h : v < 2 ^ w) : (BitVec.ofNat 2 p ++ BitVec.ofNatLT v h).toNat = p % 4 * 2 ^ w + v := by
    rw [BitVec.toNat_append, BitVec.toNat_ofNatLT, ← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftLeft_eq]; rfl
  have bytes (x : uint8) (y : uint16) (z : uint32) : write x = some [.ofNat 8 x.toNat] ∧
      write y = some [.ofNat 8 (y.toNat / 256), .ofNat 8 y.toNat] ∧ write z = some [.ofNat 8 (z.toNat / 2 ^ 24),
        .ofNat 8 (z.toNat / 2 ^ 16), .ofNat 8 (z.toNat / 256), .ofNat 8 z.toNat] := by
    simp [write, bytesBE, bytesLE, Vector.toList_ofFn, List.ofFn_succ, ← BitVec.toNat_inj, Nat.shiftRight_eq_div_pow]
  unfold WriteVarint
  repeat' split
  · rw [(bytes _ 0 0).1]; have := e 6 0 (by omega)
    generalize BitVec.toNat _ = n at *; simp [← BitVec.toNat_inj]; omega
  · rw [(bytes 0 _ 0).2.1]; have := e 14 1 (by omega)
    generalize BitVec.toNat _ = n at *; simp [← BitVec.toNat_inj]; omega
  · rw [(bytes 0 0 _).2.2]; have := e 30 2 (by omega)
    generalize BitVec.toNat _ = n at *; simp [← BitVec.toNat_inj]; omega
  · rfl

private theorem next_byte_eq_some {X r : Bytes} {v} : next_byte X = some (v, r) ↔ ∃ b, X = b :: r ∧ b.toNat = v := by
  simp only [next_byte, bind_eq_some, pure_eq_some]
  exact ⟨fun ⟨b, _, h, e, f⟩ => ⟨b, by simpa [f, Rfc9846.bytesBE_one] using number_eq_some.1 h, e⟩,
    fun ⟨b, h, e⟩ => ⟨b, r, number_eq_some.2 (by simp [h, Rfc9846.bytesBE_one]), e, rfl⟩⟩

private theorem next_byte_cons (b : Byte) (r : Bytes) : next_byte (b :: r) = some (b.toNat, r) :=
  next_byte_eq_some.2 ⟨b, rfl, rfl⟩
private theorem next_byte_nil : next_byte [] = none := rfl

private theorem ite_apply {α : Type} (c : Prop) [Decidable c] (a b : Reader α) (X : Bytes) :
    (if c then a else b) X = if c then a X else b X := by split <;> rfl

private theorem ReadVarint_cons (b : Byte) (X : Bytes) : ReadVarint (b :: X) =
    if b.toNat < 64 then some (b.toNat, X) else if b.toNat < 128 then
      match X with
      | c :: X => let v := 256 * (b.toNat - 64) + c.toNat; if v < 64 then none else some (v, X)
      | _ => none
    else if b.toNat < 192 then
      match X with
      | c :: d :: e :: X =>
        let v := 256 * (256 * (256 * (b.toNat - 128) + c.toNat) + d.toNat) + e.toNat
        if v < 16384 then none else some (v, X)
      | _ => none
    else none := by
  have := b.isLt
  have m : b.toNat &&& 63 = b.toNat % 64 := Nat.and_two_pow_sub_one_eq_mod _ 6
  simp only [ReadVarint, bind, StateT.bind, next_byte_cons, Option.bind_some, m]
  generalize p : b.toNat >>> 6 = k
  rw [Nat.shiftRight_eq_div_pow] at p
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  all_goals
    simp only [Nat.reduceShiftLeft, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.reduceEqDiff, reduceIte, ite_apply]
  · rw [if_yes (c := _ < 64) (by omega), Nat.mod_eq_of_lt (by omega)]; rfl
  · rw [if_no (c := _ < 64) (by omega), if_yes (c := _ < 128) (by omega), show b.toNat % 64 = b.toNat - 64 by omega]
    rcases X with _ | ⟨c, X⟩ <;> simp [bind, StateT.bind, failure, StateT.failure, pure, StateT.pure,
      List.finRange_succ, next_byte_cons, next_byte_nil, Nat.shiftLeft_eq, ite_apply, Nat.mul_comm]
  · rw [if_no (c := _ < 64) (by omega), if_no (c := _ < 128) (by omega), if_yes (c := _ < 192) (by omega),
      show b.toNat % 64 = b.toNat - 128 by omega]
    rcases X with _ | ⟨c, _ | ⟨d, _ | ⟨e, X⟩⟩⟩ <;> simp [bind, StateT.bind, failure, StateT.failure, pure, StateT.pure,
      List.finRange_succ, next_byte_cons, next_byte_nil, Nat.shiftLeft_eq, ite_apply, Nat.mul_comm]
  · rw [if_no (c := _ < 64) (by omega), if_no (c := _ < 128) (by omega), if_no (c := _ < 192) (by omega)]; rfl

private theorem ReadVarint_iff {X r : Bytes} {v : Nat} :
    ReadVarint X = some (v, r) ↔ ∃ Y, WriteVarint v = some Y ∧ X = Y ++ r := by
  have (b : Byte) : b.toNat < 256 := b.isLt
  rw [WriteVarint_eq]
  constructor
  · intro h
    rcases X with _ | ⟨b, X⟩
    · cases h
    simp only [ReadVarint_cons] at h
    repeat' split at h
    all_goals cases h
    · simp [if_yes (show b.toNat ≤ 63 by omega)]
    · rename_i c _; have := this c
      rw [if_no (by omega), if_yes (by omega)]; simp [← BitVec.toNat_inj]; omega
    · rename_i c d e _; have := And.intro (this c) (And.intro (this d) (this e))
      rw [if_no (by omega), if_no (by omega), if_yes (by omega)]; simp [← BitVec.toNat_inj]; omega
  · rintro ⟨Y, h, rfl⟩
    repeat' split at h
    all_goals cases h
    all_goals simp only [List.cons_append, List.nil_append, ReadVarint_cons, BitVec.toNat_ofNat]
    · rw [if_yes (by omega), Nat.mod_eq_of_lt (by omega)]
    · rw [if_no (by omega), if_yes (by omega), if_no (by omega)]; simp; omega
    · rw [if_no (by omega), if_no (by omega), if_yes (by omega), if_no (by omega)]; simp; omega

/-- 2.1.2. -/
theorem ReadVarint_WriteVarint {v : Nat} {Y : Bytes} (h : WriteVarint v = some Y) (r : Bytes) :
    ReadVarint (Y ++ r) = some (v, r) := ReadVarint_iff.2 ⟨Y, h, rfl⟩

/-- 2.1.2: only the encoding that is written is read. -/
theorem WriteVarint_ReadVarint {X r : Bytes} {v : Nat} (h : ReadVarint X = some (v, r)) :
    ∃ Y, WriteVarint v = some Y ∧ X = Y ++ r := ReadVarint_iff.1 h

/-- Table 1. -/
theorem WriteVarint_isSome (v : Nat) : (WriteVarint v).isSome ↔ v < 2 ^ 30 := by
  rw [WriteVarint_eq]; repeat' split
  all_goals simp; try omega

/-- Table 1: the length is the least of 1, 2 and 4 whose usable bits hold the value. -/
theorem length_WriteVarint {v : Nat} {Y : Bytes} (h : WriteVarint v = some Y) :
    Y.length ∈ [1, 2, 4] ∧ v < 2 ^ (8 * Y.length - 2) ∧ ∀ n ∈ [1, 2, 4], v < 2 ^ (8 * n - 2) → Y.length ≤ n := by
  rw [WriteVarint_eq] at h; repeat' split at h
  all_goals cases h <;> simp <;> omega

/-- 2.1.2: the two bits give the logarithm of the length, and the remaining bits the value. -/
theorem natOfBytesBE_WriteVarint {v : Nat} {Y : Bytes} (h : WriteVarint v = some Y) :
    natOfBytesBE Y = Y.length.log2 * 2 ^ (8 * Y.length - 2) + v := by
  have : Nat.log2 1 = 0 ∧ Nat.log2 2 = 1 ∧ Nat.log2 4 = 2 := by decide
  rw [WriteVarint_eq] at h; repeat' split at h
  all_goals cases h <;> simp [natOfBytesBE, natOfBytesLE, this] <;> omega

/-- 2.1.2. -/
theorem ReadVarint_prefix_11 (b : Byte) (X : Bytes) (h : b >>> 6 = 0b11) : ReadVarint (b :: X) = none := by
  have := congrArg BitVec.toNat h
  simp [Nat.shiftRight_eq_div_pow] at this
  rw [ReadVarint_cons, if_no (by omega), if_no (by omega), if_no (by omega)]

/-- 2.1.2. -/
theorem varint_examples : ReadVarint [0x9d, 0x7f, 0x3e, 0x7d] = some (494878333, []) ∧
    ReadVarint [0x7b, 0xbd] = some (15293, []) ∧ ReadVarint [0x25] = some (37, []) := by decide

private theorem WriteVarint_ne_nil {v : Nat} : WriteVarint v ≠ some [] := fun h => by simpa using length_WriteVarint h

private theorem prefixed {X r : Bytes} {α : Type} {f : Bytes → Reader α} {a} :
    (ReadVarint >>= fun n => fixed n >>= fun x => f x.toList) X = some (a, r) ↔
      ∃ Y Z s : Bytes, struct [WriteVarint Z.length, Z] = some Y ∧ X = Y ++ s ∧ f Z s = some (a, r) := by
  simp only [bind_eq_some, ReadVarint_iff, fixed_eq_some, struct_cons, struct_nil]
  constructor
  · rintro ⟨_, _, ⟨Y, h, rfl⟩, Z, s, rfl, e⟩
    exact ⟨_, Z, s, ⟨Y, _, by simpa using h, ⟨_, _, rfl, rfl, rfl⟩, rfl⟩, by simp, e⟩
  · rintro ⟨_, Z, s, ⟨Y, _, h, ⟨_, _, ⟨⟩, rfl, rfl⟩, rfl⟩, rfl, e⟩
    exact ⟨_, Z ++ s, ⟨Y, h, by simp⟩, first _ Z, s, by simp, by simpa using e⟩

instance : Lawful Bytes := .of_iff fun X x r =>
  (prefixed (f := pure)).trans (by simp only [pure_eq_some]; grind)

variable {T : Type} [Syntax T]

private theorem elements_iff [Lawful T] [Occupies T] {X : Bytes} {l : List T} :
    elements read X = some l ↔ struct (l.map write) = some X := by
  induction l generalizing X with
  | nil =>
    rw [elements, List.map_nil, struct_nil]
    split <;> simp [Option.bind_eq_some_iff, *]
  | cons a l ih =>
    rw [elements, List.map_cons, struct_cons]
    have := Occupies.ne_nil (x := a)
    split
    · subst X; simp [this]
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, pure, Option.some.injEq,
        List.cons.injEq, Prod.exists, read_iff]
      constructor
      · rintro ⟨_, _, ⟨A, h, rfl⟩, -, _, e, rfl, rfl⟩
        exact ⟨A, _, h, ih.1 e, rfl⟩
      · rintro ⟨A, L, h, e, rfl⟩
        exact ⟨a, L, ⟨A, h, rfl⟩, by cases A <;> simp_all; omega, l, ih.2 e, rfl, rfl⟩

instance [Lawful T] [Occupies T] : Lawful (List T) := .of_iff fun X x r =>
  (prefixed (f := fun Z => liftM (elements read Z))).trans (by
    simp only [lift_eq_some, elements_iff, Option.bind_eq_bind, Option.bind_eq_some_iff]; grind)

instance [Lawful T] : Lawful (Option T) := .of_iff fun X x r => by
  simp only [bind_eq_some, read_iff]
  constructor
  · rintro ⟨b, _, ⟨_, h, rfl⟩, e⟩
    split at e
    · cases pure_eq_some.1 e; subst_vars; simp [struct, *]
    · simp only [bind_eq_some, read_iff, pure_eq_some] at e
      obtain ⟨_, _, ⟨_, _, rfl⟩, rfl, rfl⟩ := e
      simp [struct, *]
    · cases e
  · cases x <;> simp only [struct_cons, struct_nil]
    · rintro ⟨_, ⟨_, _, h, rfl, rfl⟩, rfl⟩
      exact ⟨0, r, ⟨_, h, by simp⟩, rfl⟩
    · rintro ⟨_, ⟨_, _, h, ⟨_, _, e, rfl, rfl⟩, rfl⟩, rfl⟩
      exact ⟨1, _, ⟨_, h, by simp⟩, bind_eq_some.2 ⟨_, _, Lawful.read_write e, rfl⟩⟩

private theorem struct_ne_nil {a : Option Bytes} {l} (h : a ≠ some []) : struct (a :: l) ≠ some [] := by
  rw [Ne, struct_cons]
  rintro ⟨A, _, rfl, -, e⟩
  exact h (by rw [(List.append_eq_nil_iff.1 e.symm).1])

instance : Occupies Bytes := ⟨struct_ne_nil WriteVarint_ne_nil⟩
instance : Occupies (List T) := ⟨fun h => by
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h; exact struct_ne_nil WriteVarint_ne_nil h⟩
instance : Occupies (Option T) := ⟨fun {x} => by cases x <;> exact struct_ne_nil Occupies.ne_nil⟩

/-- 2.1.2: a vector overflows at `2 ^ 30` bytes. -/
theorem write_opaque_isSome (x : Bytes) : (write x).isSome ↔ x.length < 2 ^ 30 := by
  rw [← WriteVarint_isSome]; simp only [write]; cases WriteVarint x.length <;> simp [struct]

/-- 2.1.2: a vector is written as the opaque vector of the encodings of its elements. -/
theorem write_vector (x : List T) : write x = struct (x.map write) >>= write := rfl

/-- 2.1.2. -/
theorem write_vector_isSome {x : List T} {Z} (h : struct (x.map write) = some Z) :
    (write x).isSome ↔ Z.length < 2 ^ 30 := by
  rw [write_vector, h]; exact write_opaque_isSome Z

/-- 2.1.1. -/
theorem read_optional_malformed (present : Byte) (X : Bytes) (h : present ≠ 0 ∧ present ≠ 1) :
    (read (present :: X) : Option (Option T × Bytes)) = none := by
  have : (read : Reader uint8) (present :: X) = some (present, X) :=
    number_eq_some.2 (by simp [Rfc9846.bytesBE_one])
  refine Option.eq_none_iff_forall_ne_some.2 fun _ e => ?_
  obtain ⟨_, _, a, e⟩ := bind_eq_some.1 e
  cases this.symm.trans a
  split at e <;> first | exact h.1 rfl | exact h.2 rfl | cases e

/-- 2.1.2: `opaque` is `uint8`. -/
theorem opaqueVector_eq : opaqueVector = vector (T := uint8) := by
  have w : opaqueVector.write = (vector (T := uint8)).write := funext fun x => by
    have : struct (x.map (write (T := uint8))) = some x := by
      induction x <;> simp_all [struct_cons, struct_nil, write, Rfc9846.bytesBE_one]
    simp only [write] at this ⊢; rw [this]; rfl
  have r : opaqueVector.read = (vector (T := uint8)).read := funext fun X => Option.ext fun (x, r) => by
    rw [@read_iff _ opaqueVector, @read_iff _ vector, w]
  exact congr (congrArg Syntax.mk w) r

/-- 2.1: an enumerated type is lawful if its table names each element and each value once. -/
theorem enum_lawful {V E : Type} [Syntax V] [Lawful V] [DecidableEq V] [DecidableEq E] {table : List (E × V)}
    (h : ∀ p ∈ table, table.lookup p.1 = some p.2 ∧ (table.map Prod.swap).lookup p.2 = some p.1) :
    @Lawful E (enum V table) := .of_iff fun X x r => by
  have mem {α β : Type} [DecidableEq α] {l : List (α × β)} {a b} (e : l.lookup a = some b) : (a, b) ∈ l := by
    obtain ⟨_, _, rfl, -⟩ := List.lookup_eq_some_iff.1 e; simp
  simp only [bind_eq_some, lift_eq_some, read_iff, Option.bind_eq_bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨v, _, ⟨Y, w, rfl⟩, e, rfl⟩
    exact ⟨Y, ⟨v, (h (x, v) (by have := mem e; grind [Prod.swap])).1, w⟩, rfl⟩
  · rintro ⟨Y, ⟨v, e, w⟩, rfl⟩
    exact ⟨v, r, ⟨Y, w, rfl⟩, (h _ (mem e)).2, rfl⟩

private theorem enum_occupies {V E : Type} [Syntax V] [Occupies V] [BEq V] [BEq E] {table : List (E × V)} :
    @Occupies E (enum V table) :=
  @Occupies.mk E (enum V table) fun h => let ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h; Occupies.ne_nil h

/-! ## The structures -/

/-- Proves that a select is lawful, case by case. -/
local macro "lawful_select" : tactic => `(tactic| (intro t; cases t <;> exact inferInstance))
local macro "lawful_enum" : tactic => `(tactic| exact enum_lawful (by decide))

instance : Lawful HPKECiphertext := by lawful_fields
instance : Lawful CredentialType := by lawful_enum
instance : Lawful Certificate := by lawful_fields
instance : Occupies Certificate := ⟨struct_ne_nil Occupies.ne_nil⟩
instance : ∀ t, Lawful (Credential.Select t) := by lawful_select
instance : Lawful Credential := by lawful_fields
instance : Lawful ParentNode := by lawful_fields
instance : Lawful LeafNodeSource := by lawful_enum
instance : Lawful Capabilities := by lawful_fields
instance : Lawful Lifetime := by lawful_fields
instance : Lawful Extension := by lawful_fields
instance : Occupies Extension := ⟨struct_ne_nil Occupies.ne_nil⟩
instance : ∀ t, Lawful (LeafNode.Select t) := by lawful_select
instance : Lawful LeafNode := by lawful_fields
instance : Lawful Version := .of_iff fun X x r => by
  simp only [bind_eq_some, read_iff]
  constructor
  · rintro ⟨_, _, ⟨_, h, rfl⟩, e⟩
    split at e <;> cases e
    subst_vars; exact ⟨_, h, rfl⟩
  · rintro ⟨_, h, rfl⟩
    exact ⟨_, r, ⟨_, h, rfl⟩, rfl⟩
instance : Lawful GroupContext := by lawful_fields
instance : Lawful ProposalType := by lawful_enum
instance : Lawful RequiredCapabilities := by lawful_fields
instance : Lawful NodeType := by lawful_enum
instance : Occupies HPKECiphertext := ⟨struct_ne_nil Occupies.ne_nil⟩
instance : Lawful UpdatePathNode := by lawful_fields
instance : Occupies UpdatePathNode := ⟨struct_ne_nil Occupies.ne_nil⟩
instance : Lawful UpdatePath := by lawful_fields
instance : Lawful PSKType := by lawful_enum
instance : Lawful PreSharedKeyID.Resumption := by lawful_fields
instance : ∀ t, Lawful (PreSharedKeyID.Select t) := by lawful_select
instance : Lawful PreSharedKeyID := by lawful_fields
instance : Occupies PSKType := enum_occupies
instance : Occupies PreSharedKeyID := ⟨struct_ne_nil Occupies.ne_nil⟩
instance : Lawful KeyPackage := by lawful_fields
instance : Lawful Add := by lawful_fields
instance : Lawful Update := by lawful_fields
instance : Lawful Remove := by lawful_fields
instance : Lawful PreSharedKey := by lawful_fields
instance : Lawful ReInit := by lawful_fields
instance : Lawful ExternalInit := by lawful_fields
instance : Lawful GroupContextExtensions := by lawful_fields
instance : ∀ t, Lawful (Proposal.Select t) := by lawful_select
instance : Lawful Proposal := by lawful_fields
instance : Lawful ExternalSender := by lawful_fields
instance : Occupies ExternalSender := ⟨struct_ne_nil Occupies.ne_nil⟩
instance : Lawful ProposalOrRefType := by lawful_enum
instance : ∀ t, Lawful (ProposalOrRef.Select t) := by lawful_select
instance : Lawful ProposalOrRef := by lawful_fields
instance : Occupies ProposalOrRefType := enum_occupies
instance : Occupies ProposalOrRef := ⟨struct_ne_nil Occupies.ne_nil⟩
instance : Lawful Commit := by lawful_fields
instance : Lawful GroupInfo := by lawful_fields
instance : Lawful PathSecret := by lawful_fields
instance : Lawful GroupSecrets := by lawful_fields
instance : Lawful EncryptedGroupSecrets := by lawful_fields
instance : Occupies EncryptedGroupSecrets := ⟨struct_ne_nil Occupies.ne_nil⟩
instance : Lawful Welcome := by lawful_fields
instance : Lawful ExternalPub := by lawful_fields
instance : ∀ t, Lawful (Node.Select t) := by lawful_select
instance : Lawful Node := by lawful_fields
instance : Lawful ContentType := by lawful_enum
instance : Lawful SenderType := by lawful_enum
instance : ∀ t, Lawful (Sender.Select t) := by lawful_select
instance : Lawful Sender := by lawful_fields
instance : Lawful WireFormat := by lawful_enum
instance : ∀ t, Lawful (FramedContent.Select t) := by lawful_select
instance : Lawful FramedContent := by lawful_fields
instance : ∀ t, Lawful (FramedContentAuthData.Select t) := by lawful_select
instance {t : ContentType} : Lawful (FramedContentAuthData t) := by lawful_fields
instance : Lawful AuthenticatedContent := by lawful_fields
instance : ∀ t, Lawful (PublicMessage.Select t) := by lawful_select
instance : Lawful PublicMessage := by lawful_fields
instance : Lawful PrivateMessage := by lawful_fields
instance : Lawful SenderData := by lawful_fields
instance : ∀ t, Lawful (MLSMessage.Select t) := by lawful_select
instance : Lawful MLSMessage := by lawful_fields

/-- 2.1: the structures that are not fields of others. -/
theorem lawful_structures : Lawful MLSMessage ∧ Lawful AuthenticatedContent ∧ Lawful GroupSecrets ∧ Lawful SenderData ∧
    Lawful RequiredCapabilities ∧ Lawful external_senders ∧ Lawful ExternalPub ∧ Lawful (List (Option Node)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> infer_instance

/-! ## 6.3.1 Padding -/

private theorem read_padding {X r : Bytes} {x : Padding} : read X = some (x, r) ↔ write x = some X ∧ r = [] := by
  obtain ⟨n⟩ := x
  simp only [read, write, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, Padding.mk.injEq,
    eq_comm (b := X), List.eq_replicate_iff]
  grind

/-- 6.3.1: the padding is all that remains, and it is zero. -/
theorem decode_padding {X : Bytes} {x : Padding} : decode Padding X = some x ↔ write x = some X :=
  decode_eq_some.trans (read_padding.trans (by simp))

/-- 6.3.1. -/
theorem decode_PrivateMessageContent {t} {X : Bytes} {x : PrivateMessageContent t} :
    decode (PrivateMessageContent t) X = some x ↔ write x = some X := by
  refine decode_eq_some.trans ?_
  show (_ >>= _ : Reader _) X = _ ↔ struct _ = _
  simp only [bind_eq_some, pure_eq_some, read_iff, read_padding, struct_cons, struct_nil]
  constructor
  · rintro ⟨_, _, ⟨_, a, rfl⟩, _, _, ⟨_, b, rfl⟩, _, _, ⟨c, rfl⟩, rfl, -⟩
    exact ⟨_, _, a, ⟨_, _, b, ⟨_, _, c, rfl, by simp⟩, rfl⟩, rfl⟩
  · rintro ⟨_, _, a, ⟨_, _, b, ⟨_, _, c, rfl, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, _, ⟨_, a, rfl⟩, _, _, ⟨_, b, rfl⟩, _, _, ⟨by simpa using c, rfl⟩, rfl, rfl⟩

/-! ## 12.4.3.3 Ratchet tree extension -/

variable {d k : Nat}

/-- The part of the virtually extended array that belongs to the subtree under `x`. -/
private def window (l : List (Option Node)) (x : Place d k) : List (Option Node) :=
  (List.range' (2 ^ (k + 1) * x.index) (2 ^ (k + 1) - 1)).map (l[·]?.join)

private theorem window_succ (l) (P : Place d (k + 1)) :
    window l P = window l P.left ++ [l[P.position]?.join] ++ window l P.right := by
  have := Nat.two_pow_pos (k + 1)
  have e : 2 ^ (k + 1 + 1) - 1 = (2 ^ (k + 1) - 1) + (1 + (2 ^ (k + 1) - 1)) := by omega
  have a : 2 ^ (k + 1) * (2 * P.index) = 2 ^ (k + 1 + 1) * P.index := by grind
  have b : 2 ^ (k + 1) * (2 * P.index + 1) = 2 ^ (k + 1 + 1) * P.index + (2 ^ (k + 1) - 1) + 1 := by grind
  simp only [window, Place.index, Place.position, e, a, b, ← List.range'_append_1, List.map_append, List.append_assoc]
  rfl

private theorem ofNodes_iff {l} {x : Place d k} {s : Tree k} : Tree.ofNodes l x = some s ↔ window l x = s.nodes := by
  induction s with
  | leaf node =>
    have : window l x = [l[x.position]?.join] := by simp [window, Place.position]
    rw [this, Tree.ofNodes, Tree.nodes]
    split <;> cases node <;> simp [*]
  | @parent k node left right a b =>
    have split : window l x = (Tree.parent node left right).nodes ↔ window l x.left = left.nodes ∧
        l[x.position]?.join = node.map (⟨.parent, ·⟩) ∧ window l x.right = right.nodes := by
      rw [window_succ, Tree.nodes, List.append_assoc, List.append_assoc]
      exact ⟨fun h => by simpa using List.append_inj h (by simp [window, left.length_nodes]), by simp +contextual⟩
    rw [split, ← a, ← b, Tree.ofNodes]
    cases Tree.ofNodes l x.left <;> cases Tree.ofNodes l x.right <;> simp
    split <;> cases node <;> simp [and_left_comm, *]

private theorem window_root (l) : window l (.root : Place d d) = (List.range (2 ^ (d + 1) - 1)).map (l[·]?.join) := by
  simp [window, Place.index, List.range_eq_range']

private theorem window_root_append {l : List (Option Node)} (h : l.length ≤ 2 ^ (d + 1) - 1) :
    window l (.root : Place d d) = l ++ .replicate (2 ^ (d + 1) - 1 - l.length) none := by
  refine List.ext_getElem (by simp [window_root]; omega) fun i _ _ => ?_
  by_cases e : i < l.length <;> simp [window_root, List.getElem_append, e]

/-- 12.4.3.3: the array of a tree gives the tree back. -/
theorem Tree.ofNodes_nodes (t : Tree d) (x : Place d k) : ofNodes t.nodes x = some (t.subtree x) := by
  have below {k} {P : Place d (k + 1)} {s} (h : ofNodes t.nodes P = some s) :
      ofNodes t.nodes P.left = some s.left ∧ ofNodes t.nodes P.right = some s.right := by
    rw [ofNodes] at h
    cases a : ofNodes t.nodes P.left <;> cases b : ofNodes t.nodes P.right <;> simp [a, b] at h
    split at h <;> cases h <;> exact ⟨rfl, rfl⟩
  induction x with
  | root => exact ofNodes_iff.2 (by simp [window_root_append (Nat.le_of_eq t.length_nodes), t.length_nodes, subtree])
  | left _ ih => exact (below ih).1
  | right _ ih => exact (below ih).2

/-- 12.4.3.3: the entry at the position of a node is its value. -/
theorem Tree.nodes_position (t : Tree d) : (∀ L, t.nodes[Place.position L]?.join = (t.leafNode L).map (⟨.leaf, ·⟩)) ∧
    ∀ (P : Place d (k + 1)), t.nodes[P.position]?.join = (t.parentNode P).map (⟨.parent, ·⟩) := by
  refine ⟨fun L => ?_, fun P => ?_⟩
  · have := t.ofNodes_nodes L
    rw [ofNodes] at this; unfold leafNode
    generalize t.subtree _ = s at this ⊢
    split at this <;> cases this <;> simp [*]
  · have := t.ofNodes_nodes P
    rw [ofNodes, ofNodes_nodes, ofNodes_nodes] at this; unfold parentNode
    dsimp only [Option.bind_eq_bind, Option.bind_some] at this
    generalize t.subtree P = s at this ⊢
    split at this <;> cases this <;> simp [*]

private def trim (l : List (Option Node)) := (l.reverse.dropWhile (·.isNone)).reverse

private theorem trim_append {l : List (Option Node)} (h : l.getLast?.join.isSome) (n) :
    trim (l ++ .replicate n none) = l := by
  rw [trim, List.reverse_append, List.dropWhile_append_of_pos (by simp), ← List.head?_reverse] at *
  rw [← List.reverse_reverse l]
  generalize l.reverse = r at *
  rcases r with _ | ⟨_ | _, _⟩ <;> simp_all

private theorem read_tree {X r : Bytes} {t : RatchetTree} : read X = some (t, r) ↔ ∃ l : List (Option Node),
    read X = some (l, r) ∧ l.getLast?.join.isSome ∧ t.d = l.length.log2 ∧
      t.tree.nodes = l ++ .replicate (2 ^ (t.d + 1) - 1 - l.length) none := by
  show (_ >>= _ : Reader _) X = _ ↔ _
  have le (l : List (Option Node)) : l.length ≤ 2 ^ (l.length.log2 + 1) - 1 := Nat.le_sub_one_of_lt Nat.lt_log2_self
  have guard_eq_some {p : Prop} [Decidable p] {u X r} : (guard p : Reader Unit) X = some (u, r) ↔ p ∧ X = r := by
    by_cases h : p <;> simp [guard, h, pure_eq_some]; nofun
  simp only [bind_eq_some, pure_eq_some, lift_eq_some, guard_eq_some, ofNodes_iff, window_root_append (le _)]
  constructor
  · rintro ⟨l, _, a, _, _, ⟨b, rfl⟩, _, _, ⟨c, rfl⟩, rfl, rfl⟩
    exact ⟨l, a, b, rfl, c.symm⟩
  · obtain ⟨t⟩ := t
    rintro ⟨l, a, b, rfl, c⟩
    exact ⟨l, _, a, (), _, ⟨b, rfl⟩, _, _, ⟨c.symm, rfl⟩, rfl, rfl⟩

/-- 12.4.3.3: the receiver accepts only what the sender of that tree writes. -/
theorem write_decode_tree {X : Bytes} {t : RatchetTree} (h : decode RatchetTree X = some t) : write t = some X := by
  obtain ⟨l, a, b, -, c⟩ := read_tree.1 (decode_eq_some.1 h)
  show write (trim t.tree.nodes) = _
  rw [c, trim_append b]
  exact write_decode (decode_eq_some.2 a)

/-- 12.4.3.3: the receiver adds the minimum number of blank values. -/
theorem decode_tree_least {X : Bytes} {t : RatchetTree} (h : decode RatchetTree X = some t) :
    ∃ l n, decode (List (Option Node)) X = some l ∧ t.tree.nodes = l ++ .replicate n none ∧
      ∀ d, l.length ≤ 2 ^ (d + 1) - 1 ↔ t.d ≤ d := by
  obtain ⟨l, a, b, e, c⟩ := read_tree.1 (decode_eq_some.1 h)
  refine ⟨l, _, decode_eq_some.2 a, c, fun d => ?_⟩
  have : l.length ≠ 0 := by rintro h; simp [List.length_eq_zero_iff.1 h] at b
  have := Nat.two_pow_pos (d + 1)
  rw [e, ← Nat.lt_succ_iff (m := l.length.log2), Nat.log2_lt ‹_›, Nat.succ_eq_add_one]; omega

/-- 12.4.3.3: a tree is recovered if its root or a node to the right of it is not blank. -/
theorem decode_write_tree {X : Bytes} {t : RatchetTree} (h : write t = some X)
    (full : ∃ x ∈ t.tree.nodes.drop (2 ^ t.d - 1), x.isSome) : decode RatchetTree X = some t := by
  obtain ⟨n, e⟩ : ∃ n, t.tree.nodes = trim t.tree.nodes ++ .replicate n none := by
    refine ⟨(t.tree.nodes.reverse.takeWhile (·.isNone)).length, List.reverse_inj.1 ?_⟩
    rw [trim, List.reverse_append, List.reverse_reverse, List.reverse_replicate,
      ← List.eq_replicate_iff.2 ⟨rfl, fun x h => by simpa using List.all_eq_true.1 List.all_takeWhile x h⟩,
      List.takeWhile_append_dropWhile]
  have last := List.head?_dropWhile_not (·.isNone) t.tree.nodes.reverse
  have length := congrArg List.length e
  have := Nat.two_pow_pos t.d
  have long : 2 ^ t.d ≤ (trim t.tree.nodes).length := Nat.le_of_not_lt fun short => by
    obtain ⟨x, mem, some⟩ := full
    rw [e, List.drop_append, List.drop_of_length_le (by omega)] at mem
    simp [List.eq_of_mem_replicate (List.mem_of_mem_drop mem)] at some
  rw [t.tree.length_nodes, List.length_append, List.length_replicate] at length
  refine decode_eq_some.2 (read_tree.2 ⟨_, decode_eq_some.1 (decode_write h), ?_, ?_, ?_⟩)
  · rw [List.getLast?_reverse]
    rw [trim, List.length_reverse] at long
    generalize List.dropWhile _ _ = r at long last ⊢
    rcases r with _ | ⟨_ | _, _⟩ <;> simp at long last ⊢
  · exact ((Nat.log2_eq_iff (by omega)).2 ⟨long, by omega⟩).symm
  · exact e.trans (congrArg (_ ++ List.replicate · none) (by change _ = _ - (trim _).length; omega))

/-! ## What is hashed, signed or expanded determines its fields -/

section
variable {X : Bytes} {l m : List (Option Bytes)}

private theorem peel_write [Lawful T] {a b : T} (h : struct (write a :: l) = some X)
    (h' : struct (write b :: m) = some X) : a = b ∧ ∃ Y, struct l = some Y ∧ struct m = some Y := by
  obtain ⟨_, _, p, q, rfl⟩ := struct_cons.1 h
  obtain ⟨_, _, p', q', e⟩ := struct_cons.1 h'
  obtain ⟨rfl, rfl⟩ := write_append_injective p p' e
  exact ⟨rfl, _, q, q'⟩

private theorem uint_injective {w a b x} (h : uint w a = some x) (h' : uint w b = some x) : a = b := by
  unfold uint at h h'; split at h <;> split at h' <;> cases h <;> simpa [eq_comm] using congrArg (·.map BitVec.toNat) h'

private theorem peel_uint {w a b} [Syntax (BitVec w)] [Lawful (BitVec w)]
    (h : struct ((uint w a >>= write) :: l) = some X) (h' : struct ((uint w b >>= write) :: m) = some X) :
    a = b ∧ ∃ Y, struct l = some Y ∧ struct m = some Y := by
  cases p : uint w a <;> cases p' : uint w b <;> rw [p] at h <;> rw [p'] at h' <;>
    try simp [struct_cons] at h h'; done
  obtain ⟨rfl, rest⟩ := peel_write h h'
  exact ⟨uint_injective p p', rest⟩

private theorem struct_one {a : Option Bytes} : struct [a] = a := by cases a <;> simp [struct]

/-- Takes `n` equal fields from the front of the two structures `h` and `h'`. -/
local macro "peel " n:num h:ident h':ident : tactic =>
  `(tactic| iterate $n
    (have p := peel_write $h $h'; clear $h $h'; obtain ⟨e, _, $h:ident, $h':ident⟩ := p; subst e))

/-- 5.1.2. -/
theorem SignContent_injective {L L' C C'} (h : SignContent L C = some X) (h' : SignContent L' C' = some X) :
    L = L' ∧ C = C' := by
  obtain ⟨e, _, h, h'⟩ := peel_write h h'
  exact ⟨List.append_cancel_left e, (peel_write h h').1⟩

/-- 5.1.3. -/
theorem EncryptContext_injective {L L' C C'} (h : EncryptContext L C = some X) (h' : EncryptContext L' C' = some X) :
    L = L' ∧ C = C' := SignContent_injective h h'

/-- 5.2. -/
theorem RefHashInput_injective {L L' v v'} (h : RefHashInput L v = some X) (h' : RefHashInput L' v' = some X) :
    L = L' ∧ v = v' := by
  peel 2 h h'; exact ⟨rfl, rfl⟩

/-- 8. -/
theorem KDFLabel_injective {L L' C C' n n'} (h : KDFLabel L C n = some X) (h' : KDFLabel L' C' n' = some X) :
    L = L' ∧ C = C' ∧ n = n' := by
  obtain ⟨_, p, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, p', h'⟩ := Option.bind_eq_some_iff.1 h'
  obtain ⟨rfl, _, h, h'⟩ := peel_write h h'
  exact ⟨(SignContent_injective h h').1, (SignContent_injective h h').2, uint_injective p p'⟩

/-- 7.2. -/
theorem LeafNodeTBS_injective {x y : LeafNode} {g g' i i'} (h : LeafNodeTBS x g i = some X)
    (h' : LeafNodeTBS y g' i' = some X) :
    { x with signature := y.signature } = y ∧ (x.leaf_node_source ≠ .key_package → g = g' ∧ i = i') := by
  obtain ⟨_, _, _, _, source, _, _, _⟩ := x
  cases y
  dsimp only [LeafNodeTBS] at h h'
  peel 7 h h'
  refine ⟨rfl, fun ne => ?_⟩
  rw [struct_one] at h h'
  cases source <;> first | exact absurd rfl ne | (peel 1 h h'; exact ⟨rfl, (peel_uint h h').1⟩)

/-- 10. -/
theorem KeyPackageTBS_injective {x y : KeyPackage} (h : KeyPackageTBS x = some X) (h' : KeyPackageTBS y = some X) :
    { x with signature := y.signature } = y := by
  cases x; cases y
  dsimp only [KeyPackageTBS] at h h'
  peel 5 h h'; rfl

/-- 12.4.3. -/
theorem GroupInfoTBS_injective {x y : GroupInfo} (h : GroupInfoTBS x = some X) (h' : GroupInfoTBS y = some X) :
    { x with signature := y.signature } = y := by
  cases x; cases y
  dsimp only [GroupInfoTBS] at h h'
  peel 4 h h'; rfl

/-- 6.1. -/
theorem FramedContentTBS_injective {w w' x y c c'} (h : FramedContentTBS w x c = some X)
    (h' : FramedContentTBS w' y c' = some X) :
    w = w' ∧ x = y ∧ (x.sender.sender_type ∈ [.member, .new_member_commit] → c = c') := by
  dsimp only [FramedContentTBS] at h h'
  obtain ⟨_, _, g, g'⟩ := peel_write h h'
  peel 2 g g'
  refine ⟨rfl, rfl, fun mem => ?_⟩
  rw [struct_one] at g g'
  split at g <;> simp_all <;> exact write_injective g g'

/-- 7.8: the input for a leaf is not the input for a parent. -/
theorem TreeHashInput_injective {t t' s s'} (h : TreeHashInput t s = some X) (h' : TreeHashInput t' s' = some X) :
    t = t' ∧ ∃ Y, s = some Y ∧ s' = some Y := by
  simpa only [struct_one] using peel_write h h'

/-- 7.8. -/
theorem LeafNodeHashInput_injective {i i' x y} (h : LeafNodeHashInput i x = some X)
    (h' : LeafNodeHashInput i' y = some X) : i = i' ∧ x = y := by
  obtain ⟨rfl, _, h, h'⟩ := peel_uint h h'
  exact ⟨rfl, (peel_write h h').1⟩

/-- 7.8. -/
theorem ParentNodeHashInput_injective {x y a a' b b'} (h : ParentNodeHashInput x a b = some X)
    (h' : ParentNodeHashInput y a' b' = some X) : x = y ∧ a = a' ∧ b = b' := by
  peel 3 h h'; exact ⟨rfl, rfl, rfl⟩

/-- 7.9. -/
theorem ParentHashInput_injective {a a' b b' c c'} (h : ParentHashInput a b c = some X)
    (h' : ParentHashInput a' b' c' = some X) : a = a' ∧ b = b' ∧ c = c' := by
  peel 3 h h'; exact ⟨rfl, rfl, rfl⟩

/-- 8.4. -/
theorem PSKLabel_injective {id id' i i' n n'} (h : PSKLabel id i n = some X) (h' : PSKLabel id' i' n' = some X) :
    id = id' ∧ i = i' ∧ n = n' := by
  peel 1 h h'
  obtain ⟨rfl, _, h, h'⟩ := peel_uint h h'
  exact ⟨rfl, rfl, (peel_uint h h').1⟩

/-- 8.2. -/
theorem ConfirmedTranscriptHashInput_injective {w w' x y s s'} (h : ConfirmedTranscriptHashInput w x s = some X)
    (h' : ConfirmedTranscriptHashInput w' y s' = some X) : w = w' ∧ x = y ∧ s = s' := by
  peel 3 h h'; exact ⟨rfl, rfl, rfl⟩

/-- 6.3.1. -/
theorem PrivateContentAAD_injective {g g' e e' t t' a a'} (h : PrivateContentAAD g e t a = some X)
    (h' : PrivateContentAAD g' e' t' a' = some X) : g = g' ∧ e = e' ∧ t = t' ∧ a = a' := by
  peel 4 h h'; exact ⟨rfl, rfl, rfl, rfl⟩

/-- 8.2: the AuthenticatedContent of a Commit is split into the inputs of the two hashes. -/
theorem write_commit_split (w : WireFormat) (x : FramedContent) (auth : FramedContentAuthData x.content_type)
    (h : x.content_type = .commit) : write (AuthenticatedContent.mk w x auth) =
      struct [ConfirmedTranscriptHashInput w x auth.signature, InterimTranscriptHashInput (h ▸ auth).select] := by
  obtain ⟨_, _, _, _, _, _⟩ := x
  cases h
  show struct [write w, _, struct [write auth.signature, write (T := MAC) auth.select]] = _
  simp only [ConfirmedTranscriptHashInput, InterimTranscriptHashInput]
  generalize write w = a, write (FramedContent.mk ..) = b, write auth.signature = c, write (T := MAC) auth.select = e
  cases a <;> cases b <;> cases c <;> cases e <;> simp [struct]

end

end Standards.Rfc9420
