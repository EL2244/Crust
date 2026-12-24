import Standards.X690.Lemmas
import Theorems.Rfc8017Second.Keys

/-! The encoding rules of the second text agree with `Standards.X690` on the values that both have. -/
namespace Standards.Rfc8017Second

def OID.up (o : OID) : X690.OID := o.X :: o.Y :: o.arcs

mutual
def Value.up : Value → X690.Value
  | .integer i => .integer i
  | .octetString X => .octetString X
  | .null => .null
  | .oid o => .oid o.up
  | .sequence vs => .sequence (Value.upAll vs)
  | .explicit t v => .tagged t v.up
def Value.upAll : List Value → List X690.Value
  | [] => []
  | v :: vs => v.up :: Value.upAll vs
end

namespace Agree

@[simp] theorem upAll (vs : List Value) : Value.upAll vs = vs.map (·.up) := by
  induction vs <;> simp_all [Value.upAll]

@[simp] theorem OID.up_inj {a b : OID} : a.up = b.up ↔ a = b := by
  cases a; cases b; simp [OID.up, Fin.ext_iff]

mutual
theorem Value.up_inj : (a b : Value) → a.up = b.up → a = b
  | .integer _, b | .octetString _, b | .null, b | .oid _, b => by cases b <;> simp [Value.up]
  | .sequence vs, b => by cases b <;> simp [Value.up, -upAll]; exact Value.upAll_inj vs _
  | .explicit _ v, b => by cases b <;> simp [Value.up]; exact fun e h => ⟨e, Value.up_inj v _ h⟩
theorem Value.upAll_inj : (a b : List Value) → Value.upAll a = Value.upAll b → a = b
  | [], b => by cases b <;> simp
  | v :: vs, b => by
    cases b <;> simp [Value.upAll, -upAll]; exact fun e h => ⟨Value.up_inj v _ e, Value.upAll_inj vs _ h⟩
end

theorem OID.child (o : OID) (a : Nat) : o.up ++ [a] = (o.child a).up := rfl

theorem oidContents (o : OID) :
    X690.oidContents o.up = some (((o.X * 40 + o.Y) :: o.arcs).flatMap (X690.subidentifier ·)) :=
  if_yes ⟨by omega, fun h => by have := o.h (by simp [Fin.lt_def]; omega); omega⟩ _ _

/-- A list that has an encoding is an identifier of the second text. -/
theorem OID.onto {l : X690.OID} (h : (X690.oidContents l).isSome) : ∃ o : OID, o.up = l := by
  unfold X690.oidContents at h; split at h
  · split at h
    · exact ⟨⟨⟨_, by omega⟩, _, _, by simp [Fin.lt_def]; omega⟩, rfl⟩
    · cases h
  · cases h

private theorem OS2IP_inj {X Y : Bytes} (hl : X.length = Y.length)
    (h : Rfc8017Second.OS2IP X = Rfc8017Second.OS2IP Y) : X = Y := by
  have (X Y : Bytes) (hl : X.length = Y.length) (h : natOfBytesLE X = natOfBytesLE Y) : X = Y := by
    induction X generalizing Y with
    | nil => exact (List.eq_nil_of_length_eq_zero hl.symm).symm
    | cons a X ih =>
      obtain _ | ⟨b, Y⟩ := Y
      · cases hl
      have h : a.toNat + 256 * natOfBytesLE X = b.toNat + 256 * natOfBytesLE Y := h
      have := a.isLt; have := b.isLt
      rw [ih Y (by simpa using hl) (by omega), BitVec.eq_of_toNat_eq (x := a) (y := b) (by omega)]
  exact List.reverse_inj.1 (this _ _ (by simpa) h)

private theorem unsigned_spec (n : Nat) : Rfc8017Second.OS2IP (X690.unsigned n) = n ∧ 0 < (X690.unsigned n).length ∧
    ∀ k, (X690.unsigned n).length ≤ k + 1 ↔ n < 256 ^ (k + 1) := by
  fun_induction X690.unsigned n with
  | case1 n h =>
    refine ⟨by simp [Rfc8017Second.OS2IP, natOfBytesBE, natOfBytesLE]; omega, by simp, fun k => ?_⟩
    have := Nat.pow_pos (a := 256) (n := k) (by omega)
    simp; omega
  | case2 n h ih =>
    refine ⟨by rw [OS2IP_append, ih.1]; simp; omega, by simp, fun k => ?_⟩
    cases k with
    | zero => have := ih.2.1; rw [List.length_append, List.length_singleton]; omega
    | succ k => have := ih.2.2 k; simp [Nat.pow_succ _ (k + 1)]; omega

private theorem octetLength_le {n k : Nat} (h : n ≠ 0) : Rfc8017Second.octetLength n ≤ k ↔ n < 256 ^ k := by
  rw [show 256 = 2 ^ 8 from rfl, ← Nat.pow_mul, ← Nat.log2_lt h]
  simp [Rfc8017Second.octetLength, Rfc8017Second.bitLength, ceilDiv, h]; omega

theorem unsigned {n : Nat} (h : n ≠ 0) :
    some (X690.unsigned n) = (Rfc8017Second.I2OSP n (Rfc8017Second.octetLength n)).map (·.toList) := by
  obtain ⟨h1, h2, h3⟩ := unsigned_spec n
  have hk := (octetLength_le h).1 (Nat.le_refl _)
  have h0 := mt (octetLength_le (k := 0) h).1 (by omega)
  have : (X690.unsigned n).length = Rfc8017Second.octetLength n := by
    have a := (h3 (Rfc8017Second.octetLength n - 1)).2 (by rwa [Nat.sub_add_cancel (by omega)])
    have b := (octetLength_le h).2 ((h3 ((X690.unsigned n).length - 1)).1 (by omega))
    omega
  obtain ⟨X, hX⟩ : ∃ X, Rfc8017Second.I2OSP n (Rfc8017Second.octetLength n) = some X := ⟨_, dif_no (by omega) _ _⟩
  rw [hX, OS2IP_inj (Y := X.toList) (by simpa) (h1.trans (OS2IP_I2OSP hX).symm)]; rfl

theorem lengthOctets : X690.lengthOctets = lengthOctets := by
  funext n
  unfold X690.lengthOctets Rfc8017Second.lengthOctets
  split
  · simp [BitVec.ofNatLT_eq_ofNat]
  obtain ⟨X, hX, e⟩ := Option.map_eq_some_iff.1 (unsigned (n := n) (by omega)).symm
  simp [← e, hX, BitVec.ofNatLT_eq_ofNat, BitVec.ofNat_add]

theorem encoding : X690.encoding = encoding := by
  funext id C; rw [X690.encoding, lengthOctets]; rfl

theorem integerOctets (i : Int) : X690.twosComplement i = integerOctets i := by
  fun_induction X690.twosComplement i with
  | case1 i h => rw [Rfc8017Second.integerOctets, if_yes (by omega)]
  | case2 i h ih => rw [Rfc8017Second.integerOctets, if_no (by omega), ih]

theorem subidentifier (x : Nat) (b : Byte) (hb : b = 0 ∨ b = 0x80) : X690.subidentifier x b = subidentifier x b := by
  have octet : ∀ b : Byte, b = 0 ∨ b = 0x80 → ∀ y : Fin 128, b + .ofNat 8 y = b ||| .ofNat 8 y := by decide +kernel
  fun_induction X690.subidentifier x b with
  | case1 x b h =>
    rw [Rfc8017Second.subidentifier, if_yes h, ← octet b hb, show (x mod 128).val = x by simp; omega]
  | case2 x b h ih =>
    rw [Rfc8017Second.subidentifier, if_no h, ← octet b hb, show (x mod 128).val = x % 128 by simp; omega, ih (.inr rfl)]

mutual
theorem Value.encode : (v : Value) → v.up.encode = v.encode
  | .integer i => by simp [X690.Value.encode, Value.up, X690.Value.contents, encoding, integerOctets]; rfl
  | .octetString _ | .null => by simp [X690.Value.encode, Value.up, X690.Value.contents, encoding]; rfl
  | .oid o => by
    simp only [X690.Value.encode, Value.up, X690.Value.contents, encoding, oidContents, subidentifier _ _ (.inl rfl)]; rfl
  | .sequence vs => by
    simp only [X690.Value.encode, Value.up, X690.Value.contents, encoding, Value.encodeAll vs]; rfl
  | .explicit t v => by
    rw [Rfc8017Second.Value.encode, ← Value.encode v, BitVec.ofNatLT_eq_ofNat, BitVec.ofNat_add, ← encoding]
    simp [X690.Value.encode, Value.up, X690.Value.contents, X690.Value.identifier, X690.encodeAll, Option.bind_assoc]

theorem Value.encodeAll : (vs : List Value) → X690.encodeAll (Value.upAll vs) = Value.encodeAll vs
  | [] => rfl
  | v :: vs => by
    rw [Rfc8017Second.Value.encodeAll, ← Value.encode v, ← Value.encodeAll vs]
    simp [Value.upAll, X690.encodeAll, X690.Value.encode, Option.bind_assoc]
end

/-- Elements of the two texts with one value have one encoding. -/
theorem DER {α β : Type} [X690.Syntax α] [Syntax β] {a : α} {b : β} (h : X690.value a = (Syntax.value b).up) :
    X690.encode a = DER b := by rw [X690.encode, h, Value.encode]; rfl

/-- Such elements are decoded from the same string. -/
theorem decode {α β : Type} [X690.Syntax α] [X690.Lawful α] [Syntax β] [Lawful β] {a : α} {b : β} {X : Bytes}
    (h : X690.value a = (Syntax.value b).up) : X690.decode X = some a ↔ decode β X = some b := by
  rw [X690.decode_eq_some, decode_eq_some, DER h]

theorem component {α : Type} [Syntax α] [Lawful α] [DecidableEq α] (t : Fin 31) (d a : α) :
    X690.withDefault t (Syntax.value d).up (Syntax.value a).up = (component t d a).map (·.up) := by
  have inj : Syntax.value a = Syntax.value d → a = d := fun e => by
    simpa [Lawful.ofValue_value] using congrArg (Syntax.ofValue (α := α)) e
  by_cases h : a = d
  · simp [X690.withDefault, Rfc8017Second.component, h]
  · simp [X690.withDefault, Rfc8017Second.component, h, mt (fun e => inj (Value.up_inj _ _ e)) h, Value.up]

end Agree
end Standards.Rfc8017Second
