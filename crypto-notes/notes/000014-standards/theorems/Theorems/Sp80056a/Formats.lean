import Theorems.X690
import Theorems.Sp80056a.Conversions

/-! 5.2, 5.8.2, 5.9 and the formats of `MacData` in section 6. -/
namespace Standards.Sp80056a
open Sp80056c
variable {μ L : ℕ}
set_option exponentiation.threshold 2040

/-! ## FixedInfo -/

/-- What a protocol specifies of an item: its format and the length of its fixed-length part. -/
def Item.format : Item → Bool × ℕ
  | fixed x => (false, x.length)
  | counted x => (true, x.w)

/-- What a protocol specifies of `FixedInfo`. -/
def Concatenation.format (c : Concatenation) : List (List (Bool × ℕ)) :=
  [c.AlgorithmID, c.PartyUInfo, c.PartyVInfo, c.SuppPubInfo.map .counted, c.SuppPrivInfo.map .counted].map (·.map Item.format)

theorem Item.bits_injective {a b : Item} {X Y : Bits} (f : a.format = b.format) (e : a.bits ++ X = b.bits ++ Y) :
    a = b ∧ X = Y := by
  rcases a with a | ⟨w, a, ha⟩ <;> rcases b with b | ⟨v, b, hb⟩ <;> simp only [format, Prod.mk.injEq] at f
  · simpa [bits] using List.append_inj e f.2
  · simp at f
  · simp at f
  obtain ⟨-, rfl⟩ := f
  simp only [bits, Counted.bits, List.append_assoc] at e
  obtain ⟨e₁, e₂⟩ := List.append_inj e (by simp)
  have l : a.length = b.length := by rw [← int_binary a.length w ha, e₁, int_binary]
  obtain ⟨e₃, rfl⟩ := List.append_inj e₂ (by simp [l])
  simp [bitsOfBytesMsb_injective e₃]

private theorem items_injective : ∀ {a b : List Item} {X Y : Bits}, a.map Item.format = b.map Item.format →
    a.flatMap Item.bits ++ X = b.flatMap Item.bits ++ Y → a = b ∧ X = Y
  | [], [], _, _, _, e => ⟨rfl, e⟩
  | x :: a, y :: b, _, _, f, e => by
    simp only [List.map_cons, List.cons.injEq, List.flatMap_cons, List.append_assoc] at f e
    obtain ⟨rfl, e'⟩ := Item.bits_injective f.1 e
    simpa using items_injective f.2 e'

/-- 5.8.2.1.1: the representation is unambiguous. -/
theorem Concatenation.FixedInfo_injective {c d : Concatenation} (f : c.format = d.format)
    (e : c.FixedInfo = d.FixedInfo) : c = d := by
  have counted (l : List Counted) : l.flatMap Counted.bits = (l.map .counted).flatMap Item.bits := by
    simp [List.flatMap_map, Item.bits]
  have inj : Function.Injective (List.map Item.counted) := List.map_injective_iff.2 fun _ _ => Item.counted.inj
  simp only [format, List.map_cons, List.cons.injEq] at f
  simp only [FixedInfo, List.append_assoc, counted] at e
  obtain ⟨e₁, e⟩ := items_injective f.1 e
  obtain ⟨e₂, e⟩ := items_injective f.2.1 e
  obtain ⟨e₃, e⟩ := items_injective f.2.2.1 e
  obtain ⟨e₄, e⟩ := items_injective f.2.2.2.1 e
  obtain ⟨e₅, -⟩ := items_injective (X := []) (Y := []) f.2.2.2.2.1 (by simpa using e)
  have := inj e₄; have := inj e₅
  cases c; cases d; simp_all

/-- 5.8.2.1.2: the encoding determines the sequence of subfields, but not which of the optional ones is absent. -/
theorem ASN1.FixedInfo_injective {a U V a' U' V' : X690.Value} {x y x' y' X}
    (e : FixedInfo a U V x y = some X) (e' : FixedInfo a' U' V' x' y' = some X) :
    (a, U, V) = (a', U', V') ∧ x.toList ++ y.toList = x'.toList ++ y'.toList := by
  simp only [FixedInfo, Option.map_eq_some_iff] at e e'
  obtain ⟨B, e, rfl⟩ := e
  obtain ⟨B', e', h⟩ := e'
  obtain rfl := bitsOfBytesMsb_injective h
  have := ((X690.Value.decode_iff ..).2 e).symm.trans ((X690.Value.decode_iff ..).2 e')
  simpa [and_assoc] using this

theorem ASN1.FixedInfo_optional (a U V x : X690.Value) : FixedInfo a U V (some x) none = FixedInfo a U V none (some x) := rfl

/-! ## Key confirmation -/

/-- 5.9.1, 5.9.2: the strings are in ASCII. -/
theorem message_strings : [KC_1_U, KC_1_V, KC_2_U, KC_2_V].map (·.toList.map (·.toNat)) =
    ["KC_1_U", "KC_1_V", "KC_2_U", "KC_2_V"].map (·.toList.map (·.toNat)) := by decide

/-- `MacData` determines its first component, so that the two directions never have the same data. -/
theorem MacData_string {s s' : Vector Byte 6} {P R a b P' R' a' b' t t'}
    (e : MacData s P R a b t = MacData s' P' R' a' b' t') : s = s' := by
  simp only [MacData, List.append_assoc] at e
  exact Vector.toList_inj.1 (bitsOfBytesMsb_injective (List.append_inj e (by simp)).1)

/-- 5.9.1, step 3. -/
theorem parse_eq (DKM : Vector Bool (μ + L)) : (parse DKM).1 ++ (parse DKM).2 = DKM :=
  Vector.toList_inj.1 (by simp [parse, MSB, LSB, List.take_of_length_le (l := DKM.toList.drop μ)])

/-- 5.2.1. -/
theorem MacTag_eq (M : MACAlgorithm μ) (n K X h) : (MacTag M n K X h).toList = (M.MAC K X h.2.2).toList.take n := by
  rw [MacTag, Vector.toList_cast]; simp [T, h.2.1]

/-- 5.2.2, 5.9.1: the recipient accepts the provider's tag for the same values, and no other. -/
theorem receive_eq_some_iff (M : MACAlgorithm μ) (n) (DKM : Vector Bool (μ + L)) (X tag h KeyData) :
    receive M n DKM X tag h = some KeyData ↔ tag = provide M n DKM X h ∧ KeyData = (parse DKM).2 := by
  simp [receive, provide, verifyMacTag, eq_comm]

section
variable (U V NU NV : Bits) (PU PV t : Bytes)

theorem C2e2s.eq : unilateralU U V PU PV t = MacData KC_1_U U V (bits PU) (bits PV) t ∧
    unilateralV U V PU PV t = MacData KC_1_V V U (bits PV) (bits PU) t ∧
    bilateralU U V PU PV t = MacData KC_2_U U V (bits PU) (bits PV) t ∧
    bilateralV U V PU PV t = MacData KC_2_V V U (bits PV) (bits PU) t := ⟨rfl, rfl, rfl, rfl⟩

theorem C1e2s.eq : unilateralU U V PU NV t = MacData KC_1_U U V (bits PU) NV t ∧
    unilateralV U V PU t = MacData KC_1_V V U [] (bits PU) t ∧
    bilateralU U V PU NV t = MacData KC_2_U U V (bits PU) NV t ∧
    bilateralV U V PU NV t = MacData KC_2_V V U NV (bits PU) t := ⟨rfl, rfl, rfl, rfl⟩

theorem C1e1s.eq : unilateralV U V PU t = MacData KC_1_V V U [] (bits PU) t := rfl

theorem C0e2s.eq : unilateralU U V NU NV t = MacData KC_1_U U V NU NV t ∧
    unilateralV U V NU t = MacData KC_1_V V U [] NU t ∧
    bilateralU U V NU NV t = MacData KC_2_U U V NU NV t ∧
    bilateralV U V NU NV t = MacData KC_2_V V U NV NU t := ⟨rfl, rfl, rfl, rfl⟩
end

/-- 5.9.3: a key of 512 bits is never longer than a block. It is as long for three hash functions. -/
theorem key_le_block (hash : ApprovedHash) : 512 ≤ 8 * hash.B ∧ ∀ H ∈ [SHA_1, SHA_224, SHA_256], 512 = 8 * H.B :=
  ⟨by have := hash.sizes; omega, by simp [SHA_1, SHA_224, SHA_256]⟩

/-- Table 5: KMAC supports the strengths of Table 3 of SP 800-56C, up to the length of the key. -/
theorem KMAC_supports (v μ n S) (h : μ ≤ 512 ∧ n ≤ 2 ^ 2040 - 1 ∧ S.length < 2 ^ 2040) (s) :
    (KMAC v μ n S h).supports s = (decide (s ≤ μ) && KMAC.supports v s) := by
  cases v <;> simp [KMAC, KMAC.supports, supports]

/-- 5.9.3: no row of Table 5 supports a strength above the length of the key, so that `selectable` looks at all. -/
theorem selectable_iff {M : MACAlgorithm μ} (h : ∀ s, M.supports s → s ≤ μ) (t) :
    M.selectable t ↔ ∃ s, t ≤ s ∧ M.supports s := by
  simp only [MACAlgorithm.selectable, decide_eq_true_eq]; grind

theorem supports_le (s) : (∀ H μ h, (HMAC H μ h).supports s → s ≤ μ) ∧ (∀ v μ n S h, (KMAC v μ n S h).supports s → s ≤ μ) ∧
    ∀ n AES, (CMAC (n := n) AES).supports s → s ≤ 8 * n := by
  simp +contextual [HMAC, KMAC, CMAC, supports]

namespace Subcategory
variable (c : Subcategory)

/-- 5.9.1, last paragraph, and 6.1.2.3. -/
theorem unilateral_iff (P) : c.unilateral P ↔ c ∈ [C2e2s, C1e2s, C0e2s] ∨ c = C1e1s ∧ P = .V := by
  cases c <;> cases P <;> simp [unilateral, static]

/-- 5.9.2, last paragraph. -/
theorem bilateral_iff : c.bilateral ↔ c ∈ [C2e2s, C1e2s, C0e2s] := by cases c <;> simp [bilateral, static]

/-- 5.4: the schemes in which a recipient has to supply a nonce. -/
theorem nonce_iff : (c.unilateral .V ∧ c.nonce .U ↔ c = C0e2s) ∧ (c.unilateral .U ∧ c.nonce .V ↔ c ∈ [C1e2s, C0e2s]) := by
  cases c <;> simp [unilateral, nonce, static, ephemeral]

/-- 5.4, 5.9.1: where a party can be the recipient, the two clauses ask for the same nonce. -/
theorem requiresNonce_eq : (c.unilateral .V → c.requiresNonce .U true = c.nonce .U) ∧
    (c.unilateral .U → c.requiresNonce .V true = c.nonce .V) := by
  cases c <;> simp [unilateral, requiresNonce, nonce, static, ephemeral]

/-- Table 23: with the nonce, a party obtains key confirmation where the other can provide it. -/
theorem obtains_KC (MQV) : c.obtains MQV true .KC .U = c.unilateral .V ∧ c.obtains MQV true .KC .V = c.unilateral .U := by
  cases c <;> simp [obtains, unilateral, static]

/-- 3.2: the numbers `i` and `j` in `C(ie, js)`. -/
theorem numbers : [C2e2s, C2e0s, C1e2s, C1e1s, C0e2s].map
    (fun c => ([Party.U, .V].countP c.ephemeral, [Party.U, .V].countP c.static)) = [(2, 2), (2, 0), (1, 2), (1, 1), (0, 2)] := rfl

end Subcategory

/-- 5.7 and Table 8 agree. -/
theorem Primitive.mem_schemes (p : Primitive) (S : Scheme) : S ∈ p.schemes ↔ S.classification.2 = p := by
  cases p <;> cases S <;> simp [schemes, Scheme.classification]
end Standards.Sp80056a
