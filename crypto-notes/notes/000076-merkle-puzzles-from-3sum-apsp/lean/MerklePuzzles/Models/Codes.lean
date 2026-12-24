import MerklePuzzles.Models.Reading

/-!
# Messages as strings of bits

The parties exchange tables of field elements, and the statements ask for strings of bits. Every string must decode to
something, since Bob's circuit is defined on all strings.
-/

noncomputable section
namespace MerklePuzzles

variable [Scale] [Model] {J X Y : ℕ → Type} [∀ N, Stored (X N)] [∀ N, Stored (Y N)] {m l : ℕ → ℕ} {a b : ℝ}

/-- Elements of `X` are sent as strings of `m` bits. -/
structure MessageCode (X : ℕ → Type) [∀ N, Stored (X N)] (m : ℕ → ℕ) where
  encode : ∀ N, X N → BitString (m N)
  decode : ∀ N, BitString (m N) → X N
  decode_encode : ∀ N x, decode N (encode N x) = x
  encoding : Local encode := by locality
  decoding : Local decode := by locality

/-- A message is lengthened by zeros. -/
def MessageCode.pad [Param m] [Param l] (code : MessageCode X m) (le : ∀ N, m N ≤ l N) : MessageCode X l :=
  have ⟨encode, decode, same, _, _⟩ := code
  { encode N x i := bitAt (encode N x) i.val
    decode N s := decode N fun i => bitAt s i.val
    decode_encode N x := (congrArg (decode N) (funext fun i =>
      (bitAt_of_lt _ (i.2.trans_le (le N))).trans (bitAt_fin _ i))).trans (same N x) }

/-- Elements of `X` can be sent as `n ^ (a + o(1))` bits. -/
class Sendable (X : ℕ → Type) [∀ N, Stored (X N)] (a : outParam ℝ) : Prop where
  sized : Sized X a
  code : ∃ m, KnownLength m a ∧ Nonempty (MessageCode X m)

namespace Sendable
variable [∀ N, Stored (J N)] [∀ N, Numbered (J N)] [Index J]

theorem infer [h : Sendable X a] (le : a ≤ b := by exponents) : Sendable X b :=
  ⟨h.sized.mono le, h.code.imp fun _ h => ⟨h.1.mono le, h.2⟩⟩

/-- An element of a numbered type is sent as its number. -/
instance (priority := low) [some : ∀ N, Nonempty (J N)] [h : Sized J a] : Sendable J a :=
  have := h.nonneg
  ⟨h, fun N => (count (J N)).size, .infer, ⟨{
    encode N j := binaryDigits ⟨(number j).val, Nat.lt_succ_of_lt (number j).2⟩
    decode N s := number.symm ⟨Nat.ofBits s % count (J N), Nat.mod_lt _ (number (some N).some).pos⟩
    decode_encode N j := by simp [ofBits_binaryDigits, Nat.mod_eq_of_lt (number j).2] }⟩⟩

/-- A pair is sent as one string after the other. -/
instance [hX : Sendable X a] [hY : Sendable Y b] : Sendable (fun N => X N × Y N) (max a b) := by
  obtain ⟨m, hm, ⟨encode, decode, same, _, _⟩⟩ := hX.code
  obtain ⟨l, hl, ⟨encode', decode', same', _, _⟩⟩ := hY.code
  have := hm.param
  have := hl.param
  exact ⟨(hX.sized.mono (le_max_left ..)).prod (hY.sized.mono (le_max_right ..)), fun N => m N + l N, hm.add hl, ⟨{
    encode N p i := if i.val < m N then bitAt (encode N p.1) i.val else bitAt (encode' N p.2) (i.val - m N)
    decode N s := (decode N fun i => s ⟨i.val, by omega⟩, decode' N fun i => s ⟨m N + i.val, by omega⟩)
    decode_encode N p := by simp [same, same'] }⟩⟩

/-- A table is sent entry by entry. -/
instance [Count J b] [h : Sendable X a] : Sendable (fun N => J N → X N) (b + a) := by
  obtain ⟨m, hm, ⟨encode, decode, same, _, _⟩⟩ := h.code
  have := hm.param
  have := hm.grows
  have := h.sized
  exact ⟨.infer, fun N => count (J N × Fin (m N)), .infer, ⟨{
    encode N x i := encode N (x (number.symm i : J N × Fin (m N)).1) (number.symm i : J N × Fin (m N)).2
    decode N s j := decode N fun i => s (number (j, i))
    decode_encode N x := by simp [same] }⟩⟩

/-- An optional value is sent as a flag and a value, which is arbitrary if the flag is off. -/
instance [h : Sendable X a] : Sendable (fun N => Option (X N)) (max 0 a) := by
  obtain ⟨m, hm, ⟨encode, decode, same, _, _⟩⟩ := (inferInstance : Sendable (fun N => Bool × X N) (max 0 a)).code
  have := hm.param
  have := h.sized
  exact ⟨.infer, m, hm, ⟨{
    encode N o := encode N (o.isSome, o.getD (decode N fun _ => false).2)
    decode N s := if (decode N s).1 = true then Option.some (decode N s).2 else none
    decode_encode N o := by cases o <;> simp [same] }⟩⟩

end Sendable
end MerklePuzzles
