import Standards.Basic.Lemmas
import Standards.Field.Lemmas
import Standards.Rfc8032
import Standards.Rfc8032Second

/-! The two texts of RFC 8032 define the same functions. Each theorem has the name of a definition of the second
text, with the first text on the left. What needs the group law is in `Theorems.Rfc8032Second`. -/
namespace Standards.Rfc8032Second.Agree
set_option exponentiation.threshold 456

theorem ascii : Rfc8032.ascii = Rfc8032Second.ascii := rfl
theorem SHAKE256 : Rfc8032.SHAKE256 = Rfc8032Second.SHAKE256 := rfl
theorem dom2 (x y h) : Rfc8032.dom2 x ⟨y, h⟩ = (Rfc8032Second.dom2 x y h).toList := by
  have : (Rfc8032Second.ascii "SigEd25519 no Ed25519 collisions").length = 32 := by decide
  rw [Rfc8032Second.dom2]; erw [Vector.toList_append, Vector.toList_append]
  simp [Rfc8032.dom2, ascii, List.take_of_length_le (Nat.le_of_eq this), Rfc8032.OCTET]
theorem dom4 (x y h) : Rfc8032.dom4 x ⟨y, h⟩ = Rfc8032Second.dom4 x y h := by
  simp [Rfc8032.dom4, Rfc8032Second.dom4, ascii, Rfc8032.OCTET]

def equation : Rfc8032.Equation → Equation
  | .multiplied => .withCofactor
  | .plain => .withoutCofactor

theorem natOfBytesLE_lt (X : Bytes) : natOfBytesLE X < 256 ^ X.length := by
  induction X with
  | nil => decide
  | cons b X ih => have := b.isLt; simp only [natOfBytesLE, List.foldr_cons, List.length_cons] at *; omega

theorem top_bit {n k : Nat} (h : n < 2 ^ (k + 1)) : (n.testBit k).toNat = n / 2 ^ k := by
  rw [Nat.toNat_testBit, Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).2 (by omega))]

theorem low_bit (n : Nat) : BitVec.ofNat 8 (n % 2) <<< 7 = if n % 2 = 1 then 0x80 else 0x00 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;> rfl

theorem mod_eq {m : Nat} [NeZero m] (n : Nat) : ((n : Int) mod m : GF m) = GF.ofNat m n := by
  apply GF.ext; exact (val_mod n m).trans (by rw [GF.val_ofNat]; omega)

theorem ofNat_mod_add {m : Nat} [NeZero m] (r t : Nat) : GF.ofNat m (r % m + t) = GF.ofNat m (r + t) :=
  GF.ext (Nat.mod_add_mod ..)

theorem block_zero (r) (X : Bytes) (h) :
    block r X ⟨0, h⟩ = first r X (by have := Nat.mul_div_le X.length r; have := Nat.mul_le_mul_left r h; omega) := rfl

theorem block_one (r) (X : Bytes) (h) : block r X ⟨1, h⟩ = first r (X.drop r)
    (by have := Nat.mul_div_le X.length r; have := Nat.mul_le_mul_left r h; simp; omega) := by
  simp [block]

theorem some_ite {α β} (c) [Decidable c] (a b : α) (y : β) :
    some (if c then a else b, y) = if c then some (a, y) else some (b, y) := by split <;> rfl

namespace Ed25519

theorem sqrt : Rfc8032.Ed25519.sqrt = Rfc8032Second.Ed25519.sqrt := rfl
theorem add : Rfc8032.Ed25519.add = Rfc8032Second.Ed25519.add := rfl
theorem double : Rfc8032.Ed25519.double = Rfc8032Second.Ed25519.double := rfl

theorem encode : Rfc8032.Ed25519.encode = Rfc8032Second.Ed25519.encode := by
  funext (x, y); simp only [Rfc8032.Ed25519.encode, Rfc8032Second.Ed25519.encode, low_bit]

theorem decode : Rfc8032.Ed25519.decode = Rfc8032Second.Ed25519.decode := by
  funext s
  have : natOfBytesLE s < 2 ^ (255 + 1) := by simpa using natOfBytesLE_lt s
  simp only [Rfc8032.Ed25519.decode, Rfc8032Second.Ed25519.decode, top_bit this, some_ite]

theorem secretScalar (k) :
    Rfc8032.Ed25519.secretScalar k = Rfc8032Second.Ed25519.secretScalar (Rfc8032Second.Ed25519.SHA512 k) := rfl

end Ed25519

namespace Ed448

def projective (P : Rfc8032.Ed448.Projective) : Rfc8032Second.Ed448.Projective := (P.x, P.y, P.z)

theorem sqrt : Rfc8032.Ed448.sqrt = Rfc8032Second.Ed448.sqrt := rfl
theorem add (P Q) : projective (Rfc8032.Ed448.add P Q) = Rfc8032Second.Ed448.add (projective P) (projective Q) := rfl
theorem double (P) : projective (Rfc8032.Ed448.double P) = Rfc8032Second.Ed448.double (projective P) := rfl

theorem encode : Rfc8032.Ed448.encode = Rfc8032Second.Ed448.encode := by
  funext (x, y); simp only [Rfc8032.Ed448.encode, Rfc8032Second.Ed448.encode, low_bit]

theorem decode : Rfc8032.Ed448.decode = Rfc8032Second.Ed448.decode := by
  funext s
  have : natOfBytesLE s < 2 ^ (455 + 1) := by simpa using natOfBytesLE_lt s
  simp only [Rfc8032.Ed448.decode, Rfc8032Second.Ed448.decode, top_bit this, ne_eq, ite_not]
  refine bind_congr fun y => ?_
  repeat' split
  all_goals first | rfl | contradiction

theorem secretScalar (k) :
    Rfc8032.Ed448.secretScalar k = Rfc8032Second.Ed448.secretScalar (Rfc8032Second.SHAKE256 k 114) := rfl

end Ed448

end Standards.Rfc8032Second.Agree
