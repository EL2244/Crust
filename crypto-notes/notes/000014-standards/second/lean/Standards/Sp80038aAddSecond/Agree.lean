import Standards.Sp80038aAdd
import Standards.Sp80038aAddSecond
import Standards.Sp80038aSecond.Agree

/-! The two texts of the addendum to SP 800-38A define the same functions. Each theorem has the name that the second
text gives to the definitions that it equates, with the first text on the left. -/
namespace Standards.Sp80038aAddSecond
open Sp80038a (term segments count rest Blocks)
open Sp80038aAdd (parts step1)
variable {b : Nat} [NeZero b]

theorem flatten_blocks (k : Nat) (X : Bits) (h) : (blocks b k X h).flatten = MSB (k * b) X h := by
  ext i hi; simp [blocks, block, Nat.div_add_mod]

omit [NeZero b] in
theorem CBC_Encrypt_cast {n n' : Nat} (e : n = n') (f IV) (P : Vector (Sp80038a.Block b) n) (h) :
    Sp80038aSecond.CBC_Encrypt f IV (P.cast e) h = (Sp80038aSecond.CBC_Encrypt f IV P (e ▸ h)).cast e := by
  subst e; rfl

theorem CBC_CS1_Decrypt_congr {l : Nat} {X Y : Bits} (e : X = Y) (f IV h) (h' : len(X) = l) :
    (CBC_CS1_Decrypt (b := b) f IV X h).cast h' = (CBC_CS1_Decrypt f IV Y (e ▸ h)).cast (e ▸ h') := by
  subst e; rfl

namespace Agree

theorem blocks (k : Nat) (X : Bits) (h) : segments k b (MSB (k * b) X h) = blocks b k X h := by
  ext i hi j hj
  simp [segments, Sp80038aAddSecond.blocks, block]

theorem CBC_CS1_Encrypt : @Sp80038aAdd.CBC_CS1_Encrypt = @Sp80038aAddSecond.CBC_CS1_Encrypt := by
  funext b _ f IV P h
  simp only [Sp80038aAdd.CBC_CS1_Encrypt, Sp80038aAddSecond.CBC_CS1_Encrypt, Blocks.ofBits, blocks,
    Sp80038aSecond.Agree.CBC_Encrypt, CBC_Encrypt_cast, term, Vector.getElem_cast, Vector.toList_cast, Nat.sub_sub]

theorem CBC_CS1_Decrypt : @Sp80038aAdd.CBC_CS1_Decrypt = @Sp80038aAddSecond.CBC_CS1_Decrypt := by
  funext b _ f IV C h
  simp only [Sp80038aAdd.CBC_CS1_Decrypt, Sp80038aAddSecond.CBC_CS1_Decrypt, parts, blocks,
    Sp80038aSecond.Agree.CBC_Decrypt]
  split
  next one =>
    have := (step1 _ _ h).2.2.2.1 one
    have e : segments 1 b C this.1 = #v[LSB b C h] := by
      ext i hi j hj; simp [segments, block, show i = 0 by omega, show C.length - b = 0 by omega]
    ext i hi
    have : i < b := by omega
    simp [e, Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this]
  next => rfl

theorem CBC_CS2_Encrypt : @Sp80038aAdd.CBC_CS2_Encrypt = @Sp80038aAddSecond.CBC_CS2_Encrypt := by
  funext b _ f IV P h
  simp only [Sp80038aAdd.CBC_CS2_Encrypt, Sp80038aAddSecond.CBC_CS2_Encrypt, parts, flatten_blocks, CBC_CS1_Encrypt]

theorem CBC_CS2_Decrypt : @Sp80038aAdd.CBC_CS2_Decrypt = @Sp80038aAddSecond.CBC_CS2_Decrypt := by
  funext b _ f IV C h
  simp only [Sp80038aAdd.CBC_CS2_Decrypt, Sp80038aAddSecond.CBC_CS2_Decrypt, parts, CBC_CS1_Decrypt]
  exact dite_congr rfl (fun _ => rfl) fun _ => CBC_CS1_Decrypt_congr (by rw [flatten_blocks]; rfl) ..

theorem CBC_CS3_Encrypt : @Sp80038aAdd.CBC_CS3_Encrypt = @Sp80038aAddSecond.CBC_CS3_Encrypt := by
  funext b _ f IV P h
  simp only [Sp80038aAdd.CBC_CS3_Encrypt, Sp80038aAddSecond.CBC_CS3_Encrypt, parts, flatten_blocks, CBC_CS1_Encrypt]

theorem CBC_CS3_Decrypt : @Sp80038aAdd.CBC_CS3_Decrypt = @Sp80038aAddSecond.CBC_CS3_Decrypt := by
  funext b _ f IV C h
  simp only [Sp80038aAdd.CBC_CS3_Decrypt, Sp80038aAddSecond.CBC_CS3_Decrypt, parts, CBC_CS1_Decrypt]
  exact dite_congr rfl (fun _ => rfl) fun _ => CBC_CS1_Decrypt_congr (by rw [flatten_blocks]; rfl) ..

end Agree
end Standards.Sp80038aAddSecond
