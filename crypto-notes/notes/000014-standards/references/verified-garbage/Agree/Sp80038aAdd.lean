import Agree.Sp80038a
import Standards.Sp80038aAdd.Lemmas

/-! The addendum to SP 800-38A. The outside specification has no ciphertext stealing. It has CBC, which CBC-CS1 and
CBC-CS2 are on whole blocks. -/
namespace Agree.Sp80038aAdd
open Standards Standards.Sp80038a Standards.Sp80038aAdd Agree.Sp80038a
open VG.Spec
variable {ciph : Cbc.Cipher} {CIPH_K : Block 128 → Block 128} (hc : SameFunction ciph CIPH_K)
  {iv : Bytes} {IV : Block 128} (hIV : Same iv IV) (x : Bytes) (whole : 16 ∣ x.length) (h)
include hc hIV whole

/-- Every string of one or more whole blocks of 16 bytes. -/
theorem encrypt : Same (Cbc.encrypt ciph iv (Cbc.blocks x)).flatten (CBC_CS1_Encrypt CIPH_K IV (bitsOfBytesMsb x) h) ∧
    Same (Cbc.encrypt ciph iv (Cbc.blocks x)).flatten (CBC_CS2_Encrypt CIPH_K IV (bitsOfBytesMsb x) h) := by
  have l : len(bitsOfBytesMsb x) = x.length / 16 * 128 ∧ 1 ≤ x.length / 16 := by simp at *; omega
  rw [(CBC_CS2_complete CIPH_K CIPH_K IV _ h (by simp [rest, ceilDiv] at *; omega)).1, Same,
    CBC_CS1_Encrypt_complete _ _ _ h l.1 l.2]
  exact and_self_iff.2 (cbcEncrypt hc hIV (blocks x _) _).flatten

/-- The same strings. `CIPH_K` stands for the inverse cipher. -/
theorem decrypt : Same (Cbc.decrypt ciph iv (Cbc.blocks x)).flatten (CBC_CS1_Decrypt CIPH_K IV (bitsOfBytesMsb x) h) ∧
    Same (Cbc.decrypt ciph iv (Cbc.blocks x)).flatten (CBC_CS2_Decrypt CIPH_K IV (bitsOfBytesMsb x) h) := by
  have l : len(bitsOfBytesMsb x) = x.length / 16 * 128 ∧ 1 ≤ x.length / 16 := by simp at *; omega
  rw [(CBC_CS2_complete CIPH_K CIPH_K IV _ h (by simp [rest, ceilDiv] at *; omega)).2, Same,
    CBC_CS1_Decrypt_complete _ _ _ h l.1 l.2]
  exact and_self_iff.2 (cbcDecrypt hc hIV (blocks x _) _).flatten

end Agree.Sp80038aAdd
