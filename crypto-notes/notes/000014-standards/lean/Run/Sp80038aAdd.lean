import Run.Sp80038a
import Standards.Sp80038aAdd

/-! The arguments are those of CBC in Run/Sp80038a.lean. -/
namespace Run.Sp80038aAdd
open Standards Standards.Sp80038a Standards.Sp80038aAdd Run.Modes Run.Sp80038a

def variant (name : String) (way : (c : Cipher) → Block c.b → Block c.b) (f : {b : Nat} → [NeZero b] →
    (Block b → Block b) → Block b → (X : Bits) → b ≤ len(X) → Vector Bool len(X)) : Op :=
  (name, fun args => do
    let (c, [IV, x]) ← cipher args | none
    let X ← bits x
    if h : _ then some [← like x (f (way c) (← blockOf c.b IV) X h)] else some [.fail])

def ops : List Op := [
  variant "CBC-CS1-Encryption" (·.forward) @CBC_CS1_Encrypt, variant "CBC-CS1-Decryption" (·.inverse) @CBC_CS1_Decrypt,
  variant "CBC-CS2-Encryption" (·.forward) @CBC_CS2_Encrypt, variant "CBC-CS2-Decryption" (·.inverse) @CBC_CS2_Decrypt,
  variant "CBC-CS3-Encryption" (·.forward) @CBC_CS3_Encrypt, variant "CBC-CS3-Decryption" (·.inverse) @CBC_CS3_Decrypt]

end Run.Sp80038aAdd
