import Vrf.Symmetric.AnyKey.Proof.AllSets
import Vrf.Symmetric.AnyKey.Proof.Figures
import Vrf.Symmetric.Secret.Proof.Ascon
import Vrf.Vole.CipherSound.Main
/-! # The Ascon VRF under any key, its correctness, and the passage to bytes -/
namespace Vrf.Symmetric.AnyKey
open AsconVrf
theorem unique : Unique := Symmetric.unique
theorem crate : CrateAnyKey := crateAnyKey Vole.Cipher.theoremBNamed
theorem figures : CrateFigures := crateFigures
theorem hashed : HashedAnyKey := hashedAnyKey
theorem correct : CrateCorrect ∧ HashedCorrect := ⟨crateCorrect, hashedCorrect⟩
theorem written : Written := Symmetric.written
theorem onBytes : Coded.OnBytes := Coded.onBytes Vole.Cipher.theoremBNamed
theorem allSets : Coded.AllSets := Coded.allSets Vole.Cipher.theoremBNamed
theorem secretOnBytes : Coded.Secret := Coded.secret crateSecret
end Vrf.Symmetric.AnyKey
