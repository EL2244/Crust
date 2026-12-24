import Vrf.Math.Ideal.Witness.Pins
/-! # Ideal permutations and ciphers: top theorems -/
namespace Vrf.Ideal
open Common

theorem lazyCipher_eq : LazyCipher := lazyCipher_holds
theorem lazyPerm_eq (B α : Type) [Fintype B] [Nonempty B] (p : Prog (B ⊕ B) (fun _ => B) α) :
    ((World.perm B).μ.bind fun P => lawWith (fun z => readCipher (fun _ : Unit => P) ((), z)) p [])
      = lawWith (fun z => lazyCipher ((), z)) p [] := lazyPerm_holds p
theorem hCoefficient : Coefficient := coefficient
theorem worlds : Witness.Worlds := Witness.worlds
theorem forms : Witness.Forms := Witness.forms
theorem switch : Witness.Switch := Witness.switch
theorem loss : Witness.Loss := Witness.loss
end Vrf.Ideal
