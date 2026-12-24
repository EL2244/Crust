import BlockCiphers.Standard.Translation.Foundations
import ManyRounds.Cipher.Field
import ManyRounds.Definitions.Security
import Shared.Complexity.Bits.Basic

/-! # The same strings in both libraries

The statements use the circuits of the library `Shared`. The proof of circular security, like the results that it quotes,
uses those of `Foundations`. Both see the same bits of a field element. -/

namespace ManyRounds
open Complexity

variable {u : ℕ} (K : BinaryField u)

instance : LinearBits K where
  inj := K.write.injective
  surj := K.write.surjective
  bit_add i x y := congrFun (K.write.map_add x y) i

instance : BlockCiphers.Standard.SameBits K := .of_range rfl

end ManyRounds
