import Vrf.Symmetric.AesMode.Statement
import Vrf.Symmetric.Statement.Frame
/-! # The AES-mode function in the listing game of the common frame -/
noncomputable section
namespace Vrf.Symmetric.AesMode
open Common Vrf.Core

/-- The function under its key, which is the offset. -/
@[reducible] def Setting.keyed (C : Setting) : Keyed C.Call C.Ans C.X :=
  ⟨C.PK, C.X, C.In, C.X, C.values.start, fun pk k x => C.value k pk x, id⟩
/-- A player who wins the frame's listing game wins the game of Listing, where a right guess needs no later request. -/
def InFrame : Prop := ∀ (C : Setting) (B : C.keyed.values.guessing.Player (List C.X)),
  C.keyed.listing C.world B ≤ C.Sys.chance C.world C.lists B
end Vrf.Symmetric.AesMode
