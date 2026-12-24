import Vrf.Vole.Padded.Statement
/-! # The reduction of `PaddedHides` keeps all counts -/
namespace Vrf.Vole
open Common Nizk
/-- It makes the same queries and requests as B, and the same other calls. -/
def LeakingFits : Prop := ∀ (S : Shape) (R : Rel S.K S.Wit S.Pad) (St W K G P α Z : Type) (RG : G → Type) (V : Z → Type)
  (U : Outer R St W K) (B : Asker RG V St W P α), (∀ q n, B.Fits q n → (U.leaking B).Fits q n) ∧
  ∀ (o : G → Bool) k, Law.Calls (fun | .other g => o g | _ => false) B k → Law.Calls (fun | .other g => o g | _ => false) (U.leaking B) k
end Vrf.Vole
