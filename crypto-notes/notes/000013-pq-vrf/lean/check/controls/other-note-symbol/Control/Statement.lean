import Frm.InvAlg
namespace Control
open Frm Frm.Inv
/-- The claim. -/
def Claim : Prop := ∀ {K G : Type} [Lean.Grind.Field K] [Frm.Mod K G] (a : K) (g : G), a •• g = a •• g
end Control
