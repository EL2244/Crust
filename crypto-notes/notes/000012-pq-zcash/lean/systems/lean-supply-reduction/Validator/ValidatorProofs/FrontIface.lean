import Validator.ValidatorProofs.BackIface
import Validator.ValidatorParts.Front
/-! What front gives (front_ok proves FrontV, groups_ok proves GroupsV). -/
namespace ByteValidator.SealFront
variable {ι : Type}
/-- Words of even key do not read nu; those of odd key are linear in it. -/
def WLin (wd : ι → V → Array V) (W : ι → ℕ → ℕ → F) : Prop := ∀ t nu k, (k % 2 = 0 → ∀ j, word (wd t nu) k = W t j k) ∧
  (k % 2 = 1 → word (wd t nu) k = ∑ j ∈ Finset.range nu.size, nu[j]! * W t j k)
/-- All rows of G vanish on item t, its calls being those from site c on. -/
def Item0 (W : ι → ℕ → ℕ → F) (G : Prog) (t : ι) (In : ℕ → St) (c : ℕ) : Prop :=
  ∀ j < G.P.nr, G.P.row G.fw (xOf fun m => In (c + m)) (W t j) j = 0
def RowsAt (W : ι → ℕ → ℕ → F) (gs : List (Grp ι)) (In : ℕ → St) : Prop :=
  ∀ g ∈ gs, ∀ t ∈ g.its, ∃ c, c + g.G.P.ncall ≤ sites gs ∧ Item0 W g.G t In c
def FrontV : Prop := ∀ {ι : Type} (wd : ι → V → Array V) W (gs : List (Grp ι)), WLin wd W → (∀ g ∈ gs, g.G.wf) →
  FrontOk (sites gs) (front wd gs) (RowsAt W gs)
def GroupsV : Prop := ∀ {ι : Type} (G H : Prog) (a b : Array ι), (∀ g ∈ groups G H a b, g.G = G ∨ g.G = H) ∧
  (∀ t ∈ a, ∃ g ∈ groups G H a b, g.G = G ∧ t ∈ g.its) ∧ ∀ t ∈ b, ∃ g ∈ groups G H a b, g.G = H ∧ t ∈ g.its
end ByteValidator.SealFront
