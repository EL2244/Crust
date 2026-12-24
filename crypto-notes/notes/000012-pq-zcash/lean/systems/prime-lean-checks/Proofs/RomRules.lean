import Proofs.RomClosure
/-! Every rule is closed under Sy. -/
namespace PrimeDesign
variable {c : Cfg}
variable {Hi : Hist} (S : SyH c Hi)
include S
theorem sy_step (w : Wit Hi) l r : Sy c (step c w l r) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := S
  sy_go
theorem sy_world (acc : W → W → Str → Bool) (bs : List Str) (D : Dag Hi) (N : Named) : Sy c (world c Hi acc bs D N) := by
  have := sy_step S
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := S
  sy_go
end PrimeDesign
