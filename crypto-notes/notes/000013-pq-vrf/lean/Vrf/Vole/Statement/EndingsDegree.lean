import Vrf.Vole.Statement.EndingsQuantumHide
/-! # The simulator's chance of giving up, to degree 15 -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Shape Fintype
/-- With the test of GrindsOnce, 2^32 counters, b ≥ 110 and degree at most 15, that chance is below 2^-1300. -/
def OnceStuckHigh : Prop := ∀ (F : LeanForm) (μ : Ending F.X) (b d : ℕ), ¬ μ matches .one .. → 110 ≤ b → b ≤ 128 → 0 < d → d ≤ 15 →
  card F.G.Chal = 2 ^ b → F.z.counters = 2 ^ 32 → F.z.num = 2 ^ (b - 64) / d * 2 ^ b → F.z.den = 2 ^ (64 + b) →
  (F.fakerAt μ).stuck ≤ 1 / 2 ^ 1300
end Vrf.Vole
