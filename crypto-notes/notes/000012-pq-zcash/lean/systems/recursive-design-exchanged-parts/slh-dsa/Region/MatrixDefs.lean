import Region.RegionFileTest
import Region.NarrowFrontDefs
import RecursiveVerifier.RowCheckerRows
/-! The table M2 of a region, by linearity from the forms. Definitions. -/
open Finset Classical
namespace RegionReader
open TowerField CompiledCircuits TowerProofs RecursiveVerifier
variable (d : ByteArray) (g : ℕ → ℕ → FF)
noncomputable def lf (lr y : ℕ) (m : K) (o : ℕ) : FF := ∑ l ∈ range 64, if m.getLsbD l ∧ (l + o) % 64 = lr then g y l else 0
/-- side u < 3 of the bit row (lane lr, address x), 0 for other u; g column lane = the value of a bit -/
noncomputable def form (u lr x : ℕ) : FF := if u < 3 then ∑ r ∈ range (nr d), if adr d r = x then nd d 0 (· + ·) (lf g lr) (side d r u) else 0 else 0
noncomputable def M2 (u lr x lc y : ℕ) : FF := form d (fun y' c => if y' = y ∧ c = lc then 1 else 0) u lr x
/-- the form as the verifier has it -/
noncomputable def F (u lr x : ℕ) : FF := ∑ c ∈ range 64, ip (8 + s d) (M2 d u lr x c) (g · c)
/-- the front's data -/
@[reducible] noncomputable def fx {C} (N : Fr FF C) : Fx FF C := ⟨N, s d, b0 d, b1 d, M2 d⟩
end RegionReader
