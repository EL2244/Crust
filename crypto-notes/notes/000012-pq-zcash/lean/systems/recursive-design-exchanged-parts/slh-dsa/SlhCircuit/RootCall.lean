import SlhCircuit.SlhVerifyEnd
import SlhCircuit.Header
import BlakeMatrices.Block
namespace SlhRows
open TowerField
def hv (l : List K) : List W := l.flatMap fun x => [x.extractLsb' 0 32, x.extractLsb' 32 32]
theorem call {z : Nat → K} (h : Block.Sat z) {lf : K} (t : z 166 = 0#64) (e : z 167 = lf) (h1 : lf.getLsbD 56 = true) :
    hv [z 184, z 185, z 186, z 187] = BlakeCompression.compress (hv [z 176, z 177, z 178, z 179]) (hv [z 168, z 169, z 170, z 171, z 172, z 173, z 174, z 175]) 0#64 (lf.extractLsb' 0 32 &&& 0xff#32) (lf.extractLsb' 32 32 &&& 0xff#32) := by
  have := Block.hash_sound z h (e ▸ h1); rw [t] at this; subst e; exact this
end SlhRows
