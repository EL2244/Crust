import Spec.SymbolText
import Proof.SymbolText.Plan
namespace Symbol.Twin

quiet_plan plan for text, ["p384_is_square", "p521_is_square", "p384_is_square2", "p521_is_square2",
  "p384_invert_is_square", "p521_invert_is_square"], []
quiet_plan plan' for frame, ["p384_is_square", "p521_is_square", "p384_is_square2", "p521_is_square2",
  "p384_invert_is_square", "p521_invert_is_square"], ["step"]

end Symbol.Twin
