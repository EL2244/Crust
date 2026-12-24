import Mathlib
import Foundations.Bits.Degree
import Foundations.Extra

/-! For each index `c`, a linear map `e c` reads linear forms as Boolean functions. The space `lift e Y V` is the sum of
the images of a space `V` of forms under all these maps, plus a further space `Y` of functions. Other papers use this
definition, and the main theorem does not need it. -/

open scoped Classical

noncomputable section

namespace Pke.NormalForm

variable {Ω X : Type}

/-- The sum of `Y` and of the images of `V` under all the maps `e c`. -/
def lift {C : Type} (e : C → (X → F2) →ₗ[F2] (Ω → F2)) (Y : Submodule F2 (Ω → F2)) (V : Submodule F2 (X → F2)) :
    Submodule F2 (Ω → F2) := (⨆ c, V.map (e c)) ⊔ Y

end Pke.NormalForm
