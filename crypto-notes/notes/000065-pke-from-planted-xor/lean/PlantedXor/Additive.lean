import Shared.Complexity.Math.F2

/-! # Over the field with two elements, additive maps are linear -/

namespace PlantedXor
open Complexity

/-- An additive map preserves linear combinations. In this form it need not be bundled first. -/
theorem map_combination {V W κ : Type} [AddCommGroup V] [Module F2 V] [AddCommGroup W] [Module F2 W] {s : Finset κ}
    (T : V → W) (additive : ∀ x y, T (x + y) = T x + T y) (c : κ → F2) (x : κ → V) :
    T (∑ i ∈ s, c i • x i) = ∑ i ∈ s, c i • T (x i) :=
  let L := AddMonoidHom.mk' T additive
  (map_sum L _ s).trans (Finset.sum_congr rfl fun i _ => ZMod.map_smul L (c i) (x i))

end PlantedXor
