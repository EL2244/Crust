import KRW.Formulas.Indistinguishable

/-! # Randomized maps (Definition 9.6) -/

noncomputable section

namespace KRW

open Complexity

/-- A random map that has depth at most `d` for each value of its coins. -/
abbrev RandomizedMap (d : ℝ) (α β : Type) [Bits α] [Bits β] : Type := Law {φ : α → β // Measure.depth.Computes d φ}

/-- The law of its value at `x`. -/
def RandomizedMap.on {d : ℝ} {α β : Type} [Bits α] [Bits β] (X : RandomizedMap d α β) (x : α) : Law β := X.map (·.1 x)

end KRW
