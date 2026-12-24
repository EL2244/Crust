import Mathlib

/-! The attribute `@[invariant]`. -/

/-- A fact `M.Invariant b f` or `M.InvariantMap b f` that the tactics `invariant`, `determined` and `ranks` may use. A
function of several objects takes them as one tuple. -/
register_label_attr invariant
