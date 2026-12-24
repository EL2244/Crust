import Lean.LabelAttribute

/-! The attribute of the tactic `polytime`. -/

/-- Marks a fact `PolyTime f` or `PolyDecidable A` for the tactic `polytime`, or a rule of the calculus that the tactic
tries when the rules tagged `ptime` do not close the goal. -/
register_label_attr polytime
