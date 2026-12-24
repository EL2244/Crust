import Mathlib

/-! The attribute of the tactic `checkable`. -/

/-- Marks a rule for the tactic `checkable`, an equation or inequality that it may use, or a definition that it may
unfold. Later rules are tried first. -/
register_label_attr checkable
