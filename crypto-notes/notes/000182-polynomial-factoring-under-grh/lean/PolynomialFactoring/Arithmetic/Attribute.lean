import Mathlib

/-! The attribute of the tactic `effective`. -/

/-- Marks a rule for computing in rings and with polynomials. The tactic `effective` tries these rules before the
general ones. -/
register_label_attr effective
