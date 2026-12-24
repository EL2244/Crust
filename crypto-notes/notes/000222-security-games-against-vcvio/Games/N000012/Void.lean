import Games.Layer
/-! Note 000012: schemes whose hash functions are fixed. -/
open Sylvanite ENNReal
namespace Games.N000012

/-- No oracle. -/
abbrev Void : Empty → Type := fun _ => Unit
/-- The chance that `c` returns true. -/
noncomputable abbrev chance (c : Comp Empty Void Bool) : ℝ≥0∞ := rom (unif Void) c true

end Games.N000012
