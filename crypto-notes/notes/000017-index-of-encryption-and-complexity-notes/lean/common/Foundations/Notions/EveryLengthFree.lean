import Foundations.Notions.EveryLength

/-! # Polynomial-time encryption from pseudorandom functions in non-uniform NC¹ -/

noncomputable section
namespace Notions

/-- Both encryption statements with the PRF given by formulas of polynomial size and the scheme given by
polynomial-time programs. -/
def EveryLengthProgramsFromFormulas : Prop :=
  EncryptionFromParitySat InNC1 PolyTime ∧ EncryptionFromPRF InNC1 PolyTime

end Notions
