import ShannonKEM.ClassicalSecurity.LocatingErrors.Solver
/-!
# The constants of the solver for ShannonKEM-3

The kernel checks the inequalities between them, so they need not be trusted.
-/
namespace ShannonKEM.Slots.Level3
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000

/-- The solver that puts its instance into a public key. -/
def solverForKeys : Search.Certificate where
  checks := 389
  rounds := 4096
  sides := 67108864
  width := 544
  mostRuns := 883423532389192949429365673707251635674873931988254502693944607153061889
  τ := 15
  mostLeft := 108333
  effort := 1309383 / 10000000
  drift := 138493 / 50000000
  shrink := 50000000 / 50138493
  m := 110667 / 5000
  missed := 53579 / 108288
  slack := 25 / 4608
  tail := 1152 / 29375
  β := 38351817 / 1000
  ι := 1000000

/-- The solver that puts it into a ciphertext. -/
def solverForCiphertexts : Search.Certificate :=
  { solverForKeys with
    checks := 277
    effort := 654713 / 5000000
    drift := 2769951 / 1000000000
    shrink := 1000000000 / 1002769951
    ι := 2900 }

theorem solver_constants :
    solverForKeys.Fit ⟨108288, 0, 108288, 332, 112⟩ 216576 108677 7178000
      (2 ^ 53 - 8) (2 ^ 304) ∧
    solverForCiphertexts.Fit ⟨108288, 112, 108288, 332, 102⟩ 216576 108677 5986000
      (2 ^ 53 - 8) (2 ^ 304) := by
  constructor <;> constructor <;> decide +kernel

end ShannonKEM.Slots.Level3
