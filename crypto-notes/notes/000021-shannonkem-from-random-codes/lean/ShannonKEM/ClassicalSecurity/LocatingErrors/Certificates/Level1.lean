import ShannonKEM.ClassicalSecurity.LocatingErrors.Solver
/-!
# The constants of the solver for ShannonKEM-1

The kernel checks the inequalities between them, so they need not be trusted.
-/
namespace ShannonKEM.Slots.Level1
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000

/-- The solver that puts its instance into a public key. -/
def solverForKeys : Search.Certificate where
  checks := 300
  rounds := 4096
  sides := 67108864
  width := 448
  mostRuns := 383123885216474936848522124314627816015378438925844481
  τ := 13
  mostLeft := 63784
  effort := 40093 / 400000
  drift := 304407 / 125000000
  shrink := 125000000 / 125304407
  m := 19077 / 1000
  missed := 62909 / 127488
  slack := 875 / 127488
  tail := 31872 / 765625
  β := 4861887 / 500
  ι := 1000000

/-- The solver that puts it into a ciphertext. -/
def solverForCiphertexts : Search.Certificate :=
  { solverForKeys with
    checks := 216
    effort := 1002363 / 10000000
    drift := 608837 / 250000000
    shrink := 250000000 / 250608837
    ι := 2900 }

theorem solver_constants :
    solverForKeys.Fit ⟨63744, 0, 63744, 248, 84⟩ 127488 64044 3148000
      (2 ^ 50 - 8) (2 ^ 240) ∧
    solverForCiphertexts.Fit ⟨63744, 84, 63744, 248, 78⟩ 127488 64044 2730000
      (2 ^ 50 - 8) (2 ^ 240) := by
  constructor <;> constructor <;> decide +kernel

end ShannonKEM.Slots.Level1
