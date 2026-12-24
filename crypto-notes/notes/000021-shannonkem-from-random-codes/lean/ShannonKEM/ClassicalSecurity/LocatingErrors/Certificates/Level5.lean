import ShannonKEM.ClassicalSecurity.LocatingErrors.Solver
/-!
# The constants of the solver for ShannonKEM-5

The kernel checks the inequalities between them, so they need not be trusted.
-/
namespace ShannonKEM.Slots.Level5
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000

/-- The solver that puts its instance into a public key. -/
def solverForKeys : Search.Certificate where
  checks := 467
  rounds := 4096
  sides := 67108864
  width := 672
  mostRuns := 16296287810675892308650354173406935744027158166140787362410560002150304735966449778082971649
  τ := 17
  mostLeft := 182299
  effort := 828391 / 5000000
  drift := 155247 / 50000000
  shrink := 50000000 / 50155247
  m := 50353 / 2000
  missed := 180699 / 364544
  slack := 25 / 5696
  tail := 89 / 2500
  β := 151880317 / 1000
  ι := 1000000

/-- The solver that puts it into a ciphertext. -/
def solverForCiphertexts : Search.Certificate :=
  { solverForKeys with
    checks := 341
    effort := 165683 / 1000000
    drift := 3105031 / 1000000000
    shrink := 1000000000 / 1003105031
    ι := 2900 }

theorem solver_constants :
    solverForKeys.Fit ⟨182272, 0, 182272, 428, 126⟩ 364544 182739 11430000
      (2 ^ 55 - 8) (2 ^ 370) ∧
    solverForCiphertexts.Fit ⟨182272, 126, 182272, 428, 120⟩ 364544 182739 10390000
      (2 ^ 55 - 8) (2 ^ 370) := by
  constructor <;> constructor <;> decide +kernel

end ShannonKEM.Slots.Level5
