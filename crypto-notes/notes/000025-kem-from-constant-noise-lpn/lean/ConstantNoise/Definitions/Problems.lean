import ConstantNoise.Definitions.Machine

/-!
# The two problems

A program solves a problem if it succeeds with probability above 1/2, over the instance and its own random bits.
-/

noncomputable section
namespace ConstantNoise

/-- A uniform vector, and its inner product with the secret `s`, which is wrong with probability 1/16. -/
def lpnSample {k : ℕ} (s : Str k) : Law (Str k × F2) :=
  (unif (Str k)).bind fun a => (bernoulliBit (1 / 16)).map fun e => (a, a ⬝ᵥ s + e)

/-- A solver for LPN has one oracle. A sample has `k + 1` bits and costs as much. -/
def sampleOracle (k : ℕ) (_ : Unit) : Oracle Unit := ⟨fun _ => (), k + 1, k + 1⟩

/-- **LPN.** Some program finds a uniform secret of `k` bits from independent samples. It has no input. -/
def LPNSolvable (k : ℕ) (cost : ℝ) (memory : ℕ) : Prop :=
  ∃ solver : Strategy Unit, HasProgram (sampleOracle k) (fun _ : Str 0 => solver) cost memory ∧
    1 / 2 < (unif (Str k)).ex fun s => (solver.run (fun _ _ => (lpnSample s).map tape) []).pr (·.take k = s)

/-- **SD.** Some program, given `n` uniform rows of `k` bits and the sum of a uniform set of `w` of them, marks these
rows. It has no oracle. -/
def SDSolvable (n k w : ℕ) (cost : ℝ) (memory : ℕ) : Prop :=
  ∃ solver : (Fin n → Str k) × Str k → Strategy Empty, HasProgram Empty.elim solver cost memory ∧
    1 / 2 < (unif (Fin n → Str k)).ex fun H => (uniformSet n w).ex fun x =>
      ((solver (H, syndrome x H)).run (fun _ => Empty.elim) []).pr fun y => ∀ i : Fin n, y i = 1 ↔ i ∈ x

end ConstantNoise
