import WorstCaseLpn.Definitions
import WorstCaseLpn.HardMatrix.Basic
import Shared.Cryptography.Efficient

/-! # Any good way of choosing the matrix makes the assumption true (Corollary 5.3) -/

noncomputable section
namespace WorstCaseLpn
open Complexity Cryptography

/-- Drop the spare rows and add noise. A worst-case distinguisher then has an advantage of at least 1/2. -/
theorem hard_of_distribution {P : SparseLPN} {N m S : ℕ} {μ ε : ℝ} {𝒜 : Law (Tuples N m P.k)} (rows : ⌊(N : ℝ) ^ P.σ⌋₊ ≤ m)
    (quieter : μ ≤ P.rate N) (half : P.rate N ≤ 1 / 2) (small : ε < 1 / 2) (hard : samples μ 𝒜 ≈[S, ε] 𝒜.prod (unif (Str m))) :
    P.Hard N S := by
  rintro ⟨D, circuit, solves⟩
  obtain ⟨𝒜, hard⟩ := (HardWith.more_noise (𝒜 := 𝒜) hard quieter half).rows (J := Fin ⌊(N : ℝ) ^ P.σ⌋₊) (by simpa using rows)
  have advantage : |(𝒜.ex fun A => (unif (Str N)).ex fun x => acceptance D A (rightSides (P.rate N) A x)) -
      𝒜.ex fun A => acceptance D A (unif _)| ≤ ε :=
    Indist.bind_random (S' := 0) hard circuit (zero_add S).le _ IsProj.id.hasCirc
  linarith [(abs_le.1 advantage).2, 𝒜.ex_le_const fun A => (solves A).1,
    𝒜.const_le_ex fun A => (unif (Str N)).const_le_ex (solves A).2]

end WorstCaseLpn
