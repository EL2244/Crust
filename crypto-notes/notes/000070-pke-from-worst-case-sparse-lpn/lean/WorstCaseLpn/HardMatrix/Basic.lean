import WorstCaseLpn.Background.Noise
import Shared.Cryptography.Indist
import Shared.Probability.Part

/-! # Hard matrices (Section 5.4)

All that we know about the distribution of a hard matrix is that it is hard. It stays so when rows are removed or reordered,
and when noise is added. -/

noncomputable section
namespace WorstCaseLpn
open Complexity Cryptography

variable {I J : Type} {k n S S' : ℕ} {β ε ε' μ μ' : ℝ}

/-- The true right sides `A x`. -/
def parities (A : I → Fin k → Fin n) (x : Str n) : I → F2 := fun i => ∑ j, x (A i j)

variable [Fintype I] [Fintype J]

/-- To circuits that see a matrix drawn from `𝒜`, its right sides with the errors `errors` look uniform. -/
def HardWith (𝒜 : Law (I → Fin k → Fin n)) (errors : Law (I → F2)) (S : ℕ) (ε : ℝ) : Prop :=
  (𝒜.bind fun A => (unif (Str n)).bind fun x => errors.map fun e => (A, parities A x + e)) ≈[S, ε] 𝒜.prod (unif (I → F2))

/-- There is a hard distribution of matrices with `n` unknowns and the rows `I`, for noise of bias `β`. -/
def HardMatrix (k n : ℕ) (I : Type) [Fintype I] (β : ℝ) (S : ℕ) (ε : ℝ) : Prop :=
  ∃ 𝒜 : Law (I → Fin k → Fin n), HardWith 𝒜 (noise I β) S ε

variable {𝒜 : Law (I → Fin k → Fin n)}

theorem HardWith.rows (hard : HardWith 𝒜 (bernoulliBits I μ) S ε) (fewer : Fintype.card J ≤ Fintype.card I) :
    ∃ 𝒜' : Law (J → Fin k → Fin n), HardWith 𝒜' (bernoulliBits J μ) S ε := by
  obtain ⟨keep⟩ := Function.Embedding.nonempty_of_card_le fewer
  refine ⟨𝒜.map fun A j => A (keep j), ?_⟩
  rw [HardWith, ← law_restrict (Ω := F2) keep.injective, bernoulliBits, Law.iid,
    ← Law.pi_map_comp (fun _ : I => bernoulliBit μ) keep.injective]
  exact Indist.map_proj hard (f := fun p => (fun j => p.1 (keep j), fun j => p.2 (keep j))) (by fun_prop)

theorem HardWith.more_noise (hard : HardWith 𝒜 (bernoulliBits I μ) S ε) (le : μ ≤ μ') (half : μ' ≤ 1 / 2) :
    HardWith 𝒜 (bernoulliBits I μ') S ε := by
  obtain ⟨added, sum⟩ := exists_added_noise (I := I) le half
  have shifted := Indist.bind added fun e' => Indist.map_shift hard (f := fun p => (p.1, p.2 + e')) (by fun_prop)
  refine (congrArg₂ (Indist S ε) (Law.ext' fun F => ?_) (Law.ext' fun F => ?_)).mp shifted
  · simp only [sum, Law.ex_bind, Law.ex_map, add_assoc, Law.ex_comm added]
  · simp only [Law.ex_bind, Law.ex_map, Law.ex_prod]
    exact (Law.ex_congr _ fun e' => Law.ex_congr _ fun A => ex_unif_comp (law_add_right e') fun y => F (A, y)).trans
      (Law.ex_const _ _)

theorem HardMatrix.rows (hard : HardMatrix k n I β S ε) (fewer : Fintype.card J ≤ Fintype.card I) : HardMatrix k n J β S ε :=
  hard.elim fun _ hard => hard.rows fewer

theorem HardMatrix.mono (hard : HardMatrix k n I β S ε) (smaller : S' ≤ S) (le : ε ≤ ε') : HardMatrix k n I β S' ε' :=
  hard.imp fun _ hard => Indist.mono hard smaller le

end WorstCaseLpn
