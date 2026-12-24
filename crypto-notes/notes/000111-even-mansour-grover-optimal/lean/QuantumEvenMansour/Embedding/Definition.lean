import QuantumEvenMansour.Basic.Points

/-! # From databases to functions of the permutations

The paper uses the adjoint W† of Kim's embedding. Below √N entries an explicit formula does the same work: it sends a
table to its indicator function, corrected so as to be orthogonal to the indicators of all smaller tables. -/

noncomputable section
namespace QuantumEvenMansour
open Equiv Finset
open Fintype (card)
variable {ρ X : Type} [Fintype X] [DecidableEq X]

/-- The function of one permutation that stands for the table `I`. It vanishes if `P` joins two recorded points otherwise
than `I` does, and gains a factor of about −1 / N for each entry of `I` that `P` lacks. -/
def wave (I : Table X) (P : Perm X) : ℝ :=
  if IsMatching I ∧ ∀ e ∈ I, ∀ e' ∈ I, P e.1 = e'.2 → e = e' then
    √((card X).descFactorial #I) * (-1) ^ #{e ∈ I | P e.1 ≠ e.2} / (card X - #I).descFactorial #{e ∈ I | P e.1 ≠ e.2}
  else 0

/-- The function of all the permutations that stands for a superposition of databases. -/
def expand [Fintype ρ] [DecidableEq ρ] (g : Database ρ X → ℝ) (P : ρ → Perm X) : ℝ := ∑ I, g I * ∏ c, wave (I c) (P c)

@[simp] theorem wave_empty (P : Perm X) : wave (∅ : Table X) P = 1 := by simp [wave, IsMatching]

/-- A table sees a permutation only at its recorded inputs. -/
theorem wave_congr {I : Table X} {P P' : Perm X} (h : ∀ e ∈ I, P e.1 = P' e.1) : wave I P = wave I P' := by
  have missing : {e ∈ I | P e.1 ≠ e.2} = {e ∈ I | P' e.1 ≠ e.2} := filter_congr fun e he => by rw [h e he]
  have joins : (∀ e ∈ I, ∀ e' ∈ I, P e.1 = e'.2 → e = e') ↔ ∀ e ∈ I, ∀ e' ∈ I, P' e.1 = e'.2 → e = e' :=
    forall₂_congr fun e he => by rw [h e he]
  simp only [wave, missing, joins]

end QuantumEvenMansour
