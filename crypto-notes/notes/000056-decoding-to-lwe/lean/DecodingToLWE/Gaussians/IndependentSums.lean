import Shared.Probability.Product

/-! # Sums of independent samples -/

noncomputable section
namespace DecodingToLWE
variable {G ι : Type} [AddCommMonoid G] [Finite ι]

/-- The sum of independent samples from `μ` and `ν`. -/
def convolve (μ ν : Law G) : Law G := μ.bind fun x => ν.map (x + ·)

theorem convolve_assoc (μ ν ρ : Law G) : convolve (convolve μ ν) ρ = convolve μ (convolve ν ρ) :=
  Law.ext' fun _ => by simp only [convolve, Law.ex_bind, Law.ex_map, add_assoc]

@[simp] theorem convolve_zero (μ : Law G) : convolve μ (.pure 0) = μ :=
  Law.ext' fun _ => by simp only [convolve, Law.ex_bind, Law.ex_map, Law.ex_pure, add_zero]

/-- The sum of independent samples from the laws `μ j` with `j` in `S`. -/
def sumOver (S : Finset ι) (μ : ι → Law G) : Law G := (Law.pi μ).map fun x => ∑ j ∈ S, x j

@[simp] theorem sumOver_empty (μ : ι → Law G) : sumOver ∅ μ = .pure 0 := by simp [sumOver]

theorem sumOver_insert [DecidableEq ι] {S : Finset ι} {j : ι} (h : j ∉ S) (μ : ι → Law G) :
    sumOver (insert j S) μ = convolve (μ j) (sumOver S μ) := Law.ext' fun f => by
  simp only [convolve, sumOver, Law.ex_bind, Law.ex_map]
  rw [Law.ex_pi_update μ j, Law.ex_comm]
  refine Law.ex_congr _ fun a => Law.ex_congr _ fun x => congrArg f ?_
  rw [Finset.sum_insert h, Function.update_self, Finset.sum_update_of_notMem h]

end DecodingToLWE
