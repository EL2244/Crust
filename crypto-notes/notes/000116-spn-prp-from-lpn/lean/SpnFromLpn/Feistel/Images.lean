import SpnFromLpn.Keyed.Convolution

/-! # Fixed queries to a random permutation -/

noncomputable section
namespace SpnFromLpn.Feistel
open Equiv Fintype

variable {X ι : Type}

/-- The images of the points `x i` under one random permutation. -/
def images (μ : Law (Perm X)) (x : ι → X) : Law (ι → X) := μ.map fun π i => π (x i)

theorem images_mul (ν μ : Law (Perm X)) (x : ι → X) : images (ν * μ) x = (images μ x).bind (images ν) :=
  Law.ext' fun φ => Law.ex_comm ν μ fun g f => φ fun i => g (f (x i))

/-- The images of any `q` distinct points are within `q² δ` of independent uniform values. -/
def Randomizes [Finite X] [Nonempty X] (δ : ℝ) (μ : Law (Perm X)) : Prop :=
  ∀ (ι : Type) [Fintype ι] (x : ι → X), Function.Injective x → Close (card ι ^ 2 * δ) (images μ x) (unif (ι → X))

end SpnFromLpn.Feistel
