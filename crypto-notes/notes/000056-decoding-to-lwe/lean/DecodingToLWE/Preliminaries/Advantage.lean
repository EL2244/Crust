import DecodingToLWE.Preliminaries.Probability.Experiments

/-! # Decision problems, search problems and advantage

Inside the proof a problem is known by its advantage function, which maps a randomized algorithm `X → Law Y` to a real
number. So one notion of reduction serves for decision and for search. -/

noncomputable section
namespace DecodingToLWE
open Classical
variable {X X' Y S : Type}

/-- The problem of distinguishing two distributions. -/
@[ext] structure Decision (X : Type) where
  real : Law X
  random : Law X

/-- The advantage of the distinguisher `D`. -/
def Decision.adv (P : Decision X) (D : X → Law Bool) : ℝ :=
  |(P.real >>= D).pr (· = true) - (P.random >>= D).pr (· = true)|

/-- The problem of distinguishing `μ` from the uniform distribution. It is hard when `μ` is pseudorandom. -/
def vsUniform {α : Type} [Finite α] [Nonempty α] (μ : Law α) : Decision α := ⟨μ, unif α⟩

/-- Given `x` sampled from `𝒞`, distinguish a sample of `κ x` from a uniform value. -/
def given {C Y : Type} [Finite Y] [Nonempty Y] (𝒞 : Law C) (κ : C → Law Y) : Decision (C × Y) where
  real := do let x ← 𝒞; let y ← κ x; pure (x, y)
  random := do let x ← 𝒞; let y ← unif Y; pure (x, y)

/-- A search problem: `gen` samples an instance and a hidden value, and `win` says which answers are correct. -/
structure Search (X S Y : Type) where
  gen : Law (X × S)
  win : X → S → Y → Prop

/-- The success probability of `A`. -/
def Search.adv (P : Search X S Y) (A : X → Law Y) : ℝ := P.gen.ex fun p => (A p.1).pr (P.win p.1 p.2)

/-- The probability that `D` accepts `x`. -/
def acc (D : X → Law Bool) (x : X) : ℝ := (D x).pr (· = true)

theorem acc_nonneg (D : X → Law Bool) (x : X) : 0 ≤ acc D x := pr_nonneg _ _

theorem acc_le_one (D : X → Law Bool) (x : X) : acc D x ≤ 1 := pr_le_one _ _

namespace Decision

theorem adv_eq (P : Decision X) (D : X → Law Bool) : P.adv D = |P.real.ex (acc D) - P.random.ex (acc D)| := by rfl

theorem adv_le_statDist (P : Decision X) (D : X → Law Bool) : P.adv D ≤ statDist P.real P.random :=
  (close_statDist _ _).abs_ex_sub_le (acc_nonneg D) (acc_le_one D)

theorem adv_comp (P : Decision X) (f : X → Law X') (D : X' → Law Bool) :
    P.adv (fun x => f x >>= D) = (⟨P.real >>= f, P.random >>= f⟩ : Decision X').adv D := by rfl

/-- A map that sends the two cases of `P` to those of `Q` turns a distinguisher for `Q` into one for `P`. -/
theorem adv_of_maps {P : Decision X} {Q : Decision X'} {f : X → Law X'}
    (h1 : P.real >>= f = Q.real) (h0 : P.random >>= f = Q.random) (D : X' → Law Bool) :
    Q.adv D = P.adv fun x => f x >>= D := by rw [adv_comp, h1, h0]

theorem adv_triangle (μ ν ρ : Law X) (D : X → Law Bool) :
    (⟨μ, ρ⟩ : Decision X).adv D ≤ (⟨μ, ν⟩ : Decision X).adv D + (⟨ν, ρ⟩ : Decision X).adv D := abs_sub_le _ _ _

theorem adv_symm (μ ν : Law X) (D : X → Law Bool) : (⟨μ, ν⟩ : Decision X).adv D = (⟨ν, μ⟩ : Decision X).adv D :=
  abs_sub_comm _ _

/-- The hybrid argument. -/
theorem adv_hybrid (H : ℕ → Law X) (k : ℕ) (D : X → Law Bool) :
    (⟨H k, H 0⟩ : Decision X).adv D ≤ ∑ j ∈ Finset.range k, (⟨H (j + 1), H j⟩ : Decision X).adv D := by
  simpa only [adv, Real.dist_eq, abs_sub_comm] using dist_le_range_sum_dist (fun j => (H j >>= D).pr (· = true)) k

end Decision
end DecodingToLWE
