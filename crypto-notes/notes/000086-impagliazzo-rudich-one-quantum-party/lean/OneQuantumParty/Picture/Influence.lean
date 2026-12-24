import Shared.Quantum.Queries.Influence
import Shared.Quantum.Operators
import OneQuantumParty.Picture.Tables

/-!
# Degree and influence (Section 7.2)

`U G` is Alice's state when her table is `G`. We do not normalize `U`, so every bound carries a factor `mass U`.
-/

noncomputable section
namespace OneQuantumParty
open Finset Function Matrix Shared.Quantum
open scoped BigOperators
variable {X Y Q Q' α : Type} [DecidableEq X] {R R' : Finset X} {k k' : ℕ} {U : (X → Y) → Ket Q}

/-! ## Degree -/

/-- `U` has degree at most `k` in the values outside `R`, however the values in `R` are fixed. -/
def DegreeOutside (R : Finset X) (k : ℕ) (U : (X → Y) → Ket Q) : Prop :=
  ∀ G₀ : X → Y, DegreeIn (fun G : X → Y => G) k fun G => U (R.piecewise G₀ G)

namespace DegreeOutside

theorem const (ψ : Ket Q) : DegreeOutside R k fun _ : X → Y => ψ := fun _ => .const ψ

/-- Fixing more values does not raise the degree. -/
theorem mono (h : DegreeOutside R k U) (hR : R ⊆ R') (hk : k ≤ k') : DegreeOutside R' k' U := fun G₀ => by
  have fixed := (h G₀).comp (table' := fun G : X → Y => G) (g := fun G => R'.piecewise G₀ G) (m := 1) fun x =>
    ⟨{x}, by simp, fun G G' same => by simp [piecewise, same x (mem_singleton_self x)]⟩
  refine (fixed.mono (by omega)).congr fun G => congrArg U (funext fun x => ?_)
  by_cases hx : x ∈ R
  · simp [piecewise, hx, hR hx]
  · simp [piecewise, hx]

/-- A factor that depends only on the values in `R` does not raise the degree. -/
theorem smul (h : DegreeOutside R k U) {c : (X → Y) → ℂ} (hc : DependsOn c R) :
    DegreeOutside R k fun G => c G • U G := fun G₀ =>
  ((h G₀).map (c G₀ • ·) (smul_add _)).congr fun G =>
    congrArg (· • _) (hc fun _ hx => R.piecewise_eq_of_mem G₀ G hx).symm

theorem mulVec [Fintype Q] (h : DegreeOutside R k U) (L : Matrix Q' Q ℂ) : DegreeOutside R k fun G => L *ᵥ U G :=
  fun G₀ => (h G₀).map (L *ᵥ ·) (mulVec_add L)

end DegreeOutside

/-! ## Averaging over one value -/

variable [Fintype Y]

/-- The paper's Eₓ U: the mean over the value at `x`. -/
def meanAt (x : X) (U : (X → Y) → Ket Q) (G : X → Y) : Ket Q := 𝔼 y, U (update G x y)

@[simp] theorem meanAt_update (x : X) (U : (X → Y) → Ket Q) (G : X → Y) (y : Y) :
    meanAt x U (update G x y) = meanAt x U G := by
  simp only [meanAt, update_idem]

section
variable [Nonempty Y] [Fintype Q] (x : X) (U : (X → Y) → Ket Q) (G : X → Y) (φ : Ket Q)

theorem ex_re_braket_update :
    ((unif Y).ex fun y => (braket φ (U (update G x y))).re) = (braket φ (meanAt x U G)).re := by
  rw [ex_unif, ← Fintype.expect_eq_sum_div_card, ← Complex.re_expect]
  simp only [meanAt, braket_def, expect_apply, mul_expect, expect_sum_comm]

/-- The mean square distance from `φ` is the variance plus the square of the bias. -/
theorem ex_normSq_update_sub : ((unif Y).ex fun y => normSq (U (update G x y) - φ)) =
    ((unif Y).ex fun y => normSq (U (update G x y) - meanAt x U G)) + normSq (φ - meanAt x U G) := by
  simp only [normSq_sub, re_braket_comm (U _), Law.ex_add, Law.ex_sub, Law.ex_const_mul, Law.ex_const,
    ex_re_braket_update, ← normSq_eq_re]
  ring

end

/-! ## Influence -/

variable [Fintype X] [Nonempty Y] [Fintype Q] [Fintype Q']

/-- The mean squared length. -/
def mass (U : (X → Y) → Ket Q) : ℝ := (unif (X → Y)).ex fun G => normSq (U G)

/-- The influence of the point `x`. -/
def influence (U : (X → Y) → Ket Q) (x : X) : ℝ := (unif (X → Y)).ex fun G => normSq (U G - meanAt x U G)

theorem mass_nonneg (U : (X → Y) → Ket Q) : 0 ≤ mass U := Law.ex_nonneg _ _ fun _ => normSq_nonneg _

theorem influence_nonneg (U : (X → Y) → Ket Q) (x : X) : 0 ≤ influence U x :=
  Law.ex_nonneg _ _ fun _ => normSq_nonneg _

/-- The influence is half the mean square change when the value at `x` is drawn again. -/
theorem two_mul_influence (U : (X → Y) → Ket Q) (x : X) :
    2 * influence U x = (unif (X → Y)).ex fun G => (unif Y).ex fun y => normSq (U (update G x y) - U G) := by
  have variance := ex_resample x fun G => normSq (U G - meanAt x U G)
  simp only [meanAt_update] at variance
  rw [Law.ex_congr _ fun G => ex_normSq_update_sub x U G (U G), Law.ex_add, variance, influence, two_mul]

/-- **Inequality (7.1).** The total influence is at most the degree. -/
theorem DegreeOutside.sum_influence_le (h : DegreeOutside R k U) : ∑ x ∈ Rᶜ, influence U x ≤ k * mass U := by
  -- The inequality holds for each choice of the values in `R`, and both sides are means over this choice.
  have each (G₀ : X → Y) :
      ∑ x ∈ Rᶜ, influence (fun G => U (R.piecewise G₀ G)) x ≤ k * mass fun G => U (R.piecewise G₀ G) := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => influence_nonneg _ _).trans ?_
    have total := (h G₀).sum_ex_normSq_sub_le fun _ => unif Y
    have symm (φ ψ : Ket Q) : normSq (φ - ψ) = normSq (ψ - φ) := by rw [← normSq_neg, neg_sub]
    rw [← unif_pi, sum_congr rfl fun x _ => ((two_mul_influence (fun G => U (R.piecewise G₀ G)) x).trans
      (Law.ex_congr _ fun _ => Law.ex_congr _ fun _ => symm _ _)).symm, ← mul_sum] at total
    rw [mass]
    linarith
  have split (φ : (X → Y) → ℝ) :
      ((unif (X → Y)).ex fun G₀ => (unif (X → Y)).ex fun G => φ (R.piecewise G₀ G)) = (unif (X → Y)).ex φ := by
    rw [Law.ex_comm, unif_fun]
    exact congrArg (Law.ex · φ) (Law.pi_resample (fun _ : X => unif Y) (· ∈ R))
  have mean (x : X) (hx : x ∈ Rᶜ) :
      ((unif (X → Y)).ex fun G₀ => influence (fun G => U (R.piecewise G₀ G)) x) = influence U x := by
    have commute (G₀ G : X → Y) (y : Y) : R.piecewise G₀ (update G x y) = update (R.piecewise G₀ G) x y := by
      funext z
      by_cases hz : z = x <;> simp [piecewise, hz, mem_compl.1 hx]
    simp only [influence, meanAt, commute]
    exact split fun G => normSq (U G - meanAt x U G)
  have averaged := (unif (X → Y)).ex_mono each
  rw [Law.ex_sum, sum_congr rfl mean, Law.ex_const_mul] at averaged
  exact averaged.trans_eq (congrArg _ (split fun G => normSq (U G)))

section Measurement
variable [Fintype α] {L : α → Matrix Q' Q ℂ} (total : ∀ ψ, ∑ a, normSq (L a *ᵥ ψ) = normSq ψ) (U : (X → Y) → Ket Q)
include total

omit [DecidableEq X] in
/-- A measurement shares out the mass among its outcomes. -/
theorem sum_mass_mulVec : ∑ a, mass (fun G => L a *ᵥ U G) = mass U := by
  simp only [mass, ← Law.ex_sum, total]

/-- It shares out each influence in the same way. -/
theorem sum_influence_mulVec (x : X) : ∑ a, influence (fun G => L a *ᵥ U G) x = influence U x := by
  refine mul_left_cancel₀ (two_ne_zero (α := ℝ)) ?_
  simp only [mul_sum, two_mul_influence, ← Law.ex_sum, ← mulVec_sub, total]

end Measurement
end OneQuantumParty
