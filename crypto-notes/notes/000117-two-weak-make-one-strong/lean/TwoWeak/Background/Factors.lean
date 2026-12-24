import TwoWeak.Definitions.Groups
import Shared.Probability.Basic

/-! # Products of independent random elements -/

noncomputable section
namespace TwoWeak
variable {G : Type}

@[simp] theorem factors_zero (μ : ℕ → Law G) : factors μ 0 = .pure [] := Law.ext' fun f => by simp [factors]

theorem factors_succ (μ : ℕ → Law G) (m : ℕ) :
    factors μ (m + 1) = (μ 0).bind fun g => (factors (fun j => μ (j + 1)) m).map (g :: ·) := Law.ext' fun f => by
  rw [factors, Law.pi_finCons]
  simp [factors, List.ofFn_succ]

variable [Group G] (μ : Law G) (f : G → ℝ)

@[simp] theorem ex_power_zero : (power μ 0).ex f = f 1 := by simp [power]

theorem ex_power_succ (m : ℕ) : (power μ (m + 1)).ex f = μ.ex fun g => (power μ m).ex fun h => f (g * h) := by
  simp [power, factors_succ]

/-- The product of members with independent uniform keys. -/
theorem law_prod_ofFn {K : Type} [Finite K] [Nonempty K] (member : K → G) (m : ℕ) :
    (law fun keys : Fin m → K => (List.ofFn fun j => member (keys j)).prod) = power (law member) m := by
  simp only [power, factors, law]
  rw [Law.pi_map (fun _ : Fin m => unif K) fun _ => member, unif_fun]
  rfl

end TwoWeak
