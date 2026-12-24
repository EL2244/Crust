import Toolkit.Background.Probability.Independence
/-! The basic bounds on advantages. -/
namespace Toolkit
noncomputable section
open Classical Law
variable {X X' Y S : Type}

/-- The acceptance probability of a test. -/
def acc (D : X → Law Bool) (x : X) : ℝ := (D x).pr (· = true)

theorem acc_nonneg (D : X → Law Bool) (x : X) : 0 ≤ acc D x := pr_nonneg _ _

theorem acc_le_one (D : X → Law Bool) (x : X) : acc D x ≤ 1 := pr_le_one _ _

@[simp] theorem acc_bind (f : X → Law X') (D : X' → Law Bool) :
    acc (fun x => f x >>= D) = fun x => (f x).ex (acc D) := funext fun _ => pr_bind' _ _ _

namespace Decision

theorem adv_eq (P : Decision X) (D : X → Law Bool) : P.adv D = |P.real.ex (acc D) - P.random.ex (acc D)| := by
  rw [adv, pr_bind', pr_bind']; rfl

theorem adv_nonneg (P : Decision X) (D : X → Law Bool) : 0 ≤ P.adv D := abs_nonneg _

/-- Running `f` before the test is testing the two images. -/
theorem adv_comp (P : Decision X) (f : X → Law X') (D : X' → Law Bool) :
    P.adv (fun x => f x >>= D) = (⟨P.real >>= f, P.random >>= f⟩ : Decision X').adv D := by
  simp only [adv, bind_assoc]

/-- `f` sends real to real and random to random: no loss. -/
theorem adv_of_maps {P : Decision X} {Q : Decision X'} {f : X → Law X'}
    (h1 : P.real >>= f = Q.real) (h0 : P.random >>= f = Q.random) (D : X' → Law Bool) :
    Q.adv D = P.adv fun x => f x >>= D := by rw [adv_comp, h1, h0]

theorem adv_triangle (μ ν ρ : Law X) (D : X → Law Bool) :
    (⟨μ, ρ⟩ : Decision X).adv D ≤ (⟨μ, ν⟩ : Decision X).adv D + (⟨ν, ρ⟩ : Decision X).adv D := abs_sub_le _ _ _

/-- Hybrid argument. -/
theorem adv_hybrid (H : ℕ → Law X) (k : ℕ) (D : X → Law Bool) :
    (⟨H k, H 0⟩ : Decision X).adv D ≤ ∑ j ∈ Finset.range k, (⟨H (j + 1), H j⟩ : Decision X).adv D := by
  induction k with
  | zero => simp [adv]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    linarith [adv_triangle (H (k + 1)) (H k) (H 0) D]

end Decision

theorem Search.adv_nonneg (P : Search X S Y) (A : X → Law Y) : 0 ≤ P.adv A := ex_nonneg _ _ fun _ => pr_nonneg _ _

/-! ## Rounding up a bound -/

theorem div_le_mul {p L : ℝ} (L0 : 0 < L) (hp : L⁻¹ ≤ p) (ε : ℝ) (ε0 : 0 ≤ ε) : ε / p ≤ L * ε :=
  (div_le_div_of_nonneg_left ε0 (inv_pos.2 L0) hp).trans (by simp [mul_comm])

theorem half_pow_le {k l : ℕ} (h : l ≤ k) : ((2 : ℕ) : ℝ)⁻¹ ^ k ≤ 2⁻¹ ^ l :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

end
end Toolkit
