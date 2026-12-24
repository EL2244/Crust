import Shared.Probability.Basic
import Shared.LinearAlgebra.Convexity

/-!
# Averaging over the shared noise

Once the noise E' of the first n rows is fixed, the blocks are independent. Each bound for a block then has a factor
exp Λ that depends on E'. An unlucky E' is unlucky for all blocks together, so for m blocks we ask that exp (m Λ) has
mean at most 1. By convexity, a product of m such factors then has mean at most 1 too. This replaces the paper's
table of cases for the weight of E'.
-/

noncomputable section
namespace ConstantNoise.Failure
open Real Classical
variable {Θ : Type} {noise : Law Θ} {typical : Θ → Prop} {m r : ℕ} {Λ Λ' f g : Θ → ℝ} {u v : ℝ}

/-- The factor exp Λ is tame if its `m`-th power has mean at most 1. -/
def Tame (noise : Law Θ) (m : ℕ) (Λ : Θ → ℝ) : Prop := (noise.ex fun θ => exp (m * Λ θ)) ≤ 1

theorem tame_zero : Tame noise m fun _ => 0 := by simp [Tame]

theorem Tame.mix (h : Tame noise m Λ) (h' : Tame noise m Λ') {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (total : a + b = 1) :
    Tame noise m fun θ => a * Λ θ + b * Λ' θ := by
  have convex (θ) : exp (m * (a * Λ θ + b * Λ' θ)) ≤ a * exp (m * Λ θ) + b * exp (m * Λ' θ) := by
    rw [mul_add, mul_left_comm _ a, mul_left_comm _ b]
    exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb total
  refine (noise.ex_mono convex).trans ?_
  rw [Law.ex_add, Law.ex_const_mul, Law.ex_const_mul]
  linarith [mul_le_mul_of_nonneg_left h ha, mul_le_mul_of_nonneg_left h' hb]

/-- On typical noise `f` has mean at most `v`. It has used up only `r` of the `m` factors: the bound still holds if it is
multiplied by the others. -/
def MeanAtMost (noise : Law Θ) (typical : Θ → Prop) (m r : ℕ) (f : Θ → ℝ) (v : ℝ) : Prop :=
  ∀ (others : ℕ) (Λ : Θ → ℝ), others + r ≤ m → Tame noise m Λ →
    (noise.ex fun θ => (if typical θ then exp (others * Λ θ) else 0) * f θ) ≤ v

namespace MeanAtMost

theorem const (hv : 0 ≤ v) : MeanAtMost noise typical m r (fun _ => v) v := by
  intro others Λ few tame
  rw [Law.ex_mul_const]
  refine mul_le_of_le_one_left hv ((noise.ex_mono (ψ := fun θ => exp (others * Λ θ)) fun θ => ?_).trans ?_)
  · split_ifs
    exacts [le_rfl, (exp_pos _).le]
  rcases others.eq_zero_or_pos with rfl | positive
  · simp
  have m0 : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have le : (others : ℝ) / m ≤ 1 := (div_le_one m0).2 (Nat.cast_le.2 (by omega))
  refine le_trans (le_of_eq (noise.ex_congr fun θ => ?_))
    (tame.mix tame_zero (a := others / m) (b := 1 - others / m) (by positivity) (by linarith) (by ring))
  dsimp only
  rw [mul_zero, add_zero, ← mul_assoc, mul_div_cancel₀ _ m0.ne']

theorem mono (h : MeanAtMost noise typical m r f u) (le : ∀ θ, typical θ → g θ ≤ f θ) (hv : u ≤ v) :
    MeanAtMost noise typical m r g v := fun others Λ few tame => by
  refine (noise.ex_mono fun θ => ?_).trans ((h others Λ few tame).trans hv)
  split_ifs with hθ
  · exact mul_le_mul_of_nonneg_left (le θ hθ) (exp_pos _).le
  · simp

theorem add (h : MeanAtMost noise typical m r f u) (h' : MeanAtMost noise typical m r g v) :
    MeanAtMost noise typical m r (fun θ => f θ + g θ) (u + v) := fun others Λ few tame => by
  simp only [mul_add, Law.ex_add]
  exact add_le_add (h others Λ few tame) (h' others Λ few tame)

/-- One more block brings one more factor. -/
theorem factor (h : MeanAtMost noise typical m r f v) (tame' : Tame noise m Λ') (hu : 0 ≤ u) :
    MeanAtMost noise typical m (r + 1) (fun θ => u * (exp (Λ' θ) * f θ)) (u * v) := fun others Λ few tame => by
  have mixed := h (others + 1) _ (by omega)
    (tame.mix tame' (a := others / (others + 1)) (b := 1 / (others + 1)) (by positivity) (by positivity) (by field_simp))
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left mixed hu)
  rw [← Law.ex_const_mul]
  refine noise.ex_congr fun θ => ?_
  rw [show ((others + 1 : ℕ) : ℝ) * (others / (others + 1) * Λ θ + 1 / (others + 1) * Λ' θ) = others * Λ θ + Λ' θ by
    push_cast; field_simp, exp_add]
  split_ifs <;> ring

theorem sum {ι : Type} (s : Finset ι) {f : ι → Θ → ℝ} {v : ι → ℝ} (h : ∀ i ∈ s, MeanAtMost noise typical m r (f i) (v i)) :
    MeanAtMost noise typical m r (fun θ => ∑ i ∈ s, f i θ) (∑ i ∈ s, v i) := fun others Λ few tame => by
  simp only [Finset.mul_sum, Law.ex_sum]
  exact Finset.sum_le_sum fun i hi => h i hi others Λ few tame

/-- When all `m` factors are used up, this is a plain bound on the mean. -/
theorem ex_le (h : MeanAtMost noise typical m m f v) : (noise.ex fun θ => if typical θ then f θ else 0) ≤ v := by
  simpa using h 0 _ (by omega) tame_zero

end MeanAtMost
end ConstantNoise.Failure
