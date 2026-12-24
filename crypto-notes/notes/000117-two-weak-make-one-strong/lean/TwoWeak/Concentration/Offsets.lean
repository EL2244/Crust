import TwoWeak.Circuits.Tests
import TwoWeak.Concentration.Symmetric
import TwoWeak.Shuffle.WholeDeck
import TwoWeak.Statements.Concrete
import Shared.LinearAlgebra.Growth
import Shared.Probability.Concentration.Jensen

/-!
# Concentration from random offsets

This is Proposition 9.3. An acceptance probability is a bounded polynomial of low degree in the table of a function, or in the
coins of the shuffle that generates a permutation. Averaged over the offsets, it does not change when that table or those coins
are translated. Each bit has `N` translates, so by Lemma 9.2 the average is nearly constant.
-/

noncomputable section
namespace TwoWeak
open Equiv Finset Shared.Quantum Shuffle

namespace Concentration
variable {α : Type} {n ℓ d : ℕ}

/-! ## The deviation -/

/-- Half the mean absolute deviation of `f`. For the uniform law this is `Access.deviation`. -/
def dev (μ : Law α) (f : α → ℝ) : ℝ := μ.ex fun a => max (f a - μ.ex f) 0

theorem dev_le_sqrt_variance (μ : Law α) (f : α → ℝ) : dev μ f ≤ √(μ.variance f) / 2 := calc
  dev μ f ≤ μ.ex fun a => (|f a - μ.ex f| + (f a - μ.ex f)) / 2 :=
    μ.ex_mono fun a => max_le (by linarith [le_abs_self (f a - μ.ex f)]) (by linarith [neg_le_abs (f a - μ.ex f)])
  _ = (μ.ex fun a => |f a - μ.ex f|) / 2 := by rw [Law.ex_div_const, Law.ex_add, Law.ex_sub, Law.ex_const, sub_self, add_zero]
  _ ≤ √(μ.variance f) / 2 := div_le_div_of_nonneg_right (μ.ex_abs_le_sqrt_ex_sq _) zero_le_two

theorem dev_le_of_close {μ ν : Law α} {δ : ℝ} (close : Close δ ν μ) {f : α → ℝ} (range : ∀ a, f a ∈ Set.Icc 0 1) :
    dev μ f ≤ dev ν f + 2 * δ := by
  have means := abs_le.1 (close.abs_ex_sub_le (fun a => (range a).1) fun a => (range a).2)
  have excess := abs_le.1 <| close.abs_ex_sub_le (φ := fun a => max (f a - μ.ex f) 0) (fun _ => le_max_right _ _)
    fun a => max_le (by linarith [(range a).2, (ex_mem_Icc μ range).1]) zero_le_one
  have shifted : (ν.ex fun a => max (f a - μ.ex f) 0) ≤ ν.ex fun a => max (f a - ν.ex f) 0 + δ :=
    ν.ex_mono fun a => max_le (by linarith [le_max_left (f a - ν.ex f) 0, means.2]) (add_nonneg (le_max_right _ _) close.nonneg)
  rw [Law.ex_add, Law.ex_const] at shifted
  rw [dev, dev]
  linarith [excess.1]

/-- Lemma 9.2, for tables of bits that may all be translated together. -/
theorem dev_le_of_translation_invariant {J : Type} [Fintype J] [DecidableEq J] {h : (J × Block n → Bool) → ℝ}
    (degree : DegreeIn (fun c : J × Block n → Bool => c) d h) (range : ∀ c, h c ∈ Set.Icc 0 1)
    (invariant : ∀ c u, (h fun i => c (i.1, i.2 + u)) = h c) : dev (unif _) h ≤ 7 * d ^ 2 / (2 ^ n : ℝ) ^ (1 / 3 : ℝ) := by
  have symmetric := sqrt_variance_le_of_symmetric degree range (Nat.two_pow_pos n) fun i => by
    refine ⟨univ.image fun u => (i.1, i.2 + u), ?_, forall_mem_image.2 fun u _ => ?_⟩
    · rw [card_image_of_injective _ fun u v same => add_left_cancel (congrArg Prod.snd same)]
      simp
    · exact ⟨.prodCongr (.refl J) (.addRight u), (invariant · u), rfl⟩
  calc dev (unif _) h ≤ √((unif _).variance h) / 2 := dev_le_sqrt_variance _ _
    _ ≤ 14 * d ^ 2 / (2 ^ n : ℝ) ^ (1 / 3 : ℝ) / 2 := div_le_div_of_nonneg_right (by simpa using symmetric) zero_le_two
    _ = _ := by ring

/-! ## Functions -/

/-- A bounded polynomial in the table of a function, which an offset does not change, is concentrated. -/
theorem dev_le_of_withOffset {q : (Block n → Block ℓ) → ℝ} (degree : DegreeIn (fun f : Block n → Block ℓ => f) d q)
    (range : ∀ f, q f ∈ Set.Icc 0 1) (invariant : ∀ u f, q (withOffset u f) = q f) :
    dev (unif _) q ≤ 7 * (d * ℓ : ℕ) ^ 2 / (2 ^ n : ℝ) ^ (1 / 3 : ℝ) := by
  let table : (Fin ℓ × Block n → Bool) ≃ (Block n → Block ℓ) :=
    ⟨fun c x j => c (j, x), fun f i => f i.2 i.1, fun _ => rfl, fun _ => rfl⟩
  rw [← law_bijective table.bijective]
  refine dev_le_of_translation_invariant (h := fun c => q (table c)) (degree.comp fun x => ?_) (fun _ => range _)
    fun c u => invariant u (table c)
  exact ⟨univ.image (·, x), card_image_le.trans (by simp),
    fun _ _ same => funext fun j => same _ (mem_image_of_mem _ (mem_univ j))⟩

/-! ## Permutations -/

/-- A bounded polynomial in the table of a permutation, which offsets do not change, is concentrated. -/
theorem dev_le_of_withOffsets {q : Perm (Block n) → ℝ} (degree : DegreeIn (fun π : Perm (Block n) => ⇑π) d q)
    (range : ∀ π, q π ∈ Set.Icc 0 1) (invariant : ∀ u π, q (withOffsets u u π) = q π) :
    dev (unif _) q ≤ 7 * (d * (2 * rounds n n) : ℕ) ^ 2 / (2 ^ n : ℝ) ^ (1 / 3 : ℝ) + 2 * (1 / 2 ^ n) := by
  obtain ⟨K, close⟩ := exists_mixing_directions n n
  refine (dev_le_of_close close range).trans (add_le_add ?_ le_rfl)
  rw [← law_shuffle_of_injective K (coin := Prod.mk) Function.injective_id]
  refine dev_le_of_translation_invariant (degreeIn_shuffle degree K Prod.mk) (fun _ => range _) fun c u => ?_
  refine (congrArg q (Equiv.ext fun x => ?_)).trans (invariant u _)
  change _ = u + shuffle K (fun j z => c (j, z)) (x + u)
  rw [← shuffle_translate, add_comm u, add_add_cancel]

/-- A distinguisher without queries has no deviation. -/
theorem dev_eq_zero {X : Type} {Y : X → Type} {table : α → ∀ x, Y x} {f : α → ℝ} (degree : DegreeIn table 0 f) (μ : Law α) :
    dev μ f = 0 := by
  have constant (a b) : f b = f a := by
    induction degree with
    | reads S none reads => exact reads b a (by simp [card_eq_zero.1 (Nat.le_zero.1 none)])
    | add _ _ first second => exact congrArg₂ (· + ·) first second
  refine (μ.ex_congr fun a => ?_).trans (μ.ex_const 0)
  rw [μ.ex_congr (constant a), Law.ex_const, sub_self, max_self]

end Concentration
open Concentration

/-- **Proposition 9.3(a).** -/
theorem concentration_for_functions : ConcentrationForFunctions := by
  intro n ℓ s Q p test
  let q (f : Block n → Block ℓ) : ℝ := (unif (Block n)).ex fun u => p (withOffset u f)
  have degree : DegreeIn (fun f : Block n → Block ℓ => f) (2 * Q * 1) q := .ex _ fun u _ =>
    test.degreeIn_function.comp fun x => ⟨{x + u}, le_rfl, fun _ _ same => same _ (mem_singleton_self _)⟩
  have range (f) : q f ∈ Set.Icc 0 1 := ex_mem_Icc _ fun u => test.mem_Icc (hasUnitaryOracles_functionAccess n ℓ) _
  have invariant (v f) : q (withOffset v f) = q f := by
    refine Eq.trans (Law.ex_congr _ fun u => ?_) (ex_unif_equiv (Equiv.addRight v) _)
    exact congrArg p (funext fun x => congrArg f (add_assoc x u v))
  exact (dev_le_of_withOffset degree range invariant).trans_eq (by push_cast; ring)

/-- **Proposition 9.3(b).** -/
theorem concentration_for_permutations : ConcentrationForPermutations := by
  intro sides n s Q p large test
  have small : 112 * rounds n n ^ 2 + 2 ≤ 60000 * n ^ 4 := by
    have twice : 2 * rounds n n ≤ 45 * n ^ 2 := by unfold rounds; nlinarith
    linarith [Nat.pow_le_pow_left twice 2, Nat.one_le_pow 4 n (by omega)]
  let q (π : Perm (Block n)) : ℝ := (unif (Block n × Block n)).ex fun u => p (withOffsets u.1 u.2 π)
  have degree : DegreeIn (fun π : Perm (Block n) => ⇑π) (2 * Q) q := .ex _ fun u _ =>
    degreeIn_mul_mul test.degreeIn_permutation _ _
  have range (π) : q π ∈ Set.Icc 0 1 := ex_mem_Icc _ fun u => test.mem_Icc (hasUnitaryOracles_permutationAccess sides n) _
  have invariant (v π) : q (withOffsets v v π) = q π := by
    refine Eq.trans (Law.ex_congr _ fun u => ?_) (ex_unif_equiv (Equiv.addRight (v, v)) _)
    exact congrArg p (Equiv.ext fun x => by simp [withOffsets, add_assoc])
  rw [Access.deviation, permutationAccess_mean]
  obtain rfl | pos := Q.eq_zero_or_pos
  · exact (dev_eq_zero degree _).trans_le (by simp)
  have root : (2 ^ n : ℝ) ^ (1 / 3 : ℝ) ≤ 2 ^ n :=
    (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) (by norm_num)).trans_eq (Real.rpow_one _)
  have error : (1 / 2 ^ n : ℝ) ≤ Q ^ 2 / (2 ^ n : ℝ) ^ (1 / 3 : ℝ) :=
    div_le_div₀ (by positivity) (one_le_pow₀ (Nat.one_le_cast.2 pos)) (by positivity) root
  calc dev (unif _) q
    _ ≤ 7 * (2 * Q * (2 * rounds n n) : ℕ) ^ 2 / (2 ^ n : ℝ) ^ (1 / 3 : ℝ) + 2 * (Q ^ 2 / (2 ^ n : ℝ) ^ (1 / 3 : ℝ)) := by
      linarith [dev_le_of_withOffsets degree range invariant]
    _ = Q ^ 2 * (112 * rounds n n ^ 2 + 2) / (2 ^ n : ℝ) ^ (1 / 3 : ℝ) := by push_cast; ring
    _ ≤ Q ^ 2 * (60000 * n ^ 4) / (2 ^ n : ℝ) ^ (1 / 3 : ℝ) := by gcongr ?_ * ?_ / _; exact_mod_cast small
    _ = _ := by ring

end TwoWeak
