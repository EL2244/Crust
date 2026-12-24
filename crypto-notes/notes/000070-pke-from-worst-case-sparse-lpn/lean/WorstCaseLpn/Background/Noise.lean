import Shared.Algebra.Hamming
import Shared.Cryptography.OneWay.Counting
import Shared.Probability.Concentration.Hoeffding
import Shared.Probability.Fourier.Bias

/-! # Noise and its bias (Section 5.1) -/

noncomputable section
namespace WorstCaseLpn
open Complexity Cryptography Finset

variable {I J K : Type} {β γ : ℝ}

/-- Independent bits of bias `β`, which is the rate `(1 - β) / 2`. -/
def noise (I : Type) [Finite I] (β : ℝ) : Law (I → F2) := bernoulliBits I ((1 - β) / 2)

section
variable [Finite I] [Finite J]

theorem noise_one : noise I 1 = Law.pure 0 := by
  simp only [noise, bernoulliBits, bernoulliBit, sub_self, zero_div, coin_zero, Law.map_pure]
  exact Law.pi_pure 0

/-- Adding noise multiplies the biases. -/
theorem noise_add (β0 : 0 ≤ β) (β1 : β ≤ 1) (γ0 : 0 ≤ γ) (γ1 : γ ≤ 1) :
    ((noise I β).bind fun e => (noise I γ).map (e + ·)) = noise I (β * γ) := by
  have sum := bernoulli_add (ι := I) (p := (1 - γ) / 2) (q := (1 - β) / 2) (by linarith) (by linarith) (by linarith) (by linarith)
  rw [show (1 - γ) / 2 * (1 - (1 - β) / 2) + (1 - (1 - γ) / 2) * ((1 - β) / 2) = (1 - β * γ) / 2 by ring] at sum
  exact (Law.bind_congr _ fun e => Law.map_congr _ fun e' => add_comm e e').trans sum.symm

/-- Any rate can be raised to a higher one, up to 1/2, by adding noise. -/
theorem exists_added_noise {μ μ' : ℝ} (le : μ ≤ μ') (half : μ' ≤ 1 / 2) :
    ∃ added : Law (I → F2), bernoulliBits I μ' = added.bind fun e' => (bernoulliBits I μ).map (· + e') := by
  have clamp (p : ℝ) : bernoulliBits I p = bernoulliBits I (max 0 (min 1 p)) := by
    simp only [bernoulliBits, bernoulliBit, ← coin_eq_clamp]
  rw [clamp μ, clamp μ']
  obtain ⟨q, -, -, added⟩ := exists_bernoulli_add (ι := I) (le_max_left 0 (min 1 μ))
    (max_le_max le_rfl (min_le_min le_rfl le)) (max_le (by norm_num) ((min_le_right 1 μ').trans half))
  exact ⟨_, added⟩

/-- Distinct bits of noise are noise. -/
theorem noise_comp {f : J → I} (distinct : Function.Injective f) : ((noise I β).map fun e j => e (f j)) = noise J β :=
  Law.pi_map_comp (fun _ : I => bernoulliBit _) distinct

theorem noise_sum : noise (I ⊕ J) β = (noise I β).bind fun e => (noise J β).map (Sum.elim e) := Law.pi_sumElim _

theorem pr_noise_ne_zero (β0 : 0 ≤ β) (β1 : β ≤ 1) (i : I) : ((noise I β).pr fun e => e i ≠ 0) = (1 - β) / 2 := by
  rw [noise, bernoulliBits, Law.pr_pi_apply (fun _ : I => bernoulliBit _) i (· ≠ 0), Law.pr_eq,
    ex_bernoulliBit (by linarith) (by linarith)]
  simp

end

variable [Fintype K]

/-- Fewer than half of the bits are ones. -/
def Minority (e : K → F2) : Prop := 2 * hammingNorm e < Fintype.card K

theorem minority_iff {e : K → F2} : Minority e ↔ Fintype.card K < 2 * #{t | e t = 0} := by
  rw [Minority, ← card_zero_add_hammingNorm e]
  omega

/-- Such errors are outvoted. -/
theorem Minority.majority_eq {e : K → F2} (few : Minority e) (b : F2) : (majority fun t => b + e t) = b := by
  by_contra wrong
  have := two_mul_card_le_of_majority_ne wrong
  simp only [add_eq_left] at this
  exact (minority_iff.1 few).not_ge this

/-- **Inequality (5.1).** -/
theorem pr_not_minority (β0 : 0 ≤ β) (β1 : β ≤ 1) :
    ((noise K β).pr fun e => ¬Minority e) ≤ Real.exp (-(β ^ 2 * Fintype.card K / 2)) := by
  have clean : 1 / 2 + β / 2 ≤ (bernoulliBit ((1 - β) / 2)).pr (· = 0) := by
    rw [← Law.mass_def, mass_bernoulliBit (by linarith) (by linarith), ite_eq_right zero_ne_one]
    linarith
  simp only [minority_iff, not_lt]
  exact (Law.hoeffding_majority (fun _ : K => bernoulliBit _) (fun _ b => b = 0) (fun _ => clean) (by linarith)).trans_eq
    (congrArg Real.exp (by ring))

end WorstCaseLpn
