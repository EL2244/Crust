import ShannonKEM.Quantum.Solver.Columns
import Shared.Probability.Fourier.Binary
import Shared.Probability.RandomLinear
/-!
# Recombining rows makes one instance look like many

Before each run, random combinations of `c` spare rows are added to the other rows. For a fixed
matrix these sums are a tiny part of all matrices, but they estimate the mean of any function as well
as `2^c` independent samples. The reason is that the mean over the combinations keeps a Fourier
coefficient only if its frequency is orthogonal to all the spare rows.
-/
noncomputable section
namespace ShannonKEM.KEM.Solver
open Finset Sum Cube
variable {ι J γ : Type} [Fintype ι] [Fintype J] [Fintype γ]

/-- What the combinations `Λ` of the spare rows `S` add to a matrix. -/
def added (S : J → γ → ZMod 2) (Λ : γ → Bits ι) : J × ι → ZMod 2 := fun p => S p.1 ⬝ᵥ fun g => Λ g p.2

/-- A way to draw the combinations `Λ` of the spare rows `γ` that are added to the rows `ι`. For uniform
spare rows `S`, the mean over `Λ` loses each frequency `y ≠ 0`, except with probability `2^-c`. -/
structure Mixer (γ ι : Type) [Fintype γ] [Fintype ι] where
  law : Law (γ → Bits ι)
  loses : ∀ {J : Type} [Fintype J] {y : J × ι → ZMod 2}, y ≠ 0 →
    (unif (J → γ → ZMod 2)).ex (fun S => law.ex (fun Λ => bitSign (y ⬝ᵥ added S Λ)) ^ 2) ≤
      1 / 2 ^ Fintype.card γ

/-- A uniform matrix, as the family of its entries. -/
theorem ex_entries {A : Type} [Fintype A] (φ : (A → Bits ι) → ℝ) :
    (unif (A → Bits ι)).ex φ = (unif (A × ι → ZMod 2)).ex fun x => φ fun a i => x (a, i) :=
  ex_of_inverse (fun (x : A × ι → Bit) a i => x (a, i)) (fun x p => x p.1 p.2) (fun _ => rfl)
    (fun _ => rfl) φ

/-- The mean over uniform bits `θ` keeps a frequency only if the frequency does not see them. -/
theorem ex_kept {Ω : Type} (μ : Law Ω) (seen : Ω → ι → ZMod 2) :
    μ.ex (fun S => (unif (ι → ZMod 2)).ex (fun θ => bitSign (seen S ⬝ᵥ θ)) ^ 2) =
      μ.pr (seen · = 0) := by
  classical
  rw [Law.pr_eq]
  refine μ.ex_congr fun S => ?_
  rw [ex_bitSign_dotProduct]
  split_ifs <;> norm_num

variable (γ ι) in
/-- Uniform combinations. -/
def Mixer.uniform : Mixer γ ι where
  law := unif _
  loses {J _ y} hy := by
    classical
    obtain ⟨⟨j, i⟩, h⟩ := Function.ne_iff.1 hy
    have orthogonal := pr_eq_of_unif (law_sum_smul (V := γ → ZMod 2) (c := fun j => y (j, i))
      (Function.ne_iff.2 ⟨j, h⟩)) 0
    rw [Fintype.card_fun, ZMod.card] at orthogonal
    push_cast at orthogonal
    refine le_of_eq_of_le (Eq.trans (Law.ex_congr _ fun S => ?_)
      (ex_kept _ fun (S : J → γ → ZMod 2) (q : γ × ι) => ∑ j, y (j, q.2) * S j q.1))
      (le_trans (Law.pr_mono _ fun S all => funext fun g => ?_) orthogonal.le)
    · refine congrArg (· ^ 2) ((ex_entries _).trans (Law.ex_congr _ fun Λ => congrArg bitSign ?_))
      show ∑ p, y p * ∑ g, S p.1 g * Λ (g, p.2) = _
      simp only [dotProduct, Fintype.sum_prod_type_right, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    · simpa using congrFun all (g, i)

theorem Mixer.recombining_flat (mixer : Mixer γ ι) (f : (J × ι → ZMod 2) → ℝ)
    (centered : (unif _).ex f = 0) :
    (unif (J → γ → ZMod 2)).ex (fun S => (unif (J × ι → ZMod 2)).ex fun x =>
      mixer.law.ex (fun Λ => f (x + added S Λ)) ^ 2) ≤
    1 / 2 ^ Fintype.card γ * (unif _).ex fun x => f x ^ 2 := by
  classical
  simp only [← parseval_coeffAt, coeffAt_ex, coeffAt_comp_add, Law.ex_mul_const, mul_pow, Law.ex_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases h : y = 0
  · simp [h, coeffAt_zero, centered]
  · exact mul_le_mul_of_nonneg_right (mixer.loses h) (sq_nonneg _)

/-- **Recombining rows.** `S` holds the spare rows, and `Λ` the combinations. -/
theorem Mixer.recombining (mixer : Mixer γ ι) (ψ : (J → Bits ι) → ℝ) :
    (unif (J → Bits γ)).ex (fun S => (unif (J → Bits ι)).ex fun X =>
      (mixer.law.ex (fun Λ => ψ fun j => X j + combine (S j) Λ) - (unif _).ex ψ) ^ 2) ≤
    1 / 2 ^ Fintype.card γ * (unif _).variance ψ := by
  have product (s : Bits γ) (Λ : γ → Bits ι) : combine s Λ = fun i => ∑ g, s g * Λ g i :=
    funext fun i => (combine_apply s Λ i).trans (dotProduct_comm _ _)
  rw [Law.variance]
  obtain ⟨m, hm⟩ : ∃ m, (unif _).ex ψ = m := ⟨_, rfl⟩
  have bound := mixer.recombining_flat (fun x => ψ (fun j i => x (j, i)) - m)
    (by rw [Law.ex_sub, Law.ex_const]; exact sub_eq_zero.2 ((ex_entries ψ).symm.trans hm))
  simp only [Law.ex_sub, Law.ex_const] at bound
  rw [hm, ex_entries fun a => (ψ a - m) ^ 2]
  simp only [product]
  exact (Law.ex_congr _ fun S => ex_entries _).trans_le bound

end ShannonKEM.KEM.Solver
