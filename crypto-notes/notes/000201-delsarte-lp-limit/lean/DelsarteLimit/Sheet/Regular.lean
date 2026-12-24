import DelsarteLimit.Sheet.Quarter
import Shared.ComplexAnalysis.Derivative

/-! # Building regular and admissible functions

Regular functions are closed under sums, products and `exp`. Admissible functions form a real vector space. -/

open Set

namespace DelsarteLimit

variable {σ ρ ρ' x : ℝ} {f g : ℂ → ℂ}

theorem regular_const (c : ℝ) : Regular ρ fun _ => c := ⟨continuousOn_const, differentiableOn_const _, fun _ _ => rfl⟩

theorem regular_id : Regular ρ fun q => q := ⟨continuousOn_id, differentiableOn_id, fun _ _ => rfl⟩

namespace Regular

theorem mono (hf : Regular ρ f) (h : ρ' ≤ ρ) : Regular ρ' f :=
  ⟨hf.1, hf.2.mono (extendedHalfDisc_mono h), fun x hx => hf.3 x (extendedHalfDisc_mono h hx)⟩

theorem differentiableAt (hf : Regular ρ f) {q : ℂ} (hq : q ∈ extendedHalfDisc ρ) : DifferentiableAt ℂ f q :=
  hf.differentiableOn.differentiableAt (isOpen_extendedHalfDisc.mem_nhds hq)

theorem continuousAt (hf : Regular ρ f) (hρ : 0 < ρ) (hx : x ∈ Icc 0 1) : ContinuousAt f x :=
  (hf.differentiableAt (ofReal_mem_extendedHalfDisc hρ hx)).continuousAt

theorem ofReal_re (hf : Regular ρ f) (hρ : 0 < ρ) (hx : x ∈ Icc 0 1) : ((f x).re : ℂ) = f x :=
  Complex.ext rfl (hf.3 x (ofReal_mem_extendedHalfDisc hρ hx)).symm

theorem add (hf : Regular ρ f) (hg : Regular ρ g) : Regular ρ fun q => f q + g q :=
  ⟨hf.1.add hg.1, hf.2.add hg.2, fun x hx => by simp [hf.3 x hx, hg.3 x hx]⟩

theorem mul (hf : Regular ρ f) (hg : Regular ρ g) : Regular ρ fun q => f q * g q :=
  ⟨hf.1.mul hg.1, hf.2.mul hg.2, fun x hx => by simp [hf.3 x hx, hg.3 x hx]⟩

theorem const_mul (c : ℝ) (hf : Regular ρ f) : Regular ρ fun q => c * f q := (regular_const c).mul hf

theorem neg (hf : Regular ρ f) : Regular ρ fun q => -f q := by simpa using hf.const_mul (-1)

theorem sub (hf : Regular ρ f) (hg : Regular ρ g) : Regular ρ fun q => f q - g q := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem pow (hf : Regular ρ f) : ∀ n : ℕ, Regular ρ fun q => f q ^ n
  | 0 => by simpa using regular_const (ρ := ρ) 1
  | n + 1 => by simpa only [pow_succ] using (hf.pow n).mul hf

theorem exp (hf : Regular ρ f) : Regular ρ fun q => Complex.exp (f q) :=
  ⟨hf.1.cexp, hf.2.cexp, fun x hx => by simp [Complex.exp_im, hf.3 x hx]⟩

end Regular

theorem admissible_zero : Admissible σ ρ fun _ => 0 := ⟨by simpa using regular_const (ρ := ρ) 0, fun _ _ => rfl⟩

namespace Admissible

theorem mono (hf : Admissible σ ρ f) (h : ρ' ≤ ρ) : Admissible σ ρ' f := ⟨hf.1.mono h, hf.2⟩

theorem add (hf : Admissible σ ρ f) (hg : Admissible σ ρ g) : Admissible σ ρ fun q => f q + g q :=
  ⟨hf.1.add hg.1, fun q hq => by simp [hf.2 q hq, hg.2 q hq]⟩

theorem const_mul (c : ℝ) (hf : Admissible σ ρ f) : Admissible σ ρ fun q => c * f q :=
  ⟨hf.1.const_mul c, fun q hq => by simp [hf.2 q hq]⟩

theorem sum {ι : Type*} {t : Finset ι} {f : ι → ℂ → ℂ} (h : ∀ i ∈ t, Admissible σ ρ (f i)) :
    Admissible σ ρ fun q => ∑ i ∈ t, f i q := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using admissible_zero
  | insert i t hi ih =>
    simpa only [Finset.sum_insert hi] using (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

end Admissible

end DelsarteLimit
