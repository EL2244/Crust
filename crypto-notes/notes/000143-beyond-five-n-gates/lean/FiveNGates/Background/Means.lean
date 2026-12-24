import FiveNGates.Background.FiniteLaw

/-! # Taking expectations in a linear inequality between indicators -/

namespace FiveNGates

open MeasureTheory

variable {Ω ι : Type} [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → ℝ} {a b : ℝ}

/-- The function is integrable, with the mean `a`. -/
structure HasMean (P : Measure Ω) (f : Ω → ℝ) (a : ℝ) : Prop where
  integrable : Integrable f P
  eq : ∫ ω, f ω ∂P = a

namespace HasMean

theorem event [IsProbabilityMeasure P] {p : Ω → Prop} (h : Measurable p) :
    HasMean P (fun ω => ind (p ω)) (P.real {ω | p ω}) :=
  ⟨Integrable.comp_measurable (g := ind) .of_finite h, integral_ind P h⟩

theorem add (hf : HasMean P f a) (hg : HasMean P g b) : HasMean P (fun ω => f ω + g ω) (a + b) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

theorem sub (hf : HasMean P f a) (hg : HasMean P g b) : HasMean P (fun ω => f ω - g ω) (a - b) :=
  ⟨hf.1.sub hg.1, by rw [integral_sub hf.1 hg.1, hf.2, hg.2]⟩

theorem mul {c : ℝ} (hf : HasMean P f a) : HasMean P (fun ω => c * f ω) (c * a) :=
  ⟨hf.1.const_mul c, by rw [integral_const_mul, hf.2]⟩

theorem sum {s : Finset ι} {f : ι → Ω → ℝ} {a : ι → ℝ} (h : ∀ i, HasMean P (f i) (a i)) :
    HasMean P (fun ω => ∑ i ∈ s, f i ω) (∑ i ∈ s, a i) :=
  ⟨integrable_finsetSum s fun i _ => (h i).1,
    (integral_finsetSum s fun i _ => (h i).1).trans (Finset.sum_congr rfl fun i _ => (h i).2)⟩

theorem le (hf : HasMean P f a) (hg : HasMean P g b) (h : ∀ ω, f ω ≤ g ω) : a ≤ b :=
  hf.2 ▸ hg.2 ▸ integral_mono hf.1 hg.1 h

end HasMean

end FiveNGates
