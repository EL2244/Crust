import OTCombiners.Definitions.RandomOracle
import OTCombiners.Background.ProductMeasure
/-! # The mean over the random oracle is a finite average -/
noncomputable section
namespace OTCombiners
open MeasureTheory

/-- The strings of at most `L` bits. -/
abbrev Short (L : ℕ) := {v : Bitstring // v.length ≤ L}

instance (L : ℕ) : Finite (Short L) := List.finite_length_le Bool L

/-- The oracle that has the given values on short strings, and is 0 on the others. -/
def extendHash {L : ℕ} (table : Short L → Bool) (v : Bitstring) : Bool :=
  if h : v.length ≤ L then table ⟨v, h⟩ else false

theorem extendHash_restrict {L : ℕ} (H : Bitstring → Bool) {v : Bitstring} (short : v.length ≤ L) :
    extendHash (fun v : Short L => H v) v = H v := dite_eq_left short

theorem integral_randomH_of_short {L : ℕ} {f : (Bitstring → Bool) → ℝ} (g : (Short L → Bool) → ℝ)
    (h : ∀ H, f H = g fun v => H v) : ∫ H, f H ∂randomH = (unif (Short L → Bool)).ex g := by
  have := Fintype.ofFinite (Short L)
  rw [funext h, ← integral_map (f := g) (Measurable.aemeasurable (by fun_prop)) (by fun_prop), randomH,
    Measure.map_infinitePi_infinitePi_of_inj Subtype.val_injective, Measure.infinitePi_eq_pi, integral_pi_uniformOn]

end OTCombiners
