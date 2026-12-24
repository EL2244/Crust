import ThreeXors.Compression.NoiseSystem.WeakerSecurityBounds
import ThreeXors.Compression.RunningTime.CircuitForOneEntry
import ThreeXors.GeneralTheorem.Parameters.MonotonicityOfHypotheses
import ThreeXors.IndependentFactors.QuadraticGenerator.WeakeningHypotheses
import ThreeXors.IndependentFactors.RunningTime.NoiseFactorSites
import ThreeXors.IndependentFactors.Shifts.Hybrids.EntriesAndParts
import ThreeXors.IndependentFactors.Shifts.Windows.RemainderLiteralsAndGrids
import ThreeXors.Pads.Tree.MonotonicityOfPads
import ThreeXors.Pads.TwoPartDecomposition.MasksAndLookupMatrices
import ThreeXors.PublicKeys.PathHiding.MonotonicityOfEncodings
import ThreeXors.PublicKeys.PathHiding.PuncturingNodeKey

/-! # Weakening the depth and the level of pads

Two further ways to weaken the three objects: a larger depth for the weak pseudorandom function, and a lower level for
the pads. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 1024
namespace Pke.WeakPrfs.Lin
open Filter Notions Pke.Keys Pke.BiasedNoise Pke.IndependentFactors Pke.Split Pke.LookupMatrices

/-- (Shallow) persists when the bound on the depth grows. -/
theorem HasWeakPrf.deep {n w D D' L : ℕ} (h : HasWeakPrf n w D L) (le : D ≤ D') : HasWeakPrf n w D' L :=
  let ⟨κ, π, f, a, b, c, d, e⟩ := h
  ⟨κ, π, f, a, b, c.mono le le_rfl, d, e⟩

/-- (Pads) persists at lower levels. -/
theorem hasPads_mono {n g u L L' : ℕ} (h : HasPads n g u L) (le : L' ≤ L) : HasPads n g u L' :=
  fun τ floor ka k m fits six pos =>
    let ⟨lam, H⟩ := h τ floor ka k m fits six pos
    ⟨lam, fun label col d hd =>
      let ⟨s, H⟩ := H label col d hd
      ⟨s, H.mono le_rfl (Nat.pow_le_pow_right two_pos le) (lv_le le)⟩⟩

end Pke.WeakPrfs.Lin
