import ThreeXors.AnyPredicate.NoisyParities.HidingAndSparseNoise
import ThreeXors.Compression.RunningTime.CircuitForOneEntry
import ThreeXors.PublicKeys.PathHiding.PuncturingNodeKey
import ThreeXors.ThreeObjects.MatrixAndFunction.FunctionAndHintHypotheses

/-! # Two definitions of a shallow weak pseudorandom function

`HasShallowWeakPrf` unfolds to `HasWeakPrf`, the definition that the general theorem uses.

This belongs to step 6 of the plan in `NoisySamplesAndSteps`. The main theorem does not need it. -/

open scoped Classical

noncomputable section
namespace NoisyTools

/-- The two definitions unfold to the same statement. -/
theorem HasShallowWeakPrf.hasWeakPrf {n w D L : ℕ} (h : NoisyTools.HasShallowWeakPrf n w D L) :
    Pke.WeakPrfs.Lin.HasWeakPrf n w D L := h

end NoisyTools
