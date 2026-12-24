import OneWayToHiding.Circuits.Sanity
import OneWayToHiding.Grover.Tight
import OneWayToHiding.Line.WithoutMemory
import OneWayToHiding.Memory.Overhead
import OneWayToHiding.Segments.Extractor
import OneWayToHiding.Transform.Sanity
import OneWayToHiding.Transform.Theorems
import OneWayToHiding.Weak.Extractors

/-! # All the theorems

The lemmas of one-way to hiding are proved in their own folders. Each bound for the Fujisaki–Okamoto transform uses two of them:
`unpredictable_set` to do without the secret key, and one extractor to catch her hashing the message. -/

namespace OneWayToHiding

/-! ## One-way to hiding -/

example : ConstantLoss := constant_loss              -- Walk/Detecting.lean
example : LogarithmicLoss := logarithmic_loss        -- Walk/Finding.lean
example : DetectingCircuit := detecting_circuit      -- Memory/Theorems.lean
example : FindingCircuit := finding_circuit
example : ConstantOverhead := constant_overhead      -- Memory/Overhead.lean
example : WithoutMemory := without_memory            -- Line/WithoutMemory.lean
example : MeasuredRun := measured_run                -- Measured/Extractors.lean
example : WithoutTest := without_test
example : UnpredictableSet := unpredictable_set
example : TestIsNeeded := test_is_needed             -- Grover/Tight.lean
example : AmplifiedSegment := amplified_segment      -- Segments/Extractor.lean
example : WeakMeasurements := weak_measurements      -- Weak/Extractors.lean
example : ForwardsOnly := forwards_only

/-! ## The transform -/

theorem transform_by_walk : TransformByWalk := TransformByWalk.of unpredictable_set detecting_circuit
theorem transform_in_strict_time : TransformInStrictTime := TransformInStrictTime.of unpredictable_set detecting_circuit
theorem transform_by_measured_run : TransformByMeasuredRun := TransformByMeasuredRun.of unpredictable_set measured_run
theorem transform_by_segment : TransformBySegment := TransformBySegment.of unpredictable_set amplified_segment
theorem transform_one_way : TransformOneWay := TransformOneWay.of unpredictable_set without_test
theorem transform_deterministic : TransformDeterministic := TransformDeterministic.of unpredictable_set weak_measurements

end OneWayToHiding
