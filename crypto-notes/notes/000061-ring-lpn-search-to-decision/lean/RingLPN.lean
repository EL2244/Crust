import RingLPN.Sanity
import RingLPN.Sparse.Consequences

/-!
# Search to decision for low-noise ring-LPN

Every statement of `RingLPN/Statements.lean`, with the theorem that proves it.
-/

namespace RingLPN

example : LogarithmicLoss := logarithmic_loss
example : ConstantLoss := constant_loss
example : WiderRange := wider_range
example : FewSamples := few_samples
example : DecisionFromSearch := decision_from_search
example : SlowLoss := slow_loss
example : SearchIffDecision := search_iff_decision
example : ExactWeight := exact_weight
example : SparseSecrets := sparse_secrets
example : NormalFormReductions := normal_form_reductions
example : HQCForm := hqc_form
example : Truncation := truncation
example : HQCFromSearch := hqc_from_search

end RingLPN
