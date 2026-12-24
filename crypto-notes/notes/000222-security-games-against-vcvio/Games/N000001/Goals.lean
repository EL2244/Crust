import Games.N000001.Committee
import Common.Threshold.Proof.Hierarchy
/-! The strong goal also contains EUF-CMA of the committee. -/
open Sylvanite Common Common.Threshold Classical
namespace Games.N000001
variable {τ : Types} {O : Type} {RO : O → Type} {S : Threshold.Scheme τ O RO} {N : Network S} {M : Model S}

/-- For each choice of marks. -/
theorem committee_strong (C) (hN : N.Honest) (hM : Bears M) (E level s₀ A) (K : Marking S) :
    (law E ((N.scheme M C).euf A) true).toReal ≤ M.adv E C (M.strong K level) ((fun f => (f, f.sig)) <$> N.plays s₀ A ·) :=
  (committee_le C hN hM E level s₀ A _ (.tail _ (.tail _ (.head _)))).trans
    ((Proof.hierarchy τ O RO S M E C _ K fun c B h => (hM c B h).1).2.2 level).2.2

end Games.N000001
