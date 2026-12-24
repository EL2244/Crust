import EitherKEM.Circuits.LWE
import EitherKEM.Circuits.Shannon
/-!
# The cost of running a component (Lemma 10.3)

The circuits are simpler than the paper's and larger, but the main theorem has room for them.
-/
namespace EitherKEM

/-- **Lemma 10.3.** Nearly all the gates for ShannonKEM belong to its message decoder. -/
theorem component_costs {L : Level} (listed : L ∈ levels) (X : L.Implementation) :
    X.shannonKEM.Costs (513 * L.d + L.d / 2) (L.d / 2 ^ 17 - 1) ∧ X.lweKEM.Costs (L.d / 2) (2 ^ 19 - 1) :=
  ⟨shannon_costs listed X, lwe_costs listed X⟩

end EitherKEM
