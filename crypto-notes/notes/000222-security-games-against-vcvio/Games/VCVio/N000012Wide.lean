import Games.N000012.Wide
import Games.VCVio.N000012Served
/-! The signer of note 000012's recursive design, in VCVio's terms. -/
open OracleComp OracleSpec Sylvanite References.Oracle Games.N000012 HashSigs Classical BigOperators
namespace Games.VCVio.N000012
variable {U : Type} [Fintype U] (hU : crd U ≤ 2 ^ 30) {c : ℕ}
include hU

/-- The note's bound at its parameters holds for VCVio's advantage under its random oracle, for `c` queries and `2 ^ 64` signatures. -/
theorem wide (k ctx) [∀ t : (hs Wide.Oracle).Domain, SampleableType ((hs Wide.Oracle).Range t)] {X}
    (hX : (Wide.functions k (.of k ctx WordSigSet.std) U).Computes (PMF.pure ()) (scheme fair X)) (σ₀ : WordSigSet.Sig TowerField.K)
    (A : X.unforgeableAdv) (hc : ∀ pk, Hashes (A.main pk) c) (hs' : ∀ pk, Signs (A.main pk) (2 ^ 64)) :
    (A.advantage (stateful (hs _).randomOracle ∅)).toReal ≤ (c + 3072) * (1011 / 1000 / 2 ^ 152) + crd U ^ 2 / 2 * (5 / 2 ^ 256) := by
  have := Wide.bits (q := 0) (classical fun pk => dice (forger (A.main pk))) ctx hU hX σ₀ (fun _ => cost_classical _ (cost_zero _))
    (fun pk => cost_classical _ ((hashes_iff ..).1 (hc pk))) fun pk => cost_classical _ ((signs_iff ..).1 (hs' pk))
  rw [meaning_classical, Nat.cast_zero, zero_mul, zero_add, Real.sqrt_le_sqrt_iff (by positivity)] at this
  rwa [euf_rom ⟨.refl _, fun _ _ _ => .refl _, fun _ _ _ => .refl _⟩]

end Games.VCVio.N000012
