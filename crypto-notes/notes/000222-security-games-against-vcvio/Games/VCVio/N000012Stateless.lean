import Games.N000012.Stateless
import Games.N000012.Fixed
import Games.VCVio.N000012Served
/-! The stateless hash signer of note 000012 in VCVio's terms. -/
open OracleComp OracleSpec Sylvanite References.Oracle Games.N000012 HashSigs Classical BigOperators
namespace Games.VCVio.N000012
open ConcreteParams in
/-- The oracle at the note's parameters. -/
abbrev Oracle := Stateless.Oracle (By 32 × Wds 121) (Wds 8) (Fin 4096) (Fin 32) (Fin 256) (By 32)

variable {U : Type} [Fintype U] (hU : crd U ≤ 2 ^ 30) {c : ℕ}
include hU

open ConcreteParams hiding hs in
/-- Theorem B at the note's parameters bounds VCVio's advantage under its random oracle, for `c` queries and `2 ^ 64` signatures. -/
theorem stateless (id : By 32) (path : Word) [DecidableEq U] [∀ t : (hs Oracle).Domain, SampleableType ((hs Oracle).Range t)] {μ X}
    (hX : (Stateless.functions (encB id path) ConcreteParams.mk U).Computes μ (scheme fair X)) (A : X.unforgeableAdv)
    (hc : ∀ pk, Hashes (A.main pk) c) (hs' : ∀ pk, Signs (A.main pk) (2 ^ 64)) :
    (A.advantage (stateful (hs Oracle).randomOracle ∅)).toReal ≤ (c + 1161) * (2 : ℝ) ^ (-126.99 : ℝ) := by
  have := Stateless.bits (q := 0) id path hU hX (classical fun pk => dice (forger (A.main pk))) (fun _ => cost_classical _ (cost_zero _))
    (fun pk => cost_classical _ ((hashes_iff ..).1 (hc pk))) fun pk => cost_classical _ ((signs_iff ..).1 (hs' pk))
  rw [meaning_classical, Nat.cast_zero, zero_mul, zero_add, Real.sqrt_le_sqrt_iff (by positivity)] at this
  rwa [euf_rom ⟨.refl _, fun _ _ _ => .refl _, fun _ _ _ => .refl _⟩]

omit hU in
open WordVerifier TowerField Leaf in
/-- Theorem A for the ledger's signer bounds VCVio's advantage. -/
theorem ledger [Nonempty U] (k id path) {μ X} (hX : (Ledger.functions k id path U).Computes μ (scheme fair X)) (σ₀) (A : X.unforgeableAdv) {s}
    (h : ∀ pk, Signs (A.main pk) s) : ∃ d, FixesOne (Ledger.calls.asks μ fun pk => dice (forger (A.main pk))) d ∧
      let Z := Par.setup wide (fns k id path) (Ledger.forger σ₀ s d).gen 0
      (A.advantage (stateful (hs Void).randomOracle ∅)).toReal ≤ MarkingChances.cr Z.Htop Z.redCr + ∑ u, Z.terms u (par.skip wide 0) ∧
        Z.Rules (par.skip wide 0) s := by
  rw [euf_rom ⟨.refl _, fun _ _ _ => .refl _, fun _ _ _ => .refl _⟩]
  exact Ledger.bound k id path hX σ₀ _ fun pk => (signs_iff ..).1 (h pk)

end Games.VCVio.N000012
