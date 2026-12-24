import Vrf.Vole.Quantum.Main
/-! # Pin: the bound for a chain of digests, written out -/
noncomputable section
namespace Vrf.Vole

/-- The bound of Vrf.Select.chains that the claims with digests name. -/
theorem terms_chain (W ε M : ℝ) (J : ℕ) : Select.chainBound W ε M J = (1 + 8 * W ^ 2 / M) ^ J * W * (√ε + J * √W / √M) ^ 2 := rfl
end Vrf.Vole
