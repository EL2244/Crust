import WorstCaseLpn.Background.Noise
import Shared.Cryptography.Definitions.Attackers

/-! # Blocks of equations (Section 2) -/

noncomputable section
namespace WorstCaseLpn
open Complexity Cryptography Matrix

/-- One square matrix for each of `B` gates, and a spare one. -/
abbrev Blocks (N B : ℕ) : Type := Option (Fin B) → Matrix (Fin N) (Fin N) F2

/-- The situation that Part I starts from. The equations come in invertible blocks, the spare block is the identity matrix, and
circuits of size `S` find the secret `ξ` with probability at most `p`. The blocks and the secret may have any joint law. -/
def HardBlocks (N B : ℕ) (β : ℝ) (S : ℕ) (p : ℝ) : Prop :=
  ∃ 𝒟 : Law (Blocks N B × Str N), (∀ d ∈ 𝒟.support, d.1 none = 1 ∧ ∀ g, IsUnit (d.1 g)) ∧
    Unpredictable (𝒟.bind fun (M, ξ) => (noise (Option (Fin B) × Fin N) β).map fun e =>
      ((M, fun j => (M j.1 *ᵥ ξ) j.2 + e j), ξ)) S p

end WorstCaseLpn
