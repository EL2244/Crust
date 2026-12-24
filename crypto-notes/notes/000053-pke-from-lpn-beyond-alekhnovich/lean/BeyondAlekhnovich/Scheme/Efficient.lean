import BeyondAlekhnovich.Statements
import Shared.Cryptography.Efficient
import Shared.Cryptography.Spaces
import Shared.Complexity.PolyTime.Search.Echelon

/-!
# The scheme with uniform noise runs in polynomial time

Key generation and encryption draw uniform matrices, and add and multiply them. Decryption computes a rank by Gaussian
elimination.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Cryptography

theorem uniformBorder_samplable {J N u v : ℕ → ℕ} (hJ : PTime enc J) (hN : PTime enc N) (hu : PTime enc u)
    (hv : PTime enc v) : Samplable fun n => uniformBorder (J n) (N n) (u n) (v n) := by
  simp only [uniformBorder, Law.bind_eq, Law.pure_eq]
  efficient

/-- The scheme is efficient with any noise that can be sampled efficiently. -/
theorem scheme_efficient {J N : ℕ → ℕ} (hJ : PTime enc J) (hN : PTime enc N) {D : ∀ n, Law (Fin (J n + 1) → Mat (N n))}
    (hD : Samplable D) : Encryption.IsEfficient fun n => scheme (J n) (N n) (D n) where
  gen := by
    simp only [scheme, Law.bind_eq, Law.pure_eq, combine]
    efficient [hD.call]
  enc := by
    simp only [scheme, Law.bind_eq, Law.pure_eq, combine]
    efficient [hD.call]
  dec := by
    simp only [scheme, combine]
    efficient

theorem uniform_scheme_efficient : UniformSchemeEfficient := by
  intro J N hJ hN
  have hJ := hJ.ptime
  have hN := hN.ptime
  exact scheme_efficient hJ hN (uniformBorder_samplable (by ptime) hN (by ptime) (by ptime))

end BeyondAlekhnovich
