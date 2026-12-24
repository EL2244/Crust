import NumberPartitioning.Background.Calls
import NumberPartitioning.Background.Coefficients
import NumberPartitioning.Background.Polynomial
import NumberPartitioning.Background.Quantum.ToffoliHadamard

/-! # The last step of both reductions: translating the circuit into Toffoli and Hadamard gates -/

namespace NumberPartitioning
open Complexity Shared.Quantum

/-- A circuit of size `N poly(m)` with arbitrary gates can be imitated, to within `4 ^ (-m)`, by one with the gates of the
assumptions. -/
theorem translating_gates (a : ℕ) : ∃ c : ℕ, ∀ {X : Type} [Bits X] {N m : ℕ} {f : X → Law (Fin N → Coeff 1)},
    HasQuantumCirc f (N * m ^ a) → 2 ≤ m → 1 ≤ N → N ≤ 2 ^ m →
      ∃ g, HasQCirc toffoliHadamard .classical g (N * m ^ c) ∧ ∀ x, Close (1 / 2 ^ (2 * m)) (f x) (g x) := by
  obtain ⟨c, imitate⟩ := toffoli_hadamard_suffice
  apply Exists.intro
  intro X _ N m f size hm hN short
  have small : N * m ^ a ≤ 2 ^ (2 * m + m * a) := by
    rw [pow_add, pow_mul 2 m a]
    exact Nat.mul_le_mul (short.trans (Nat.pow_le_pow_right two_pos (by omega)))
      (Nat.pow_le_pow_left Nat.lt_two_pow_self.le a)
  obtain ⟨g, size', close⟩ := imitate X N _ _ f (by omega) (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))) small size
  refine ⟨g, size'.mono ?_, fun x => (close x).symm.mono ?_⟩
  · polynomial []
  · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (Nat.le_add_right _ _))

end NumberPartitioning
