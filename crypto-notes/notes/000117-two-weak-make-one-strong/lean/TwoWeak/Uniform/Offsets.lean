import TwoWeak.Programs.Constructions
import TwoWeak.Uniform.Distinguishers

/-!
# A uniform distinguisher may choose the whitening keys itself

It draws the keys, and simulates the whitened oracle with its own. This is the first step in the proof of Theorem 6.2.
-/

noncomputable section
namespace TwoWeak
open Complexity Cryptography Equiv Programs Uniform
variable {n ℓ : ℕ → ℕ} {sides : Sides}

theorem IsEfficientTest.ex_withOffset_uniform {p} (test : IsEfficientTest (functions n ℓ) .uniform p) (hn : PolyTime n)
    (hℓ : PolyTime ℓ) :
    IsEfficientTest (functions n ℓ) .uniform fun κ f => (unif (Block (n κ))).ex fun u => p κ (withOffset u f) := by
  have uniform := isUniformAccess_function hn hℓ
  have oracle := (simulates_oracles uniform 0).pull (e' := ext (view _) fun game => Block (n game.1)) Sigma.fst ptree_ext
  have whitened := test.accepts ptime_view.weaken (oracle.withOffset .var)
  exact (whitened.ex (E := oracles uniform 0) ((samplable_block hn).call ptime_view)).isEfficientTest

theorem IsEfficientTest.ex_withOffsets_uniform {p} (test : IsEfficientTest (ciphers sides n) .uniform p) (hn : PolyTime n) :
    IsEfficientTest (ciphers sides n) .uniform
      fun κ π => (unif (Block (n κ) × Block (n κ))).ex fun u => p κ (withOffsets u.1 u.2 π) := by
  have uniform := isUniformAccess_permutation sides hn
  have oracle := (simulates_oracles uniform 0).pull (e' := ext (view _) fun game => Block (n game.1) × Block (n game.1))
    Sigma.fst ptree_ext
  have whitened := test.accepts ptime_view.weaken (oracle.withOffsets PTime.var.fst PTime.var.snd)
  have keys := samplable_pair (samplable_block hn) (samplable_block hn)
  exact (whitened.ex (E := oracles uniform 0) (keys.call ptime_view)).isEfficientTest

end TwoWeak
