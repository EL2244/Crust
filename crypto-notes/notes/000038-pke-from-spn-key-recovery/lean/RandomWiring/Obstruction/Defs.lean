import RandomWiring.Algorithms.Defs
import Shared.Complexity.Circuit.Boolean

/-!
# What a hard cipher rules out

If the key of the network is hard to recover, then certain recovery procedures cannot exist. These three consequences no
longer mention the cipher. The depth of the formula that a gadget can carry is proportional to its height, which is
about `log n` for the lower gadget and for a tall upper gadget, and about `(log n) ^ (2/3)` for a short upper gadget.
-/

namespace RandomWiring

variable (F : Type) [Words F] (δ : ℝ)

/-- A fault can be noticed: there is a recovery procedure whose switch has depth `e`. It *copes with* ciphertexts of
depth `d` and circuits of size `Z`, meaning that it works whenever the fault-free ciphertexts have that depth, and a
circuit of that size computes them from the tested words. -/
def Notices (n e d Z : ℕ) : Prop := ∃ μ, 1 ≤ μ ∧ 1 ≤ e ∧ μ ≤ 2 ^ e ∧ HasRecoveryProcedure F n μ e d Z δ

/-- No procedure that fits into both the lower gadget and a tall upper one copes with circuits of every size. -/
def NoTallPair (c n : ℕ) : Prop := ∀ e, c * e ≤ Nat.log 2 n → ∃ d Z, d ≤ c * Nat.log 2 n ∧ ¬Notices F δ n e d Z

/-- There are not both a procedure for a short upper gadget and one for the lower gadget. The latter has to cope with
circuits whose size is doubly exponential in the height of the upper gadget. -/
def NoShortPair (c n : ℕ) : Prop :=
  ∀ e₁ e₂ x, c * e₁ ≤ Nat.log 2 n → c * e₂ ^ 3 ≤ Nat.log 2 n ^ 2 → c * Nat.log 2 n ^ 2 ≤ x ^ 3 →
    ∃ d, ¬(Notices F δ n e₁ d (2 ^ 2 ^ x) ∧ Notices F δ n e₂ d (n ^ c))

/-- There is no procedure for a short upper gadget. -/
def NoShortOne (c n : ℕ) : Prop := ∀ e, c * e ^ 3 ≤ Nat.log 2 n ^ 2 → ∃ d, ¬Notices F δ n e d (n ^ c)

variable {F δ}

theorem Notices.mono {n e d Z Z' : ℕ} (notices : Notices F δ n e d Z) (le : Z' ≤ Z) : Notices F δ n e d Z' := by
  obtain ⟨μ, μ_pos, e_pos, fits, procedure⟩ := notices
  refine ⟨μ, μ_pos, e_pos, fits, fun X Q Aux _ _ _ _ _ _ _ block words aux => ?_⟩
  obtain ⟨R⟩ := procedure X Q Aux block words (aux.trans le)
  exact ⟨{ R with
    size_recover := fun ω E size => R.size_recover ω E (size.mono le)
    recovers := fun E size => R.recovers E (size.mono le) }⟩

end RandomWiring
