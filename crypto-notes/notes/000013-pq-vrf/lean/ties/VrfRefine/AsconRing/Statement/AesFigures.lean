import VrfRefine.AsconRing.Statement.AesBounds
/-! # The bounds against quantum queries in numbers

The terms ε_twin and ε_tell of Ascon's mode, and the small terms written out in Owned and Kept, come on top. -/
noncomputable section
namespace VrfRefine.AsconRing
open Vrf.Ring Vrf.Ring.Code Vrf.Core Vrf.Qrom Common

/-- A term is at most b for up to n₀ claims or requests, while the work with c calls for each, and 3c more, is at most W. -/
def Small (ε : (q d h n : ℕ) → ℝ) (n₀ c : ℕ) (W b : ℝ) : Prop :=
  ∀ q d h n : ℕ, n ≤ n₀ → work q d (h + (n + 3) * c) ≤ W → ε q d h n ≤ b
/-- The price of hiding with the crate's 16 bytes of salt. -/
def Hides (z : (q d h n : ℕ) → ℝ) : Prop := Small z (2 ^ 32) 0 (2 ^ 80) (1 / 2 ^ 6) ∧ Small z (2 ^ 20) 0 (2 ^ 64) (1 / 2 ^ 20)
/-- **The suite Aes.** The program that lists for ε_twin has a budget also in the classical bound, once all calls are counted. -/
def AesFigured : Prop := InAes fun ω c => let E₀ := Setup.Aes.ideal ω
  (∃ ε, Owned (draws ω) withPerms E₀ c ε ∧ Small ε (2 ^ 64) (2 ^ 22) (2 ^ 100) (6 / 2 ^ 28)) ∧
  (∃ z s v, Kept (draws ω) withPerms E₀ c (suite.told ω .none) z s v ∧ Hides z ∧ Small s (2 ^ 64) (2 ^ 21) (2 ^ 100) (6 / 2 ^ 28) ∧ v ≤ 2 ^ 22) ∧
  ∀ A (h n : ℕ), Short n A → Law.Calls all (A ()) h → Lists ((ringsOn (aesRun ω)).keysOf ((spelt (aesRun ω)).claims A ())) all 1 0 0 h (n * 1024)
/-- **The suite Shake.** -/
def ShakeFigured : Prop := InShake fun ω c => let E₀ : Env _ _ := .random fun _ => unif _
  (∃ ε, Owned (uniform ω) id E₀ c ε ∧ Small ε (2 ^ 64) (2 ^ 18) (2 ^ 100) (1 / 2 ^ 26)) ∧
  ∃ z s v, Kept (uniform ω) id E₀ c (Setup.told ω .none) z s v ∧ Hides z ∧ Small s (2 ^ 64) (2 ^ 17) (2 ^ 100) (1 / 2 ^ 26) ∧ v ≤ 2 ^ 18
end VrfRefine.AsconRing
