import SumOfPermutations.Table
import Shared.Cryptography.Ideal.Basic

/-!
# The two worlds for random perfect matchings

There is an independent matching for each key in `K`. Theorem 8.1 is the case of one key, and Theorem 13.2 needs many.
-/

noncomputable section
namespace SumOfPermutations
open Cryptography

abbrev Distinguisher (Γ : Graph) (K : Type) : Type := QueryAlg ((K × Γ.X) ⊕ (K × Ask Γ)) (Answer Γ) Bool

variable {Γ : Graph} {K : Type}

/-- The oracle of the real world. -/
def realOracle (π : K → Matching Γ) : (K × Γ.X) ⊕ (K × Ask Γ) → Answer Γ
  | .inl (k, x) => (π k).reply (.inl x)
  | .inr (k, a) => (π k).reply (.inr a)

/-- The probability that the distinguisher accepts in the real world. -/
def realAccept [Finite K] (D : Distinguisher Γ K) : ℝ := (unif (K → Matching Γ)).pr fun π => D.run (realOracle π) = true

/-- The probability that the exact simulator, starting from the tables `T`, answers every query and the distinguisher
accepts. -/
def exactAccept [DecidableEq K] (F : K → Γ.X → Γ.Z) : Distinguisher Γ K → (K → Table Γ) → ℝ
  | .ret b, _ => if b then 1 else 0
  | .ask (.inl (k, x)) next, T => exactAccept F (next (.inl (Γ.value (F k x)))) T
  | .ask (.inr (k, a)) next, T =>
    ∑ e, (T k).chance (F k) a e * exactAccept F (next (.inr e)) (Function.update T k (insert e (T k)))

/-- The bound (8.1), with `b` in place of 40. -/
def Params.bound (P : Params Γ) (b : ℝ) : ℝ :=
  3 * √(P.μ * Γ.n) * (P.σ * √P.σ) + b * (P.μ * √P.μ) * √P.q / Γ.L + Γ.N / P.μ.factorial * (1.01 * P.q / Γ.N) ^ P.μ

end SumOfPermutations
