import Shared.Cryptography.OneWay.Counting
import Shared.Probability.Basic
import Shared.Probability.Concentration.Hoeffding

/-! # Probabilistic circuits, and the error of a majority vote -/

namespace RandomWiring
open Complexity Cryptography Finset

/-- A probabilistic circuit of size `Z`. -/
def IsRandomCircuit {X Y : Type} [Bits X] [Bits Y] (A : Law (X → Y)) (Z : ℕ) : Prop := ∀ f ∈ A.support, HasCirc f Z

variable {J : Type} [Fintype J]

/-- Independent votes, each of them right with probability `1 / 2 + ε`, rarely have a wrong majority. -/
theorem pr_majority_ne {Ω : Type} (coins : J → Law Ω) (vote : J → Ω → F2) (right : F2) {ε : ℝ} (nonneg : 0 ≤ ε)
    (advantage : ∀ j, 1 / 2 + ε ≤ (coins j).pr fun ω => vote j ω = right) :
    ((Law.pi coins).pr fun ω => (majority fun j => vote j (ω j)) ≠ right) ≤
      Real.exp (-(2 * Fintype.card J * ε ^ 2)) :=
  (Law.pr_mono _ fun _ => two_mul_card_le_of_majority_ne).trans
    (Law.hoeffding_majority coins (fun j ω => vote j ω = right) advantage nonneg)

/-- For each question `c`, random voters look at the same independent samples, one voter for each sample. -/
theorem pr_some_majority_ne {C A N : Type} [Fintype C] (voter : C → Law A) (sample : Law N) (vote : J → A → N → F2)
    (right : C → F2) {ε : ℝ} (nonneg : 0 ≤ ε)
    (advantage : ∀ c j, 1 / 2 + ε ≤ ((voter c).prod sample).pr fun ω => vote j ω.1 ω.2 = right c) :
    ((Law.pi fun c => (voter c).iid J).ex fun voters => (sample.iid J).pr fun samples =>
      ∃ c, (majority fun j => vote j (voters c j) (samples j)) ≠ right c) ≤
      Fintype.card C * Real.exp (-(2 * Fintype.card J * ε ^ 2)) := by
  refine (Law.ex_mono _ fun _ => Law.pr_exists_le ..).trans ?_
  rw [Law.ex_sum, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_le_sum fun c _ => ?_
  have one := pr_majority_ne (fun _ : J => (voter c).prod sample) (fun j ω => vote j ω.1 ω.2) _ nonneg (advantage c)
  rw [Law.pi_prod, Law.pr_map, Law.pr_prod] at one
  exact (Law.ex_pi_apply (fun c => (voter c).iid J) c fun voters => (sample.iid J).pr fun samples =>
    (majority fun j => vote j (voters j) (samples j)) ≠ right c).trans_le one

end RandomWiring
