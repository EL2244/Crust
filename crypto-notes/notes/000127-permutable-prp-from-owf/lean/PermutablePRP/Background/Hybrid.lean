import Shared.Cryptography.Basic

/-! # The hybrid argument -/

noncomputable section
namespace PermutablePRP
open Finset Function

/-- If replacing any one of several independent samples changes an expectation by at most `ε`, whatever the other samples are,
then they can all be replaced, one after another. -/
theorem abs_ex_pi_sub_le {ι X : Type} [Fintype ι] [DecidableEq ι] {μ ν : ι → Law X} {D : (ι → X) → ℝ} {ε : ℝ}
    (one : ∀ x i, |((μ i).ex fun r => D (update x i r)) - (ν i).ex fun r => D (update x i r)| ≤ ε) :
    |(Law.pi μ).ex D - (Law.pi ν).ex D| ≤ Fintype.card ι * ε := by
  suffices ∀ s : Finset ι, |(Law.pi (s.piecewise μ ν)).ex D - (Law.pi ν).ex D| ≤ #s * ε by simpa using this univ
  intro s
  induction s using Finset.induction with
  | empty => simp
  | insert i s new ih =>
    have step : |(Law.pi (update (s.piecewise μ ν) i (μ i))).ex D - (Law.pi (update (s.piecewise μ ν) i (ν i))).ex D| ≤ ε := by
      rw [Law.pi_update, Law.pi_update]
      exact (Law.pi (s.piecewise μ ν)).abs_ex_sub_le_const fun x => one x i
    rw [← piecewise_insert, update_eq_self_iff.2 (s.piecewise_eq_of_notMem μ ν new).symm] at step
    rw [card_insert_of_notMem new, Nat.cast_succ, add_one_mul, add_comm]
    exact (abs_sub_le _ _ _).trans (add_le_add step ih)

end PermutablePRP
