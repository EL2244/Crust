import AdviceCollisions.Statements
import Shared.Probability.Basic
import Shared.Quantum.Algorithms.QueryChannels

/-! # First facts about the hash and the probability of success -/

noncomputable section
namespace AdviceCollisions
open Finset Shared.Quantum
open scoped ComplexOrder
variable {V Block : Type} {S T B B' : ℕ}

theorem MD_replicate (H : V × Block → V) (salt : V) (m : Block) (j : ℕ) :
    MD H salt (List.replicate j m) = (fun v => H (v, m))^[j] salt := by
  induction j generalizing salt with
  | zero => rfl
  | succ j ih => exact ih _

theorem IsCollision.mono {H : V × Block → V} {salt : V} {messages : List Block × List Block}
    (h : IsCollision B H salt messages) (le : B ≤ B') : IsCollision B' H salt messages :=
  ⟨h.different, ⟨h.first_length.1, h.first_length.2.trans le⟩, ⟨h.second_length.1, h.second_length.2.trans le⟩, h.same_hash⟩

namespace Adversary
variable [Fintype V] [DecidableEq V] [AddCommGroup V] [Fintype Block] [DecidableEq Block] (A : Adversary V Block S T)

theorem success_nonneg (B : ℕ) : 0 ≤ A.success B :=
  Law.ex_nonneg _ _ fun H => Law.ex_nonneg _ _ fun salt =>
    (A.algorithm salt).prob_nonneg (isUnitary_standardOracle H) (A.advice_isDensity H) _

theorem success_le_one (B : ℕ) : A.success B ≤ 1 :=
  Law.ex_le_const _ fun H => Law.ex_le_const _ fun salt =>
    (A.algorithm salt).prob_le_one (isUnitary_standardOracle H) (A.advice_isDensity H) _

theorem success_mono : Monotone A.success := by
  classical
  refine fun B B' le => Law.ex_mono _ fun H => Law.ex_mono _ fun salt => ?_
  have density := ((A.algorithm salt).isChannel_run (isUnitary_standardOracle H)).isDensity (A.advice_isDensity H)
  simp only [QueryChannel.prob, expectation_proj, ← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun _ h => mem_filter.2 ⟨mem_univ _, (mem_filter.1 h).2.mono le⟩)
    fun _ _ _ => (Complex.nonneg_iff.1 density.posSemidef.diag_nonneg).1

/-- A message has at least one block. -/
theorem success_zero : A.success 0 = 0 := by
  classical
  have never (H : V × Block → V) (salt : V) (messages) : ¬IsCollision 0 H salt messages := fun h => by
    have := h.first_length
    omega
  simp [success, QueryChannel.prob, expectation_proj, never]

end Adversary

theorem success_is_probability : SuccessIsProbability :=
  fun _ _ _ _ _ A => ⟨A.success_mono, fun B => ⟨A.success_nonneg B, A.success_le_one B⟩⟩

end AdviceCollisions
