import NikeParties.Statements
import NikeParties.Oracle.Eavesdropping
import NikeParties.Oracle.KeyExchange
import Shared.Complexity.Machines.TQBF

/-!
# Theorems 1.1 and 5.3

Relative to almost every ideal key exchange for `k` parties, together with a language that is complete for PSPACE,
Protocol 5.4 is secure and the eavesdropping bound holds against every efficient protocol for `k + 1` to `2k` parties.
-/

noncomputable section

namespace NikeParties

open Complexity Filter
open Cryptography (Negligible)

variable {m : ℕ}

/-- A protocol whose parties output one key, as a protocol with lists of one. -/
def Protocol.withLists (P : Protocol m Word) : Protocol m (List Word) :=
  { P with derive := fun i state τ => [P.derive i state τ] }

theorem Protocol.execution_withLists (P : Protocol m Word) :
    P.withLists.execution = P.execution.map fun e => (e.1, fun i => [e.2 i]) := rfl

theorem Protocol.agreement_withLists [NeZero m] (P : Protocol m Word) : P.withLists.agreement = 1 - P.error := by
  rw [agreement, execution_withLists, error, ← Law.pr_not, Law.pr_map]
  refine Law.pr_congr _ fun e => ?_
  simp only [List.mem_singleton, not_exists, not_not]
  exact ⟨fun ⟨_, h⟩ i j => (h i).symm.trans (h j), fun h => ⟨_, h 0⟩⟩

/-- Whoever can guess the first party's key can recognize it. -/
theorem Protocol.success_le_advantage [NeZero m] (P : Protocol m Word) (n : ℕ) {E : Transcript m → Law (Fin m × Word)}
    (first : ∀ τ, ∀ guess ∈ (E τ).support, guess.1.val < 1) :
    P.withLists.success E - 1 / 2 ^ n ≤ P.advantage n fun p => (E p.1).map fun guess => decide (guess.2 = p.2) := by
  refine (sub_le_sub ?_ ?_).trans (le_abs_self _)
  · refine P.execution.ex_mono fun e => (E e.1).pr_mono_support fun guess mem (right : guess.2 ∈ [e.2 guess.1]) => ?_
    rw [show guess.1 = 0 from Fin.ext (Nat.lt_one_iff.1 (first _ _ mem))] at right
    exact decide_eq_true (List.mem_singleton.1 right)
  · refine P.execution.ex_le_const fun e => ((randomWord n).ex_comm (E e.1) _).trans_le <|
      Law.ex_le_const _ fun guess => ?_
    exact ((randomWord n).pr_mono fun z h => (of_decide_eq_true h).symm).trans (Fixed.mass_randomWord_le n guess.2)

/-- The eavesdropping bound, with `s = 1` and `ρ` close to 1, leaves no room for key exchange. -/
theorem EavesdroppingBound.not_nikeExists [NeZero m] {O : Oracle} {M : Model} {e : ℝ}
    (h : EavesdroppingBound O M m 1 e) : ¬NIKEExists O M m := by
  rintro ⟨P, hP, ⟨-, correct⟩, secure⟩
  obtain ⟨E, hE, first, succeeds⟩ := h (fun n => (P n).withLists) (fun _ => 1) 1
    ⟨hP.setup, hP.gen, fun i => (hP.derive i).map fun _ _ z => [z]⟩ fun _ _ _ _ => ⟨List.cons_ne_nil _ _, le_rfl⟩
  have hidden := not_not.1 <| secure _ <|
    (hE.pull fun _ (p : Transcript m × Word) => p.1).map fun _ p guess => decide (guess.2 = p.2)
  have limit : ((1 : ℝ) - 0) ^ e - 0 - 0 ≤ 0 := le_of_tendsto_of_tendsto
    (((((tendsto_of_negligible correct).const_sub 1).rpow_const (.inl (by simp))).sub
      tendsto_one_div_atTop_nhds_zero_nat).sub (tendsto_of_negligible .inv_two_pow)) (tendsto_of_negligible hidden) <|
    succeeds.mono fun n succeeds => le_trans
      (sub_le_sub_right (by simpa [Protocol.agreement_withLists] using succeeds) _)
      ((P n).success_le_advantage n (first n))
  norm_num at limit

/-- **Section 7.** Both theorems hold relative to almost every ideal key exchange. -/
theorem almostEveryOracle : AlmostEveryOracle := by
  intro k _ H hH
  filter_upwards [ae_isFull k, ae_looksUniform k H, (eventually_all_finite (Set.finite_Icc 1 k)).2
    fun d hd => ae_eavesdroppingBound hH hd.1 hd.2] with T hT secure bound
  exact ⟨fun M => ⟨⟨_, plain_baseProtocol hT, isNIKE_baseProtocol hT (hT.computes_answer H) secure M⟩,
    (bound 1 ⟨le_rfl, NeZero.pos k⟩ M).not_nikeExists⟩, fun M d hd hdk => bound d ⟨hd, hdk⟩ M⟩

/-- The true quantified Boolean formulas, written as strings, are complete for PSPACE. -/
theorem exists_complete : ∃ H : Oracle, CompleteFor PSPACE {w | H w} := by
  classical
  obtain ⟨mem, hard⟩ := completeFor_PSPACE_TQBF
  refine ⟨fun w => decide (w ∈ language TQBF), ?_⟩
  simp only [decide_eq_true_eq]
  exact ⟨PWith_subset_PSPACE (Set.singleton_subset_iff.2 mem) (PIn.language_mem (.of_mem (subset_PWith rfl) .self)),
    hard.trans (karpReduces_language TQBF)⟩

/-- **Theorem 5.3.** -/
theorem generalBound : GeneralBound := fun k _ =>
  let ⟨H, hH⟩ := exists_complete
  let ⟨T, hT⟩ := (almostEveryOracle k H hH).exists
  ⟨world T H, hT⟩

/-- **Theorem 1.1.** -/
theorem separation : Separation := fun k _ => (generalBound k).imp fun _ => And.left

end NikeParties
