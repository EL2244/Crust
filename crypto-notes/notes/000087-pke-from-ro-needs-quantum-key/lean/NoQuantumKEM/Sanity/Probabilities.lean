import NoQuantumKEM.Definitions.BlackBox
import NoQuantumKEM.Background.Agreement
import NoQuantumKEM.BlackBox.Reductions
import NoQuantumKEM.BlackBox.Rewinding
import NoQuantumKEM.Encryption.Classical

/-!
# The experiments give probabilities

The definitions add up states that are not normalized. Nothing is counted twice.
-/

namespace NoQuantumKEM.Sanity
open Matrix Finset Shared.Quantum
open scoped Kronecker

theorem ex_mem_Icc {α : Type} (μ : Law α) {f : α → ℝ} (h : ∀ a, f a ∈ Set.Icc 0 1) : μ.ex f ∈ Set.Icc 0 1 :=
  ⟨μ.ex_nonneg _ fun a => (h a).1, μ.ex_le_const fun a => (h a).2⟩

theorem expectation_mem_Icc {R : Type} [Fintype R] [DecidableEq R] {ρ : Op R} (h : IsDensity ρ) (E : R → Prop) :
    expectation (proj E) ρ ∈ Set.Icc 0 1 :=
  ⟨expectation_nonneg (isEffect_proj E).posSemidef h.posSemidef, (isEffect_proj E).expectation_le_one h⟩

/-! ## Key encapsulation -/

section
variable {X Y : Register} [AddCommGroup Y] (M : KEM X Y)

theorem completeness_mem_Icc : M.completeness ∈ Set.Icc 0 1 := by
  refine ex_mem_Icc _ fun H => ?_
  have unitary := isUnitary_standardOracle H
  choose sk density given using exists_stateWith_eq M.gen unitary
  simp only [given, smul_kronecker, prob_smul, ← mul_sum, ← ex_lawOf M.gen unitary]
  refine ex_mem_Icc _ fun pk => ?_
  have withKey : IsChannel fun c : Op M.Ciphertext => sk pk ⊗ₖ c := (StateCosts.const (density pk)).prepend.isChannel H
  simpa only [agreement, QueryChannel.prob, stateWith] using
    agreement_mem_Icc ((stateCosts_run (M.enc pk)).isDensity H) (((M.dec pk).isChannel_run unitary).comp withKey)

theorem success_mem_Icc (eve : M.Eavesdropper) : M.success eve ∈ Set.Icc 0 1 := by
  refine ex_mem_Icc _ fun H => ?_
  simp only [← ex_lawOf M.gen (isUnitary_standardOracle H)]
  exact ex_mem_Icc _ fun pk =>
    agreement_mem_Icc ((stateCosts_run (M.enc pk)).isDensity H) ((costs_run (eve pk)).isChannel H)

end

/-! ## Encryption -/

section
variable {Q : Type} [Fintype Q] [DecidableEq Q] (E : Encryption Q) {O : Op Q} {A : Op E.Challenge → Op Bool}

theorem correctness_mem_Icc (unitary : IsUnitary O) : E.correctness O ∈ Set.Icc 0 1 := by
  refine ex_mem_Icc _ fun m => ?_
  choose sk density given using exists_stateWith_eq E.gen unitary
  simp only [given, smul_kronecker, prob_smul, ← ex_lawOf E.gen unitary]
  refine ex_mem_Icc _ fun pk => expectation_mem_Icc (((E.dec pk).isChannel_run unitary).isDensity ?_) _
  exact (density pk).kronecker (((E.enc pk m).isChannel_run unitary).isDensity isDensity_unit)

theorem guessProb_mem_Icc (unitary : IsUnitary O) (channel : IsChannel A) : E.guessProb O A ∈ Set.Icc 0 1 :=
  ex_mem_Icc _ fun m => expectation_mem_Icc (channel.isDensity (E.isDensity_challenge unitary m)) _

/-- If encryption ignores the plaintext, then no adversary has any advantage. -/
theorem guessProb_eq_half (unitary : IsUnitary O) (channel : IsChannel A)
    (ignores : ∀ pk, E.enc pk true = E.enc pk false) : E.guessProb O A = 1 / 2 := by
  have same : E.challenge O true = E.challenge O false := by simp only [Encryption.challenge, ignores]
  have total := (isPOVM_proj fun m : Bool => m).sum_expectation (A (E.challenge O false))
  rw [Fintype.sum_bool, (channel.isDensity (E.isDensity_challenge unitary false)).re_trace] at total
  rw [Encryption.guessProb, ex_unif_bool, same, add_comm, total]

end

/-! ## Reductions -/

variable {Space : ℕ → Register} {κ : ℕ}

theorem inversionProb_mem_Icc (R : Reduction Space κ) (F : LengthPreserving) {A : ∀ κ, Op (Space κ) → Op Bool}
    (channel : ∀ κ, IsChannel (A κ)) : R.inversionProb F A ∈ Set.Icc 0 1 := by
  refine ex_mem_Icc _ fun x => expectation_mem_Icc ((R.finish.isChannel_run (isUnitary_oracleOf F)).isDensity ?_) _
  exact List.foldlRecOn _ _ (isState_ket _).isDensity fun ρ density round _ =>
    (isChannel_callAdversary (channel ·)).onLeft.isDensity
      ((round.isChannel_run (isUnitary_oracleOf F)).isDensity density)

theorem rewinding_inversionProb_mem_Icc (R : RewindingReduction Space κ) (F : LengthPreserving)
    {U : ∀ κ, Op (Space κ)} (unitary : ∀ κ, IsUnitary (U κ)) : R.inversionProb F U ∈ Set.Icc 0 1 := by
  refine ex_mem_Icc _ fun x =>
    expectation_mem_Icc ((R.algorithm.isChannel_run ?_).isDensity (isState_ket _).isDensity) _
  exact (isUnitary_oracleOf F).either ((isUnitary_directSum unitary).either (isUnitary_directSum unitary).conjTranspose)

/-! ## Random permutations -/

/-- The set in `OracleSeparation` is an event, so its measure is a probability and not merely an outer measure. -/
theorem measurableSet_breaks {L : ℕ → ℕ} (scheme : ∀ κ, Encryption (QueryUpTo (L κ))) (c : ℕ)
    (A : ∀ κ, QueryChannel (QueryUpTo (L κ)) (scheme κ).Challenge Bool) :
    MeasurableSet {F | Breaks scheme F c fun κ => (A κ).run (oracleOf F)} := by
  have finite {L : ℕ} (p : Op (QueryUpTo L) → Prop) : Measurable fun F => p (oracleOf F) :=
    (Measurable.of_discrete (f := fun g : OnLengthsBelow (L + 1) =>
      p (basisMap fun q => ⟨q.1, q.2.1, q.2.2 + g q.1 q.2.1⟩))).comp
      (f := fun (F : LengthPreserving) (ℓ : Fin (L + 1)) => F ℓ) (by fun_prop)
  simp only [measurableSet_setOfPred, Breaks, Filter.frequently_atTop]
  exact .forall fun _ => .exists fun κ => measurable_const.and
    (finite fun O => 1 / 2 + 1 / (κ : ℝ) ^ c ≤ (scheme κ).guessProb O ((A κ).run O))

end NoQuantumKEM.Sanity
