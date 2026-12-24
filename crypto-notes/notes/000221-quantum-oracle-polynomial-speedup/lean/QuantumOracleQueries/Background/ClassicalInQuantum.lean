import QuantumOracleQueries.Background.Compiling.Asking
import QuantumOracleQueries.Background.Compiling.Programs
import QuantumOracleQueries.Definitions.Classes
import Shared.Complexity.Classes.Amplification

/-!
# Relative to every oracle, a quantum computer can do what a classical one can

The circuit has a qubit for each coin of the classical algorithm and one for each answer of the oracle. It tosses the coins
with Hadamard gates, and fills in the answers one after another. After the measurement, the output is computed from both.
-/

noncomputable section
namespace QuantumOracleQueries
open Matrix Function Complexity Shared.Quantum

/-- Running a classical computation on a uniform superposition is running it on fair coins. -/
theorem outcomeProb_of_coins {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {U : Op (ι ⊕ κ → Bool)}
    {g : (ι → Bool) → κ → Bool} (computes : ∀ r, U *ᵥ ket (Sum.elim r fun _ => false) = ket (Sum.elim r (g r))) (E) :
    outcomeProb ((U * onWires Embedding.inl (hadamardTransform ι)) *ᵥ zeros) E =
      (unif (ι → Bool)).pr fun r => E (Sum.elim r (g r)) := by
  have := Classical.decPred E
  have expand (g : (ι → Bool) → κ → Bool) : ∑ r, uniformKet _ r • ket (Sum.elim r (g r)) =
      fun z => uniformKet _ (z ∘ Sum.inl) * ket (g (z ∘ Sum.inl)) (z ∘ Sum.inr) := by
    ext z
    simp only [Finset.sum_apply, Pi.smul_apply, ← sideBySide_ket, sideBySide, smul_eq_mul]
    rw [Finset.sum_eq_single (z ∘ Sum.inl) (fun r _ other => by simp [ket_of_ne other.symm]) (by simp), ket_self, one_mul]
  have tossed : onWires Embedding.inl (hadamardTransform ι) *ᵥ (zeros : Ket (ι ⊕ κ → Bool)) =
      ∑ r, uniformKet _ r • ket (Sum.elim r fun _ => false) := by
    rw [← sideBySide_zeros, onWires_inl_sideBySide, hadamardTransform_mulVec_zeros]
    exact (expand fun _ _ => false).symm
  rw [← mulVec_mulVec, tossed, mulVec_sum]
  simp only [mulVec_smul, computes]
  rw [expand g, outcomeProb_dependent _ fun r => ket (g r), Law.pr_eq, ex_unif, Finset.sum_div]
  simp only [norm_uniformKet_sq, outcomeProb_ket, div_eq_inv_mul]

/-! ## The register -/

section
variable {X : Type} (M : OracleAlgorithm (X × List Bool) (List Bool) Bool Bool) (O : List Bool → Bool) (x : X) {c R : ℕ}

/-- The coins in the register. -/
def coinsIn (z : Fin c ⊕ Fin R → Bool) : List Bool := List.ofFn fun i => z (.inl i)

/-- The first `j` answers in the register. -/
def answersIn (z : Fin c ⊕ Fin R → Bool) (j : ℕ) : List Bool := (List.ofFn fun i => z (.inr i)).take j

/-- The register after `j` rounds with the coins `r`. -/
def afterRounds (R j : ℕ) (r : Fin c → Bool) : Fin c ⊕ Fin R → Bool :=
  Sum.elim r fun i => decide (i.val < j) && O (M.query (x, List.ofFn r) (M.answers O (x, List.ofFn r) i))

theorem answersIn_afterRounds {i j : ℕ} (done : i ≤ j) (fits : i ≤ R) (r : Fin c → Bool) :
    answersIn (afterRounds M O x R j r) i = M.answers O (x, List.ofFn r) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [answersIn, List.take_add_one, ← answersIn, ih (by omega) (by omega), List.getElem?_ofFn, dite_eq_left (show i < R from fits)]
    simp [afterRounds, OracleAlgorithm.answers, show i < j from done]

theorem dependsOn_answersIn (j : Fin R) : DependsOn (answersIn (c := c) (R := R) · j) {.inr j}ᶜ := fun _ _ same =>
  List.ext_getElem (by simp [answersIn]) fun i hi _ => by
    have earlier : i < j := by simpa [answersIn] using hi
    simpa [answersIn] using same (.inr ⟨i, earlier.trans j.2⟩) (by simp [Fin.ext_iff, earlier.ne])

/-- One round asks the next question and records the answer. -/
theorem afterRounds_succ (j : Fin R) (r : Fin c → Bool) : afterRounds M O x R (j + 1) r =
    flipIf (.inr j) (fun z => O (M.query (x, coinsIn z) (answersIn z j))) (afterRounds M O x R j r) := by
  rw [flipIf, answersIn_afterRounds M O x le_rfl j.2.le]
  ext (i | i)
  · simp [afterRounds]
  · by_cases same : i = j
    · simp [afterRounds, coinsIn, same]
    · have earlier : i.val < j + 1 ↔ i.val < j := by have := Fin.val_ne_of_ne same; omega
      rw [update_of_ne (by simpa using same)]
      simp only [afterRounds, Sum.elim_inr, earlier]

end

/-! ## The inclusion -/

open Classical in
/-- A quantum program has the same output as a given classical oracle algorithm with fair coins. -/
theorem exists_program_of_oracleAlgorithm {X : Type} [Coded X] {M : OracleAlgorithm (X × List Bool) (List Bool) Bool Bool}
    {c : X → ℕ} (hM : M.IsPolyTime) (hc : PTime enc c) (O : Lang) :
    ∃ P : QProgram ℕ X fun _ => Bool, P.IsPolyTime ∧
      ∀ x E, P.prob (languageGate O) x E = coinProb (c x) fun r => E (M.run (fun q => decide (q ∈ O)) (x, r)) := by
  obtain ⟨hrounds, hquery, houtput, -⟩ := hM
  have rounds : PTime (ext enc fun x => Fin (c x) → Bool) fun p => M.rounds (p.1, List.ofFn p.2) := hrounds.call (by ptime)
  obtain ⟨bound, hbound, few⟩ := rounds.pbound.exists_forall_le (by ptime)
  obtain ⟨R, hR, le⟩ := hbound.exists_ptime
  have register : Listed enc fun x => Fin (c x) ⊕ Fin (R x) := by ptime
  have round := Compiles.flip_by_answer (e := ext enc fun x => Fin (R x)) (ι := fun p => Fin (c p.1) ⊕ Fin (R p.1))
    (t := fun p => .inr p.2) (question := fun p z => M.query (p.1, coinsIn z) (answersIn z p.2)) O (by ptime)
    (by unfold coinsIn answersIn; polytime) (by ptime) fun p _ _ same => by
      simp [coinsIn, same, dependsOn_answersIn p.2 same]
  obtain ⟨U, hU, computes⟩ := Compiles.exists_chain (ι := fun x => Fin (c x) ⊕ Fin (R x)) round register hR
    (fun x j r => ket (afterRounds M (fun q => decide (q ∈ O)) x (R x) j r)) fun x j r => by
      rw [basisMap_mulVec_ket, afterRounds_succ]
  have toss := (Compiles.hadamardTransform (O := languageGate O) (.fin hc)).onWires (w := fun _ => Embedding.inl) register
    (.lam (.fin hc) PTime.var.inl)
  obtain ⟨P, hqubits, hcode, hfinish, correct⟩ := (hU.mul toss).exists_program (Y := fun _ => Bool)
    (output := fun x z => M.output (x, coinsIn z) (answersIn z (M.rounds (x, coinsIn z))))
    (by unfold coinsIn answersIn; polytime)
  refine ⟨P, isPolyTime_iff.2 ⟨hqubits, hcode, hfinish⟩, fun x E => ?_⟩
  rw [correct, coinProb_eq_pr]
  refine (outcomeProb_of_coins (computes x) _).trans (Law.pr_congr _ fun r => iff_of_eq ?_)
  have fits := (few ⟨x, r⟩).trans (le x)
  exact congrArg (fun l => E (M.output (x, List.ofFn r) l)) (answersIn_afterRounds M (fun q => decide (q ∈ O)) x fits fits r)

/-- `PromiseBPP ⊆ PromiseBQP` relative to every oracle. -/
theorem promiseBPPWith_subset_promiseBQPWith (O : Lang) : PromiseBPPWith O ⊆ PromiseBQPWith O := by
  rintro A ⟨V, c, ⟨M, hM, decides, -⟩, yes, no⟩
  obtain ⟨P, hP, same⟩ := exists_program_of_oracleAlgorithm (c := fun x => poly c (codeLength x)) hM (by ptime) O
  refine ⟨P, hP, ?_⟩
  simp only [same, decides, decide_eq_true_eq]
  exact ⟨yes, no⟩

end QuantumOracleQueries
