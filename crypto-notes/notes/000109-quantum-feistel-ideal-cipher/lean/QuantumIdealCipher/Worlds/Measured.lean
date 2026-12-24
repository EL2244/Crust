import QuantumIdealCipher.Worlds.Soundness

/-! # Soundness against a distinguisher who measures her interfaces

Her measurements can be deferred: she copies each outcome to a register of its own, on which the later calls are
controlled. That makes the whole run one unitary computation, to which soundness applies. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum Compressed
open scoped Kronecker
variable {σ : Shape} {s n t : ℕ} {Q R M M' : Type} [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R] [Fintype M]
  [DecidableEq M] [Fintype M'] [DecidableEq M'] (D : QueryAlgorithm (Q ⊕ R) Bool) (start : Ket M)
  (call : ℕ → Op ((Q ⊕ R) × M))

/-- As `measuredState`, for a world in which both interfaces use the memory. After `j` queries to the first interface,
the next query is answered by `call j`. -/
def measuredRun : List Bool → Ket (((Q ⊕ R) × D.Work) × M)
  | [] => tensor D.start start
  | b :: earlier => D.step earlier.length ⊗ₖ (1 : Op M) *ᵥ onOuter (call (earlier.count true)) *ᵥ
      proj (fun z => z.1.1.isLeft = b) *ᵥ measuredRun earlier

/-- The probability that `D` accepts in that world. -/
def measuredProb : ℝ :=
  ∑ outcomes : Fin D.queries → Bool,
    outcomeProb (measuredRun D start call (List.ofFn outcomes)) fun z => D.output z.1 = true

theorem measuredAcceptance_eq_measuredProb (S : StatefulOracle Q) (O : Op R) :
    measuredAcceptance D S O = measuredProb D S.start (S.beside O).call := by
  have same (l) : measuredState D S O l = measuredRun D S.start (S.beside O).call l := by
    induction l with
    | nil => rfl
    | cons b l ih => rw [measuredState, measuredRun, ih]
  simp only [measuredAcceptance, measuredProb, same]

namespace Deferred

/-- The distinguisher's registers, with the outcomes of her measurements, latest first. -/
abbrev Register : Type := ((Q ⊕ R) × D.Work) × (Fin D.queries → Bool)

/-- Copies the choice of the interface to the place of outcome `k`. -/
def record (k : ℕ) (x : Register D) : Register D :=
  (x.1, fun i => if i.val = k then xor (x.2 i) x.1.1.isLeft else x.2 i)

theorem record_involutive (k : ℕ) : (record D k).Involutive := by
  refine fun x => Prod.ext rfl (funext fun i => ?_)
  by_cases here : i.val = k <;> simp [record, here]

/-- Sets the outcomes apart, as a control. -/
def outcomesFirst (M : Type) : Register D × M ≃ (Fin D.queries → Bool) × ((Q ⊕ R) × D.Work) × M :=
  ⟨fun p => (p.1.2, p.1.1, p.2), fun p => ((p.2.1, p.1), p.2.2), fun _ => rfl, fun _ => rfl⟩

/-- The query after which `k` remain, and the distinguisher's next step, if the outcomes are `h`. -/
def answer (k : ℕ) (h : Fin D.queries → Bool) : Op (((Q ⊕ R) × D.Work) × M) :=
  D.step ((List.ofFn h).drop (k + 1)).length ⊗ₖ (1 : Op M) * onOuter (call (((List.ofFn h).drop (k + 1)).count true))

/-- The same, controlled on the outcomes. -/
def answerAll (k : ℕ) : Op (Register D × M) :=
  (controlled (answer D call k)).submatrix (outcomesFirst D M) (outcomesFirst D M)

theorem actsOn_answerAll (k : ℕ) (h : Fin D.queries → Bool) :
    ActsOn (answerAll D call k) (fun p => ((p.1, h), p.2)) (answer D call k h) :=
  ((ActsOn.reindex _ (outcomesFirst D M)).trans (.controlled (answer D call k) h) :)

/-- Query number `j`, with its measurement deferred. -/
def round (j : ℕ) : Op (Register D × M) :=
  answerAll D call (D.queries - (j + 1)) * basisMap (record D (D.queries - (j + 1))) ⊗ₖ 1

/-- The state when `k` queries remain. The places of their outcomes are blank, and the other places label the branches
of the measured run. -/
def branches (k : ℕ) : Ket (Register D × M) := fun p =>
  if ∀ i : Fin D.queries, i.val < k → p.1.2 i = false then
    measuredRun D start call ((List.ofFn p.1.2).drop k) (p.1.1, p.2)
  else 0

/-- Copying the choice of the interface splits each branch as a measurement would. -/
theorem record_branches (k : Fin D.queries) (x h m) :
    (basisMap (record D k) ⊗ₖ (1 : Op M) *ᵥ branches D start call (k + 1)) ((x, h), m) =
      if ∀ i : Fin D.queries, i.val < k → h i = false then
        (proj (fun z => z.1.1.isLeft = h k) *ᵥ measuredRun D start call ((List.ofFn h).drop (k + 1))) (x, m)
      else 0 := by
  have blank : (∀ i : Fin D.queries, i.val < k + 1 → (record D k (x, h)).2 i = false) ↔
      (∀ i : Fin D.queries, i.val < k → h i = false) ∧ x.1.isLeft = h k := by
    refine ⟨fun zero => ⟨fun i lt => ?_, ?_⟩, fun ⟨zero, same⟩ i lt => ?_⟩
    · exact (ite_eq_right lt.ne).symm.trans (zero i (by omega))
    · exact Eq.symm (by simpa [record] using zero k (by omega))
    · obtain rfl | ne := eq_or_ne i k
      · simp [record, same]
      · have ne := Fin.val_ne_of_ne ne
        exact (ite_eq_right ne).trans (zero i (by omega))
  have earlier : (List.ofFn (record D k (x, h)).2).drop (k + 1) = (List.ofFn h).drop (k + 1) := by
    refine List.ext_getElem (by simp) fun i _ _ => ?_
    simp only [List.getElem_drop, List.getElem_ofFn]
    exact ite_eq_right (show k.val + 1 + i ≠ k by omega)
  rw [kronecker_one_mulVec, basisMap_mulVec_of_involutive (record_involutive D k), Function.comp_apply, proj_mulVec,
    ← ite_and]
  exact if_congr blank (congrArg (measuredRun D start call · (x, m)) earlier) rfl

theorem evolve_round {j : ℕ} (le : j ≤ D.queries) :
    evolve (round D call) j *ᵥ tensor (tensor D.start (ket fun _ => false)) start =
      branches D start call (D.queries - j) := by
  induction j with
  | zero =>
    funext p
    rw [branches, List.drop_eq_nil_of_le (by simp)]
    simp [measuredRun, ket_apply, funext_iff]
  | succ j ih =>
    obtain ⟨k, remaining⟩ : ∃ k : Fin D.queries, D.queries - (j + 1) = k := ⟨⟨_, by omega⟩, rfl⟩
    have before : D.queries - j = k + 1 := by omega
    rw [evolve_succ_mulVec, ih (by omega), round, remaining, before, ← mulVec_mulVec]
    funext ⟨⟨x, h⟩, m⟩
    refine (actsOn_answerAll D call k h _ (x, m)).trans ?_
    simp only [record_branches]
    rw [branches]
    split_ifs
    · rw [List.drop_eq_getElem_cons (i := k) (by simp), measuredRun, answer, ← mulVec_mulVec, List.getElem_ofFn]
    · exact congrFun (mulVec_zero _) _

/-- **Deferred measurement.** -/
theorem measuredProb_eq : measuredProb D start call =
    outcomeProb (evolve (round D call) D.queries *ᵥ tensor (tensor D.start (ket fun _ => false)) start)
      (D.output ·.1.1 = true) := by
  rw [evolve_round D start call le_rfl, ← outcomeProb_comp_equiv _ _ (outcomesFirst D M).symm, outcomeProb_eq_sum_fst]
  refine Finset.sum_congr rfl fun h _ => congrArg (outcomeProb · _) (funext fun p => ?_)
  simp [branches, outcomesFirst]

variable {e : M × Memory σ s n ≃ M'} {U : Oracle σ (Word n) → ℕ → Op ((Q ⊕ R) × M)} {T : ℕ → Op ((Q ⊕ R) × M')}

theorem serves_round (h : ∀ j < D.queries, Serves e t (U · j) (T j)) (j : ℕ) (lt : j < D.queries) :
    Serves e t (fun O => round D (U O) j) (round D T j) := by
  refine Serves.mul (t := 0) ?_ (.const (isIsometry_basisMap (record_involutive D _).injective) 0)
  generalize D.queries - (j + 1) = k
  have each (o) : Serves e t (fun O => answer D (U O) k o) (answer D T k o) := by
    have earlier : ((List.ofFn o).drop (k + 1)).count true < D.queries := by
      refine List.count_le_length.trans_lt ?_
      rw [List.length_drop, List.length_ofFn]
      omega
    exact Compresses.mono ((Serves.const (D.step_isUnitary _) 0).mul (h _ earlier).onOuter) (zero_add t).le
  exact Compresses.controlled (outcomesFirst D M).symm each (fun o O => actsOn_answerAll D (U O) k o)
    fun o => .of_submatrix ((actsOn_answerAll D T k o).trans (.submatrix _ (regroup e _)) :)

end Deferred

open Deferred in
/-- Soundness of the compressed oracle, when the distinguisher measures her interfaces. -/
theorem Serves.sound_measured {e : M × Memory σ s n ≃ M'} {U : Oracle σ (Word n) → ℕ → Op ((Q ⊕ R) × M)}
    {T : ℕ → Op ((Q ⊕ R) × M')} (h : ∀ j < D.queries, Serves e t (U · j) (T j)) (room : 2 * (D.queries * t) ≤ s)
    {start : Ket M} (state : IsState start) :
    |(unif (Oracle σ (Word n))).ex (fun O => measuredProb D start (U O)) -
      measuredProb D (tensor start (emptyTable σ s n) ∘ e.symm) T| ≤ s * queryError σ s n := by
  simp only [measuredProb_eq]
  exact (Serves.evolve (serves_round D h)).sound room (D.start_isState.tensor (isState_ket _)) state
    (D.output ·.1 = true)

end QuantumIdealCipher
