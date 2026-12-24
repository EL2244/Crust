import EvaluationWithoutOT.Attacks.Scores
import EvaluationWithoutOT.Definitions.Tasks

/-!
# A final record breaks key agreement

Eve makes the record and outputs the likelier value of Bob's key, as in the proofs of Theorems 7.1(b) and 1.3. She needs
no coins, since we fix the best ones.
-/

noncomputable section
namespace EvaluationWithoutOT

namespace Protocol
variable {P P' : Protocol Bool} {eve : List BitString → Bool}

theorem Agrees.agreementFailure_eq (h : P.Agrees P') (eve : Law (List BitString → Bool)) :
    P.agreementFailure eve = P'.agreementFailure eve := by
  rw [agreementFailure, agreementFailure, ← h.outputs_eq (by simp) (by simp), ← h.views_eq (by simp) (by simp)]
  refine congrArg _ (congrArg _ (Law.map_congr_support _ fun v hv => ?_))
  rw [h.output _ _ (fits_of_mem_views (by simp) (by simp) hv).2]

variable (P eve) in
/-- An execution scores one point if the keys differ, and one if Eve guesses Bob's. -/
def agreementScore (r : Secret × Secret) : ℝ :=
  (if P.result r alice ≠ P.result r bob then 1 else 0) + if eve (P.history r P.rounds) = P.result r bob then 1 else 0

theorem agreementFailure_of_score (high : 3 / 4 ≤ (twoTapes P.length).ex fun r => P.agreementScore eve r) :
    1 / 8 ≤ P.agreementFailure (.pure eve) := by
  have either {a b : ℝ} (h : 3 / 4 ≤ a + b) : 1 / 8 ≤ max a (b - 1 / 2) := by grind
  simp only [agreementScore, Law.ex_add, ← Law.pr_eq] at high
  rw [agreementFailure, outputs, views_eq]
  exact either high

end Protocol

/-- The parties often disagree, or Eve often guesses the key. -/
def breakAgreement : Goal where
  Met P A := 1 / 8 ≤ P.agreementFailure (.pure fun l => A (0, ⟨[], [], l⟩))
  congr h met := met.trans_eq (h.agreementFailure_eq _)

variable {Q R : Type} {μ : Law (Q → R)} {ok ok' all : Set Q} {t q : ℕ} {π : QueryProtocol Q R Bool}

/-- On average over the oracle, Eve finds the key almost as often as the parties agree on it. -/
theorem HasFinalRecord.exists_eavesdropper (h : HasFinalRecord μ ok (moves t) ok' q) (hπ : π.Within ok t)
    (ne : ok.Nonempty) : ∃ eve : List BitString → (Q → R) → Bool, (∀ l, Queryable ok' q (eve l)) ∧
      9 / 10 ≤ (μ.prod (twoTapes π.length)).ex fun ω => (π.run ω.1).agreementScore (eve · ω.1) ω.2 := by
  -- Her record makes the two keys nearly independent, so Lemma 6.7(b) applies.
  let tape := secret [] π.length
  let key (p : Party) (v : View) (O : Q → R) := (π.run O).output p v
  obtain ⟨Z, records, cheap, indep⟩ := h.protocol hπ ne tape tape (f := key)
    fun p v => (Queryable.run (hπ.output p v)).of_le (by omega)
  obtain ⟨guess, good⟩ := indep.guess_key
  -- Fix her best coins.
  obtain ⟨record, mem, best⟩ := records.exists_mem_ex_le fun record =>
    (μ.prod (twoTapes π.length)).ex fun ω => (π.run ω.1).agreementScore (fun l => guess (record l ω.1)) ω.2
  refine ⟨fun l O => guess (record l O), fun l => (cheap record mem l).map guess, le_trans ?_ best⟩
  let ρ := records.bind fun record => π.outcome μ tape tape key π.rounds bob fun v => record v.messages
  simp only [Protocol.agreementScore, Law.ex_add, ← Law.pr_eq]
  change _ ≤ (ρ.pr fun x => ¬x.2.1 = x.2.2) + ρ.pr fun x => guess x.1 = x.2.2
  change (ρ.pr fun x => x.2.1 = x.2.2) ≤ (ρ.pr fun x => guess x.1 = x.2.2) + _ at good
  rw [Law.pr_not]
  linarith [(record_error_le t.zero_le).trans (by norm_num : _ ≤ (1 / 20 : ℝ))]

theorem QueryProtocol.Within.agreementScore (hπ : π.Within ok t) (sub : ok ⊆ all)
    {eve : List BitString → (Q → R) → Bool} (cheap : ∀ l, Queryable all q (eve l)) (r : Secret × Secret) :
    Queryable all (attackCost t q) fun O => (π.run O).agreementScore (eve · O) r :=
  have guess := (hπ.view sub r bob le_rfl).bind fun v => cheap v.messages
  ((hπ.result sub r alice).bind fun a => (hπ.result sub r bob).bind fun b => guess.map fun g =>
    (if a ≠ b then 1 else 0) + if g = b then 1 else (0 : ℝ)).of_le (le_trans (by omega) (le_attackCost t q))

/-- **A final record breaks key agreement,** on average over the oracle. -/
theorem HasFinalRecord.attack (h : HasFinalRecord μ ok (moves t) ok' q) (hπ : π.Within ok t) (ne : ok.Nonempty)
    (sub : ok ⊆ all) (sub' : ok' ⊆ all) : breakAgreement.OnAverage μ π all (attackCost t q) := by
  obtain ⟨eve, cheap, mean⟩ := h.exists_eavesdropper hπ ne
  replace cheap (l) := (cheap l).mono sub' le_rfl
  refine breakAgreement.onAverage_of_score (fun x => eve x.2.messages) (fun r O => (π.run O).agreementScore (eve · O) r)
    mean (fun _ => (cheap _).of_le (le_trans (by omega) (le_attackCost t q))) (hπ.agreementScore sub cheap)
    (fun r O => ?_) fun O high => Protocol.agreementFailure_of_score (le_trans ?_ high)
  · unfold Protocol.agreementScore
    split_ifs <;> norm_num
  · linarith [(score_error_le t.zero_le q).trans (by norm_num : _ ≤ (1 / 10 : ℝ))]

end EvaluationWithoutOT
