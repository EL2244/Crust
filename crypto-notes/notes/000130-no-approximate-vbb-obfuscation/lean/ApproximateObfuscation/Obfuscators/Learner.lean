import ApproximateObfuscation.Background.Machines
import ApproximateObfuscation.Obfuscators.OracleCircuits

/-!
# An adversary can record the queries of a circuit

An adversary that has an oracle circuit and the oracle can run the one with the other on random inputs, and write down all the
queries and answers. This file programs it as an oracle machine, which goes through the inputs and the gates in order.
-/

noncomputable section

namespace ApproximateObfuscation

open Complexity Cryptography

/-- A query and its answer, for each of `N` runs and each of `s` gates. -/
abbrev Record (N s ℓ : ℕ) : Type := Fin N × Fin s → Str ℓ × F2

namespace OracleNetlist

section
variable {ℓ a b N : ℕ} (C : OracleNetlist ℓ a b) (R : Str ℓ → F2) (samples : Fin N → Str a)

/-- The record of the runs on the sample inputs. -/
def record : Record N C.1 ℓ := fun p => (C.query R (samples p.1) p.2, R (C.query R (samples p.1) p.2))

/-- The record, as far as it can be made from a list of the answers. -/
def recordFrom (answers : List F2) : Record N C.1 ℓ := fun p =>
  (C.queryFrom (samples p.1) (C.replay (samples p.1) fun g _ => answers.getD (finProdFinEquiv (p.1, g)).val 0) p.2,
    answers.getD (finProdFinEquiv p).val 0)

/-- The first query that has no answer yet. -/
def nextQuery (answers : List F2) : Str ℓ :=
  if h : answers.length < N * C.1 then (C.recordFrom samples answers (finProdFinEquiv.symm ⟨answers.length, h⟩)).1 else 0

/-- Each query is determined by the answers before it. -/
theorem recordFrom_query {answers : List F2} {p : Fin N × Fin C.1}
    (h : ∀ p', finProdFinEquiv p' < finProdFinEquiv p → answers.getD (finProdFinEquiv p').val 0 = (C.record R samples p').2) :
    (C.recordFrom samples answers p).1 = (C.record R samples p).1 :=
  queryFrom_congr fun _ lt => replay_eq fun g le => h (p.1, g) (Nat.add_lt_add_right (le.trans_lt lt) _)

theorem recordFrom_answers :
    C.recordFrom samples ((fun l => l ++ [R (C.nextQuery samples l)])^[N * C.1] []) = C.record R samples := by
  let after (k : ℕ) := (fun l => l ++ [R (C.nextQuery samples l)])^[k] []
  have right (k) (le : k ≤ N * C.1) : (after k).length = k ∧
      ∀ p, (finProdFinEquiv p).val < k → (after k).getD (finProdFinEquiv p).val 0 = (C.record R samples p).2 := by
    induction k with
    | zero => exact ⟨rfl, nofun⟩
    | succ k ih =>
      obtain ⟨length, earlier⟩ := ih (by omega)
      rw [show after (k + 1) = after k ++ [R (C.nextQuery samples (after k))] from Function.iterate_succ_apply' ..]
      generalize after k = l at length earlier
      subst length
      refine ⟨by simp, fun p lt => ?_⟩
      obtain lt | eq := Nat.lt_succ_iff_lt_or_eq.1 lt
      · rw [← earlier p lt, List.getD_eq_getElem?_getD, List.getElem?_append_left lt, List.getD_eq_getElem?_getD]
      · have current : finProdFinEquiv.symm ⟨l.length, le⟩ = p := (Equiv.symm_apply_eq _).2 (Fin.ext eq.symm)
        rw [nextQuery, dite_eq_left (Nat.lt_of_succ_le le), current,
          C.recordFrom_query R samples fun p' lt => earlier p' (by omega), eq]
        simp [record]
  have all (p) := (right _ le_rfl).2 p (finProdFinEquiv p).2
  exact funext fun p => Prod.ext (C.recordFrom_query R samples fun p' _ => all p') (all p)

end

/-- An efficient oracle machine records `N` runs on random inputs, and then applies any efficient test `D` to the record. -/
theorem exists_learner {α : Type} [Coded α] {ℓ a b N : α → ℕ} {C : ∀ c, OracleNetlist (ℓ c) (a c) (b c)} (hℓ : PTime enc ℓ)
    (ha : PTime enc a) (hN : PTime enc N) (hC : PTime enc C) {D : ∀ c, Record (N c) (C c).1 (ℓ c) → Law F2} (hD : PPT D) :
    ∃ M : ∀ c, OracleMachine Unit (Str (ℓ c)) F2, OracleMachine.IsEfficient M ∧
      ∀ c R, (M c).accepts () R = (unif (Fin (N c) → Str (a c))).ex fun samples => (D c ((C c).record R samples)).pr (· = 1) := by
  obtain ⟨r, test, hr, htest, tests⟩ := (ppt_iff.1 hD).common (Z := fun _ _ => F2) (by ptime)
  obtain ⟨coins, draw, hcoins, hdraw, draws⟩ : PSample enc fun c => unif ((Fin (N c) → Str (a c)) × Str (r c)) := by ptime
  have hrecord : Efficient fun c => Function.uncurry ((C c).recordFrom (N := N c)) := by
    unfold recordFrom
    efficient
  refine ⟨fun c => ⟨coins c, N c * (C c).1, fun v => (C c).nextQuery (draw c v.2.1).1 v.2.2,
    fun v => test c ((C c).recordFrom (draw c v.2.1).1 v.2.2) (draw c v.2.1).2⟩,
    OracleMachine.isEfficient_iff.2 ⟨hcoins, ?_, ?_, ?_⟩, fun c R => ?_⟩
  iterate 3 dsimp only [nextQuery]; ptime [hrecord.call₂]
  simp only [OracleMachine.accepts, OracleMachine.answers, recordFrom_answers]
  refine (pr_unif_comp (draws c).symm fun z => test c ((C c).record R z.1) z.2 = 1).trans ?_
  simp only [pr_unif_prod, tests, pr_law]

end OracleNetlist

end ApproximateObfuscation
