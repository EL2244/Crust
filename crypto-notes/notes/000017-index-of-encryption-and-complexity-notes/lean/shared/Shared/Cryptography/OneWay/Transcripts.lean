import Shared.Cryptography.Definitions.Protocols
import Shared.Probability.Basic

/-!
# The transcript of a key agreement nearly determines the key

Given the transcript, the two secrets are independent. So an eavesdropper with unbounded time guesses Alice's key at least
as well as Bob does.
-/

noncomputable section
namespace Cryptography.Protocol
open Finset

variable {A B M K : Type} (P : Protocol A B M K)

theorem history_eq_take_view (a : A) (b : B) {i : ℕ} (hi : i ≤ P.messages) :
    P.history a b i = (List.ofFn (P.view a b)).take i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← List.take_append_getElem (by simpa using Nat.lt_of_succ_le hi), ← ih (Nat.le_of_succ_le hi), List.getElem_ofFn]
    rfl

theorem transcript_eq_ofFn_view (a : A) (b : B) : P.transcript a b = List.ofFn (P.view a b) :=
  (P.history_eq_take_view a b le_rfl).trans (List.take_of_length_le (by simp))

/-- The pairs of secrets that give one transcript form a rectangle. -/
theorem exists_view_rectangle (v : Fin P.messages → M) :
    ∃ (fitsA : A → Prop) (fitsB : B → Prop), ∀ a b, P.view a b = v ↔ fitsA a ∧ fitsB b := by
  refine ⟨fun a => ∀ i : Fin P.messages, i.val % 2 = 0 → P.sayA a ((List.ofFn v).take i) = v i,
    fun b => ∀ i : Fin P.messages, ¬i.val % 2 = 0 → P.sayB b ((List.ofFn v).take i) = v i, fun a b => ?_⟩
  have length (i : Fin P.messages) : ((List.ofFn v).take i).length = i := by simp
  trans ∀ i : Fin P.messages, P.next a b ((List.ofFn v).take i) = v i
  · refine ⟨?_, fun h => ?_⟩
    · rintro rfl i
      rw [← P.history_eq_take_view a b i.2.le]
      rfl
    have follows (i : ℕ) (hi : i ≤ P.messages) : P.history a b i = (List.ofFn v).take i := by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [history, ih (Nat.le_of_succ_le hi), h ⟨i, hi⟩, ← List.take_append_getElem (by simpa using Nat.lt_of_succ_le hi),
          List.getElem_ofFn]
    exact funext fun i => (congrArg (P.next a b) (follows i i.2.le)).trans (h i)
  · simp only [next, length, ← forall_and]
    exact forall_congr' fun i => by split_ifs with h <;> simp only [h] <;> tauto

/-- Some function of the transcript equals Alice's key at least as often as Bob's key does. -/
theorem exists_guess_key [Finite M] [Finite K] [Nonempty K] :
    ∃ d : (Fin P.messages → M) → K, 1 - P.error ≤ P.session.pr fun p => d p.1 = p.2 := by
  classical
  have := Fintype.ofFinite M
  have := Fintype.ofFinite K
  choose fitsA fitsB rectangle using P.exists_view_rectangle
  let weight (v : Fin P.messages → M) (k : K) : ℝ := P.secretA.pr fun a => fitsA v a ∧ P.keyA a (List.ofFn v) = k
  choose d best using fun v => Finite.exists_max (weight v)
  refine ⟨d, ?_⟩
  change 1 - ((P.secretA.prod P.secretB).pr fun w => ¬P.keyA w.1 (P.transcript w.1 w.2) = P.keyB w.2 (P.transcript w.1 w.2)) ≤
    (P.secretA.prod P.secretB).pr fun w => d (P.view w.1 w.2) = P.keyA w.1 (P.transcript w.1 w.2)
  rw [Law.pr_not, sub_sub_cancel]
  simp only [transcript_eq_ofFn_view]
  refine (Law.pr_eq_sum_fiber _ _ fun w : A × B => P.view w.1 w.2).trans_le
    ((sum_le_sum fun v _ => ?_).trans (Law.pr_eq_sum_fiber _ _ fun w : A × B => P.view w.1 w.2).ge)
  calc _ = ∑ k, weight v k * P.secretB.pr fun b => P.keyB b (List.ofFn v) = k ∧ fitsB v b := by
        refine (Law.pr_eq_sum_fiber _ _ fun w : A × B => P.keyB w.2 (List.ofFn v)).trans (sum_congr rfl fun k _ => ?_)
        refine (Law.pr_congr _ fun w => ?_).trans (Law.pr_prod_and ..)
        have := rectangle v w.1 w.2
        clear best rectangle
        grind
    _ ≤ ∑ k, weight v (d v) * P.secretB.pr fun b => P.keyB b (List.ofFn v) = k ∧ fitsB v b :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (best v k) (Law.pr_nonneg _ _)
    _ = _ := by
        rw [← mul_sum, ← Law.pr_eq_sum_fiber]
        refine (Law.pr_prod_and ..).symm.trans (Law.pr_congr _ fun w => ?_)
        have := rectangle v w.1 w.2
        clear best rectangle
        grind

/-- So a key of one bit is statistically far from a uniform one, given the transcript. -/
theorem half_sub_error_le_statDist [Finite M] (P : Protocol A B M (ZMod 2)) :
    1 / 2 - P.error ≤ statDist P.session ((P.session.map Prod.fst).prod (unif (ZMod 2))) := by
  obtain ⟨d, hd⟩ := P.exists_guess_key
  have close := (close_statDist P.session ((P.session.map Prod.fst).prod (unif (ZMod 2)))).pr_le fun p => d p.1 = p.2
  have ideal : (((P.session.map Prod.fst).prod (unif (ZMod 2))).pr fun p => d p.1 = p.2) ≤ 1 / 2 :=
    (Law.pr_prod ..).trans_le (Law.ex_le_const _ fun v =>
      (Law.pr_mono _ (E' := (· = d v)) fun _ => Eq.symm).trans_eq (by simp [pr_unif_eq]))
  linarith

end Cryptography.Protocol
