import SparseSearchToDecision.Lpn.Tables
import SparseSearchToDecision.Lpn.WrongKeys

/-!
# Selecting the key from a list (Section 6.2)

The first half of the samples gives a list of candidates. The output is the candidate that satisfies the most samples of
the second half. By Lemma 6.3 and a union bound this is the key, provided that the key is in the list.
-/

noncomputable section
namespace SparseSearchToDecision.Lpn
open Complexity Cryptography Finset Function

variable {J : Type} [Fintype J] {n k M m' : ℕ}

/-- A member of the list that satisfies the largest number of samples. -/
def best (samples : Fin M → Sample n k) (list : J → Str n) : Str n :=
  firstOf {y ∈ univ.image list | ∀ j, score samples (list j) ≤ score samples y} 0

theorem exists_eq_best (samples : Fin M → Sample n k) (list : J → Str n) (j : J) :
    ∃ i, list i = best samples list ∧ score samples (list j) ≤ score samples (list i) := by
  obtain ⟨top, -, highest⟩ := exists_max_image univ (fun i => score samples (list i)) ⟨j, mem_univ j⟩
  have winner : best samples list ∈ {y ∈ univ.image list | ∀ j, score samples (list j) ≤ score samples y} :=
    firstOf_mem ⟨list top, mem_filter.2 ⟨mem_image_of_mem _ (mem_univ top), fun i => highest i (mem_univ i)⟩⟩ 0
  obtain ⟨i, -, same⟩ := mem_image.1 (mem_filter.1 winner).1
  exact ⟨i, same, same ▸ (mem_filter.1 winner).2 j⟩

/-- Making a list from the first half of the samples, and selecting from it with the second half. -/
def selectFrom (fits : 2 * M ≤ m') (makeList : (Fin M → Sample n k) → Law (J → Str n)) (seen : Samples n m' k) :
    Law (Str n) :=
  (makeList (blocks fits (zip seen) 0)).map (best (blocks fits (zip seen) 1))

/-- The success of a solver on a uniform key is its average success on a fixed key. -/
theorem recoveryProb_eq (A : Law (Tuples n m' k)) (η : ℝ) (solver : Samples n m' k → Law (Str n)) :
    recoveryProb A η solver = (unif (Str n)).ex fun x => ((withKey A (noisyXor η) x).bind solver).pr (IsKey k x) := by
  rw [recoveryProb, plantedLocal_eq]
  rfl

theorem le_recoveryProb {A : Law (Tuples n m' k)} {η p : ℝ} {solver : Samples n m' k → Law (Str n)}
    (every_key : ∀ x, p ≤ ((withKey A (noisyXor η) x).bind solver).pr (IsKey k x)) : p ≤ recoveryProb A η solver :=
  (Law.const_le_ex _ every_key).trans_eq (recoveryProb_eq A η solver).symm

variable [NeZero n] (model : Positions) {η : ℝ}

/-- If the key is in the list, then it is selected, unless one of the wrong candidates scores as high. -/
theorem pr_best_wrong_le (k_pos : 0 < k) (large : 4 * k ^ 2 ≤ n) (nonneg : 0 ≤ η) (lt_half : η < 1 / 2)
    {x : Str n} {list : J → Str n} (listed : ∃ j, list j = x) :
    (((model.sample (noisyXor η : Predicate k) x).iid (Fin M)).pr fun samples => ¬IsKey k x (best samples list)) ≤
      Fintype.card J * Real.exp (-((1 - 2 * η) ^ 2 * M / (4 * n))) := by
  obtain ⟨j, is_key⟩ := listed
  calc _ ≤ ((model.sample (noisyXor η : Predicate k) x).iid (Fin M)).pr fun samples =>
          ∃ i, ¬IsKey k x (list i) ∧ score samples x ≤ score samples (list i) :=
        Law.pr_mono _ fun samples wrong => by
          obtain ⟨i, chosen, as_high⟩ := exists_eq_best samples list j
          exact ⟨i, chosen ▸ wrong, is_key ▸ as_high⟩
    _ ≤ _ := Law.pr_exists_le_card_mul_const _ fun i => by
        by_cases key : IsKey k x (list i)
        · exact (Law.pr_eq_zero _ fun _ both => both.1 key).trans_le (Real.exp_pos _).le
        · exact (Law.pr_mono _ fun _ => And.right).trans (pr_score_le model k_pos large nonneg lt_half key)

/-- The key is recovered almost as often as it is in the list. -/
theorem le_pr_selectFrom (k_pos : 0 < k) (large : 4 * k ^ 2 ≤ n) (nonneg : 0 ≤ η) (lt_half : η < 1 / 2)
    (fits : 2 * M ≤ m') (makeList : (Fin M → Sample n k) → Law (J → Str n)) (x : Str n) :
    ((((model.sample (noisyXor η) x).iid (Fin M)).bind makeList).pr fun list => ∃ j, list j = x) -
        Fintype.card J * Real.exp (-((1 - 2 * η) ^ 2 * M / (4 * n))) ≤
      ((withKey (model.hypergraph n m' k) (noisyXor η) x).bind (selectFrom fits makeList)).pr (IsKey k x) := by
  set half := (model.sample (noisyXor η : Predicate k) x).iid (Fin M)
  have independent : (withKey (model.hypergraph n m' k) (noisyXor η) x).bind (selectFrom fits makeList) =
      (half.bind makeList).bind fun list => half.map (best · list) :=
    calc _ = (half.prod half).bind fun halves => (makeList halves.1).map (best halves.2) := by
          rw [model.withKey_hypergraph, ← iid_map_halves _ fits]
          rfl
      _ = _ := half.bind_congr fun first => half.bind_comm (makeList first) fun second list => .pure (best second list)
  rw [independent, Law.pr_bind (half.bind makeList), ← ex_ind, ← (half.bind makeList).ex_const (_ * _), ← Law.ex_sub]
  refine Law.ex_mono _ fun list => ?_
  by_cases listed : ∃ j, list j = x
  · have rarely_wrong := pr_best_wrong_le (M := M) model k_pos large nonneg lt_half listed
    rw [Law.pr_not] at rarely_wrong
    rw [ind_pos listed, Law.pr_map]
    exact sub_le_comm.1 rarely_wrong
  · rw [ind_neg listed]
    exact (sub_nonpos.2 (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)).trans (Law.pr_nonneg _ _)

end SparseSearchToDecision.Lpn
