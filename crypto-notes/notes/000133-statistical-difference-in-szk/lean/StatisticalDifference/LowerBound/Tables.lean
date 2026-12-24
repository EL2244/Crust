import StatisticalDifference.Idea.Bias
import Shared.Cryptography.Ideal.Basic

/-!
# Random tables of indices and signs (Section 7.3)

Each entry of the table is a uniform index `j` and a bit of bias `x j`. Whatever the numbers `x j` are, the index of a new
entry is independent of all that has been seen. So an algorithm that makes few queries is unlikely to see a given index, and
unlikely to see any index twice.
-/

noncomputable section
namespace StatisticalDifference.LowerBound
open Complexity Cryptography Finset

variable {Q I R Y : Type}

/-- The randomized algorithm makes at most `q` queries to any oracle. -/
def FewQueries (X : Law (QueryAlg Q R Y)) (q : ℕ) : Prop := ∀ A ∈ X.support, ∀ T, (A.asked T).length ≤ q

/-- The entropy of the output of a randomized algorithm with the oracle `T`. -/
def outputEntropy (X : Law (QueryAlg Q R Y)) (T : Q → R) : ℝ := (X.map (·.run T)).entropy

/-- Some query has the index `j`. -/
def Hits (j : I) (A : QueryAlg Q (I × F2) Y) (T : Q → I × F2) : Prop := ∃ z ∈ A.asked T, (T z).1 = j

/-- Two different queries have the same index. -/
def Collides (A : QueryAlg Q (I × F2) Y) (T : Q → I × F2) : Prop :=
  ∃ z ∈ A.asked T, ∃ z' ∈ A.asked T, z ≠ z' ∧ (T z).1 = (T z').1

/-! ## What has been seen before a query -/

section
variable [DecidableEq Q] [DecidableEq I] (z : Q) (T : Q → I × F2)

/-- The indices that the algorithm sees before it first asks for the entry `z`. -/
def seenBefore : QueryAlg Q (I × F2) Y → Finset I
  | .ret _ => ∅
  | .ask z' next => if z' = z then ∅ else insert (T z').1 (seenBefore (next (T z')))

variable (A : QueryAlg Q (I × F2) Y)

theorem card_seenBefore_le : #(seenBefore z T A) ≤ (A.asked T).length := by
  induction A with
  | ret _ => exact le_rfl
  | ask z' next ih =>
    rw [seenBefore]
    split_ifs
    exacts [Nat.zero_le _, (card_insert_le ..).trans (Nat.succ_le_succ (ih _))]

theorem seenBefore_update (e : I × F2) : seenBefore z (Function.update T z e) A = seenBefore z T A := by
  induction A with
  | ret _ => rfl
  | ask z' next ih => by_cases h : z' = z <;> simp [seenBefore, h, ih]

theorem Collides.exists_seenBefore {T : Q → I × F2} {A : QueryAlg Q (I × F2) Y} (h : Collides A T) :
    ∃ z ∈ A.asked T, (T z).1 ∈ seenBefore z T A := by
  obtain ⟨z, hz, z', hz', ne, same⟩ := h
  suffices order : (T z').1 ∈ seenBefore z T A ∨ (T z).1 ∈ seenBefore z' T A from
    order.elim (fun h => ⟨z, hz, same ▸ h⟩) fun h => ⟨z', hz', same ▸ h⟩
  clear same
  induction A with
  | ret _ => cases hz
  | ask first next ih =>
    by_cases h : first = z
    · simp [seenBefore, h, ne]
    by_cases h' : first = z'
    · simp [seenBefore, h', ne.symm]
    simp only [seenBefore, ite_eq_right h, ite_eq_right h']
    exact (ih _ (List.mem_of_ne_of_mem (Ne.symm h) hz) (List.mem_of_ne_of_mem (Ne.symm h') hz')).imp mem_insert_of_mem
      mem_insert_of_mem

end

/-! ## Random tables -/

variable [Fintype Q] [Fintype I] [Nonempty I]

/-- A uniform index `j`, and a bit of bias `x j`. -/
def entry (x : I → ℝ) : Law (I × F2) := (unif I).bind fun j => (biasedBit (x j)).map (j, ·)

/-- A table of independent entries. -/
def table (Q : Type) [Fintype Q] (x : I → ℝ) : Law (Q → I × F2) := (entry x).iid Q

theorem pr_entry_mem (x : I → ℝ) (S : Finset I) : (entry x).pr (·.1 ∈ S) = #S / Fintype.card I := by
  have index : (entry x).map Prod.fst = unif I := by simp [entry]
  rw [← pr_unif_mem, ← index]
  rfl

variable (x : I → ℝ) {A : QueryAlg Q (I × F2) Y} {q : ℕ}

/-- Whether `z` is asked for does not depend on the entry `z`. If the set `S z T` does not either, then the index is unlikely
to fall in it. -/
theorem pr_index_mem_le [DecidableEq Q] (few : ∀ T, (A.asked T).length ≤ q) {s : ℕ} (S : Q → (Q → I × F2) → Finset I)
    (small : ∀ z T, #(S z T) ≤ s) (blind : ∀ z T e, S z (Function.update T z e) = S z T) :
    ((table Q x).pr fun T => ∃ z ∈ A.asked T, (T z).1 ∈ S z T) ≤ q * (s / Fintype.card I) := by
  have each (z : Q) : ((table Q x).pr fun T => z ∈ A.asked T ∧ (T z).1 ∈ S z T) ≤
      (table Q x).pr (z ∈ A.asked ·) * (s / Fintype.card I) := by
    have asked (T e) : z ∈ A.asked (Function.update T z e) ↔ z ∈ A.asked T := by
      simpa using A.exists_asked_congr (O := T) (O' := Function.update T z e) (bad := (· = z))
        fun _ ne => Function.update_of_ne ne ..
    rw [Law.pr_eq _ (z ∈ A.asked ·), ← Law.ex_mul_const, table, Law.iid, Law.pr_pi_update _ z]
    refine Law.ex_mono _ fun T => ?_
    simp only [asked, blind, Function.update_self]
    by_cases h : z ∈ A.asked T
    · simp only [h, true_and, ite_true, one_mul, pr_entry_mem]
      exact div_le_div_of_nonneg_right (Nat.cast_le.2 (small z T)) (Nat.cast_nonneg _)
    · simp [h]
  refine ((Law.pr_exists_le _ _).trans (sum_le_sum fun z _ => each z)).trans ?_
  rw [← sum_mul, ← Law.ex_card_filter]
  refine mul_le_mul_of_nonneg_right (Law.ex_le_const _ fun T => Nat.cast_le.2 ?_) (div_nonneg s.cast_nonneg (Nat.cast_nonneg _))
  exact (card_le_card fun z h => List.mem_toFinset.2 (mem_filter.1 h).2).trans ((List.toFinset_card_le _).trans (few T))

theorem pr_hits_le (few : ∀ T, (A.asked T).length ≤ q) (j : I) : (table Q x).pr (Hits j A) ≤ q / Fintype.card I := by
  classical
  have le := pr_index_mem_le x few (s := 1) (fun _ _ => {j}) (by simp) fun _ _ _ => rfl
  simp only [mem_singleton, Nat.cast_one, mul_one_div] at le
  exact le

/-- The birthday bound. -/
theorem pr_collides_le (few : ∀ T, (A.asked T).length ≤ q) : (table Q x).pr (Collides A) ≤ q ^ 2 / Fintype.card I := by
  classical
  rw [sq, mul_div_assoc]
  exact (Law.pr_mono _ fun _ => Collides.exists_seenBefore).trans (pr_index_mem_le x few (seenBefore · · A)
    (fun z T => (card_seenBefore_le z T A).trans (few T)) (seenBefore_update · · A))

end StatisticalDifference.LowerBound
