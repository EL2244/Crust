import EquivalenceEncryption.Security.Overwriting
import EquivalenceEncryption.Security.Experiment
import Shared.Probability.Concentration.Hoeffding

/-! # An attacker reveals the secret cells

Overwriting a set of cells destroys the attacker's edge if the set contains a secret cell, and otherwise changes nothing. So each
test reveals one binary digit of the secret column in one row. Unlike an ordinary binary search, the tests do not depend on each
other's results. -/

noncomputable section
namespace EquivalenceEncryption
open Finset Matrix Complexity Cryptography Real
variable {G : Symmetry} {p : OddPrime} {n B t q : ℕ} {I : Instance p n} {M : Table p n} {ε : ℚ}

/-! ## The solver -/

/-- The mean outcome of the experiments is below `ε / 4` in absolute value. -/
def LooksErased (ε : ℚ) (results : List Bool) : Prop := |((results.map score).sum : ℤ) / (results.length : ℚ)| < ε / 4

open Classical in
/-- The column whose binary digits are 1 at the tests that look erased. -/
def secretColumn (ε : ℚ) (results : Test n → List Bool) (i : Fin n) : ℕ :=
  ∑ j : Fin n, if ∀ k : Fin (Nat.clog 2 n), j.val.testBit k.val ↔ LooksErased ε (results (i, k)) then j.val else 0

/-- Reads off the secret cells, and solves for their entries. -/
def solveFromTests (ε : ℚ) (I : Instance p n) (results : Test n → List Bool) : Table p n :=
  placed (secretColumn ε results) (findEntries I (secretColumn ε results))

@[ptime] theorem ptime_solveFromTests {α : Type} {e : α → Tree} {p : α → OddPrime} {n : α → ℕ} {ε : α → ℚ}
    {I : ∀ a, Instance (p a) (n a)} {results : ∀ a, Test (n a) → List Bool} (hp : PTime e p) (hn : PTime e n) (hε : BTime e ε)
    (hI : PTime e I) (hr : PTime e results) : PTime e fun a => solveFromTests (ε a) (I a) (results a) := by
  have columns : PTime e fun a => secretColumn (ε a) (results a) := by polytime
  have entries := ptime_findEntries hp hn hI columns
  polytime

/-! ## One test -/

/-- **Overwriting a secret cell erases the message, and overwriting other cells does nothing.** -/
theorem RigidKey.edge_overwritten (key : RigidKey G B I M) (S : Strategy (Ciphertext p n t)) (Z : Finset (Fin n × Fin n)) :
    edge (wins S (encryptOverwritten B t I Z)) = if ∀ z ∈ Z, M z.1 z.2 = 0 then edge (wins S (encrypt B t I)) else 0 := by
  have table (bit : Bool) :
      (tableFor B I bit).bind (overwrite Z) = if ∀ z ∈ Z, M z.1 z.2 = 0 then tableFor B I bit else unif (Table p n) := by
    cases bit
    exacts [(unif_overwrite Z).trans (ite_self _).symm, key.overwrite_noisyTable Z]
  simp only [encryptOverwritten, table]
  split_ifs
  · rfl
  · exact edge_wins_eq_zero fun m m' length =>
      congrArg (fun ℓ => (((unif (Table p n)).iid (Fin t)).iid (Fin ℓ)).map List.ofFn) length

/-- By Hoeffding's inequality, `q` experiments tell an edge of 0 from an edge of `ε / 2`. -/
theorem pr_test_errs (pos : 0 < n) (hε : 0 < ε) (many : 32 * log (4 * n ^ 2) / ε ^ 2 ≤ q) {outcome : Law Bool} {erased : Prop}
    (zero : erased → edge outcome = 0) (large : ¬erased → ε / 2 ≤ |edge outcome|) :
    (((outcome.iid (Fin q)).map List.ofFn).pr fun results => ¬(erased ↔ LooksErased ε results)) ≤ 1 / (2 * n ^ 2) := by
  have ε_pos : (0 : ℝ) < ε := by exact_mod_cast hε
  rw [Law.pr_map]
  refine (Law.pr_mono _ fun results errs => ?_).trans
    ((Law.hoeffding_mean_of_abs_le_one (Fin q) outcome _ abs_score (ε := ε / 4) (by positivity)).trans ?_)
  · have looks : LooksErased ε (List.ofFn results) ↔ |(∑ r, (score (results r) : ℝ)) / q| < ε / 4 := by
      rw [LooksErased, List.map_ofFn, List.sum_ofFn, List.length_ofFn, ← Rat.cast_lt (K := ℝ)]
      push_cast
      rfl
    rw [Fintype.card_fin, ← edge]
    by_cases h : erased
    · simpa [zero h, h, looks] using errs
    · have small := looks.1 (by simpa [h] using errs)
      rw [abs_sub_comm]
      linarith [large h, abs_sub_abs_le_abs_sub (edge outcome) ((∑ r, (score (results r) : ℝ)) / q)]
  · rw [div_le_iff₀ (by positivity)] at many
    rw [Fintype.card_fin]
    calc _ ≤ 2 * exp (-log (4 * n ^ 2)) := by gcongr 2 * exp (-?_); linarith
      _ = _ := by rw [Real.exp_neg, exp_log (by positivity)]; ring

/-! ## All the tests -/

theorem secretColumn_eq {results : Test n → List Bool} {i column : Fin n}
    (h : ∀ k, column.val.testBit k.val ↔ LooksErased ε (results (i, k))) : secretColumn ε results i = column.val := by
  have beyond (j : Fin n) {k : ℕ} (hk : Nat.clog 2 n ≤ k) : j.val.testBit k = false :=
    Nat.testBit_lt_two_pow (j.isLt.trans_le ((Nat.le_pow_clog one_lt_two n).trans (Nat.pow_le_pow_right two_pos hk)))
  refine (Fintype.sum_eq_single column fun j ne => ite_eq_right fun same => ne ?_).trans (ite_eq_left h)
  refine Fin.ext (Nat.eq_of_testBit_eq fun k => ?_)
  obtain hk | hk := lt_or_ge k (Nat.clog 2 n)
  · exact Bool.eq_iff_iff.2 ((same ⟨k, hk⟩).trans (h ⟨k, hk⟩).symm)
  · rw [beyond j hk, beyond column hk]

/-- Steps 2 and 3 of Theorem 9.5. If the code is rigid and the attacker has an edge on this key, then half of the time all tests
are right, and the instance is solved. -/
theorem RigidKey.half_le_pr_solves (key : RigidKey G B I M) (pos : 0 < n) (hε : 0 < ε) (many : 32 * log (4 * n ^ 2) / ε ^ 2 ≤ q)
    {S : Strategy (Ciphertext p n t)} (good : ε / 2 ≤ |edge (wins S (encrypt B t I))|) :
    1 / 2 ≤ (testResults B q I S).pr fun results => Solves G I (solveFromTests ε I results) := by
  obtain ⟨σ, d, hd, rfl⟩ := key.secret.1
  let Errs (test : Test n) (results : List Bool) : Prop := ¬((σ test.1).val.testBit test.2.val ↔ LooksErased ε results)
  have each (test : Test n) : ((testResults B q I S).pr fun results => Errs test (results test)) ≤ 1 / (2 * n ^ 2) := by
    have misses : (∀ z ∈ testedCells test, monomialMatrix σ d z.1 z.2 = 0) ↔ ¬(σ test.1).val.testBit test.2.val := by
      simp only [testedCells, mem_filter, mem_univ, true_and, monomialMatrix_apply, ite_eq_right_iff, (hd _).ne_zero]
      exact ⟨fun h digit => h (test.1, σ test.1) ⟨rfl, digit⟩ rfl, fun h z hz same => h (hz.1 ▸ same ▸ hz.2)⟩
    rw [testResults, Law.pr_pi_apply (A := fun _ => List Bool) _ test (Errs test)]
    refine pr_test_errs pos hε many (fun digit => ?_) fun digit => ?_
    · rw [key.edge_overwritten, ite_eq_right fun all => misses.1 all digit]
    · rwa [key.edge_overwritten, ite_eq_left (misses.2 digit)]
  have few : Fintype.card (Test n) * (1 / (2 * n ^ 2) : ℝ) ≤ 1 / 2 := calc
    _ ≤ (n * n : ℕ) * (1 / (2 * n ^ 2) : ℝ) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      gcongr
      exact Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    _ = 1 / 2 := by push_cast; field_simp
  have union := (Law.pr_exists_le_card_mul_const _ each).trans few
  refine le_trans (by rw [Law.pr_not]; linarith) (Law.pr_mono _ (E := fun results => ¬∃ test, Errs test (results test)) ?_)
  intro results right
  have columns : secretColumn ε results = fun i => (σ i).val :=
    funext fun i => secretColumn_eq fun k => not_not.1 fun errs => right ⟨(i, k), errs⟩
  rw [solveFromTests, columns]
  exact (key.rigid.mono key.pos).findEntries_solves pos hd key.secret.2

end EquivalenceEncryption
