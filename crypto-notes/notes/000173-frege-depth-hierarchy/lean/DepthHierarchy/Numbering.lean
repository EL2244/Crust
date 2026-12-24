import DepthHierarchy.Numbering.Correct
import Shared.Complexity.PolyTime.Tactic
import Shared.Complexity.PolyTime.Calculus.MoreLists
import Shared.Complexity.Machines.Time
/-!
# Writing the formulas down

With suitable numbers for its variables, `τ_{d,k,n}` has size `n^Θ(d+1)` and can be written down in time polynomial in that size.
-/
namespace DepthHierarchy
open ProofSystems Complexity Lift

namespace Listing
variable {d k n : ℕ}

/-- The number of points of the ordering principle, and of shares in each of the first `d` lifts. -/
def shares (k n : ℕ) : ℕ := k * (8 * n) * (8 * n)

/-- The number of rows in those lifts. -/
def height (k n : ℕ) : ℕ := rows (shares k n) (2 ^ 14 * (k * (8 * n)))

/-- The ordering principle after `d` lifts. -/
def stage (d k n : ℕ) : Listing ℕ := (lifted (shares k n) (height k n))^[d] (renumber (ordering (shares k n)))

def final (d k n : ℕ) : Listing ℕ := lifted k (rows k (2 ^ 14 * k)) (stage d k n)

theorem stage_succ : stage (d + 1) k n = lifted (shares k n) (height k n) (stage d k n) := Function.iterate_succ_apply' _ _ _

theorem stage_numbers (d k n : ℕ) : (stage d k n).Numbers (liftTimes (shares k n) (2 ^ 14 * (k * (8 * n))) (OP (shares k n)) d) := by
  induction d with
  | zero => exact (ordering_lists _).renumber
  | succ d ih => rw [stage_succ]; exact ih.lifted _ _

theorem final_numbers (d k n : ℕ) : (final d k n).Numbers (separating d k n) := (stage_numbers d k n).lifted _ _

/-! ## Size -/

section
variable (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
include hn hk hkn

theorem parameters : 9 ≤ shares k n ∧ n ≤ shares k n ∧ shares k n ≤ height k n ∧ rows k (2 ^ 14 * k) ≤ height k n ∧
    height k n ≤ n ^ 32 := by
  have hD : k * 16 ≤ k * (8 * n) := Nat.mul_le_mul_left k (by omega)
  have hs : 1 * (8 * n) ≤ shares k n := Nat.mul_le_mul_right _ (by omega)
  refine ⟨by omega, by omega, Nat.le_succ_of_le (Nat.le_mul_of_pos_left _ (by omega)), ?_, ?_⟩
  · exact Nat.succ_le_succ (Nat.mul_le_mul (by omega) (by omega))
  · have pos : 0 < n ^ 5 := by positivity
    calc height k n ≤ 10 * (2 ^ 14 * (n * (8 * n))) * (n * (8 * n) * (8 * n)) + 1 := by unfold height shares rows; gcongr
      _ ≤ 2 ^ 27 * n ^ 5 := by linarith
      _ ≤ n ^ 27 * n ^ 5 := by gcongr
      _ = n ^ 32 := by ring

theorem stage_size (d : ℕ) : n ^ (d + 1) ≤ (stage d k n).2.length ∧ (stage d k n).weight ≤ (height k n ^ 6) ^ (d + 1) := by
  obtain ⟨nine, low, le, -, -⟩ := parameters hn hk hkn
  induction d with
  | zero =>
    simp only [stage, Function.iterate_zero, id, length_renumber, weight_renumber, zero_add, pow_one]
    exact ⟨low.trans (le_length_ordering _),
      (weight_ordering nine).trans ((Nat.pow_le_pow_left le 4).trans (Nat.pow_le_pow_right (by omega) (by omega)))⟩
  | succ d ih =>
    rw [stage_succ, pow_succ n, pow_succ (height k n ^ 6)]
    exact ⟨(Nat.mul_le_mul ih.1 (low.trans le)).trans (le_length_lifted _ _ _),
      (weight_lifted le (nine.trans le) _).trans (Nat.mul_le_mul_right _ ih.2)⟩

theorem stage_weight {i : ℕ} (hi : i ≤ d) : (stage i k n).weight ≤ (n ^ (d + 1)) ^ 192 :=
  calc (stage i k n).weight ≤ (height k n ^ 6) ^ (i + 1) := (stage_size hn hk hkn i).2
    _ ≤ ((n ^ 32) ^ 6) ^ (i + 1) := by gcongr; exact (parameters hn hk hkn).2.2.2.2
    _ ≤ (n ^ (d + 1)) ^ 192 := by simp only [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)

theorem final_size (d : ℕ) : n ^ (d + 1) ≤ (final d k n).toCNF.size ∧ (final d k n).toCNF.size ≤ n ^ (386 * (d + 1)) := by
  obtain ⟨_, _, lists⟩ := (final_numbers d k n).lists
  obtain ⟨-, -, -, last, top⟩ := parameters hn hk hkn
  have wide : 10 * k ≤ 10 * (2 ^ 14 * k) * k := Nat.mul_le_mul_right k (by omega)
  rw [lists.size]
  constructor
  · have : (stage d k n).2.length ≤ (final d k n).2.length := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (le_length_lifted _ _ _)
    have := (stage_size hn hk hkn d).1
    omega
  · calc (final d k n).2.length * 3 ≤ (final d k n).weight * 2 ^ 2 := by rw [weight]; omega
      _ ≤ (stage d k n).weight * rows k (2 ^ 14 * k) ^ 6 * n ^ 2 :=
        Nat.mul_le_mul (weight_lifted (by unfold rows; omega) (by unfold rows; omega) _) (Nat.pow_le_pow_left hn 2)
      _ ≤ (n ^ (d + 1)) ^ 192 * (n ^ 32) ^ 6 * n ^ 2 := by grw [stage_weight hn hk hkn le_rfl, last, top]
      _ ≤ n ^ (386 * (d + 1)) := by simp only [← pow_mul, ← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)

end

/-! ## Time -/

theorem polyTime_ordering : PolyTime fun m => renumber (ordering m) := by polytime

theorem polyTime_liftedVars : PolyTime fun p : ℕ × ℕ × Listing ℕ => liftedVars p.1 p.2.1 p.2.2 := by polytime [Bool.toNat]

theorem polyTime_liftedClauses : PolyTime fun p : ℕ × ℕ × Listing ℕ => liftedClauses p.1 p.2.1 p.2.2 := by
  polytime [Bool.toNat, List.offDiag]

theorem polyTime_lifted : PolyTime fun p : ℕ × ℕ × Listing ℕ => lifted p.1 p.2.1 p.2.2 := by
  polytime [polyTime_liftedVars, polyTime_liftedClauses]

/-- Each lift takes polynomial time, and no intermediate listing is much longer than `n^(d+1)`. -/
theorem ptime_final {α : Type} {e : α → Tree} {d k n : α → ℕ} (hd : PTime e d) (hk : PTime e k) (hn : PTime e n)
    (valid : ∀ a, 2 ≤ n a ∧ 1 ≤ k a ∧ k a ≤ n a) (budget : PBound e fun a => n a ^ (d a + 1)) :
    PTime e fun a => (final (d a) (k a) (n a)).toCNF := by
  have B := budget.pow 192
  have small := SmallIf.prod (.list B (.le B)) (.list B (.prod (.le B) (.list (.const 3) (.prod (.le B)
    (.mem (PTime.const (e := e) bools))))))
  have stages : PTime e fun a => stage (d a) (k a) (n a) := by
    refine PTime.iterate_of_invariant (f := fun a => lifted (shares (k a) (n a)) (height (k a) (n a))) small (fun a i hi => ?_)
      (by polytime [polyTime_lifted]) hd (by polytime [polyTime_ordering])
    obtain ⟨⟨_, _, lists⟩, vars, clauses⟩ := stage_numbers i (k a) (n a)
    have le := stage_weight (valid a).1 (valid a).2.1 (valid a).2.2 hi
    exact ⟨⟨(Nat.le_succ_of_le (Nat.le_add_right _ _)).trans le, fun v hv => (vars v hv).trans le⟩,
      (Nat.le_succ_of_le (Nat.le_add_left _ _)).trans le, fun c hc => ⟨(clauses c hc).1.trans le, (lists.length_clause hc).le,
        fun l hl => ⟨((clauses c hc).2 l hl).trans le, by cases l.2 <;> simp [bools]⟩⟩⟩
  polytime [polyTime_lifted]

end Listing

open Listing in
theorem exists_numbering : ∃ (c : ℕ) (Φ : ℕ → ℕ → ℕ → CNF ℕ),
    PolyTimeIn (fun (d, k, n) => (Φ d k n).size) (fun ((d, k, n) : ℕ × ℕ × ℕ) => Φ d k n) ∧
    ∀ d k n : ℕ, 2 ≤ n → 1 ≤ k → k ≤ n → (∃ name, (separating d k n).Renamed name (Φ d k n)) ∧
      n ^ (d + 1) ≤ (Φ d k n).size ∧ (Φ d k n).size ≤ n ^ (c * (d + 1)) := by
  -- Parameters outside the range `1 ≤ k ≤ n`, `2 ≤ n` are moved into it.
  refine ⟨386, fun d k n => (final d (max k 1) (max n (max k 2))).toCNF, ?_, fun d k n hn hk hkn => ?_⟩
  · let T (p : ℕ × ℕ × ℕ) := max p.2.2 (max p.2.1 2) ^ (p.1 + 1)
    have self := PTime.paddedBy_self (T := T)
    refine PolyTimeIn.of_le (T := T) ((polyTimeIn_pow_iff (by polytime) (by polytime)).2 ?_)
      fun (d, k, n) => (final_size (k := max k 1) (n := max n (max k 2)) (by omega) (by omega) (by omega) d).1
    exact ptime_final (e := paddedBy T) (k := fun p => max p.2.1 1) (n := fun p => max p.2.2 (max p.2.1 2)) self.fst (by polytime)
      (by polytime) (fun _ => by omega) (PTime.paddedBy_bound T).pbound
  · dsimp only
    rw [show max k 1 = k by omega, show max n (max k 2) = n by omega]
    obtain ⟨name, _, lists⟩ := (final_numbers d k n).lists
    exact ⟨⟨name, lists.renamed⟩, final_size hn hk hkn d⟩

end DepthHierarchy
