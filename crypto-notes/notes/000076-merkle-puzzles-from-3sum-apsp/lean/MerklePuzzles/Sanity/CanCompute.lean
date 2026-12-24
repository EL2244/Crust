import MerklePuzzles.Models.BothModels
import MerklePuzzles.Sanity.MustRead
import MerklePuzzles.Sums.Parameters

/-!
# The models compute what they should

Neither the solvers nor the attackers are too weak. The textbook algorithm for 3SUM and 3XOR has its textbook cost, and
an eavesdropper can read a bit that is sent in the clear. So the definition of security is one that a protocol can fail.
-/

noncomputable section
namespace MerklePuzzles
open Filter

/-- List the sums of all pairs from the first two lists, and look up the negatives of the third. -/
theorem threeSum_quadratic [Scale] [Model] (c : ℕ) : Solvable ⊤ 2 (threeSum c) := by
  have := Grows.length
  -- Shifted by `2 N ^ c`, a sum of two entries is a position in a table.
  let key (N : ℕ) (z : ℤ) : Fin (4 * N ^ c + 1) := Fin.ofNat _ (z + (2 * N ^ c : ℕ)).toNat
  have found := Fast.tally (a := 2) (X := fun N => Fin 3 → Fin N → Bounded (N ^ c))
    (key := fun N v (p : Fin N × Fin N) => key N (v 0 p.1 + v 1 p.2)) (value := fun _ _ _ => 1)
    (query := fun N v (k : Fin N) => key N (-v 2 k)) .of_local .of_local .of_local
  have answer := ((Fast.total.mono (b := 2)).comp found).step fun _ _ total => decide (total ≠ 0)
  refine .of_computes answer.computes (.of_forall fun N v _ => ?_)
  have same (i j k : Fin N) : key N (v 0 i + v 1 j) = key N (-v 2 k) ↔ (v 0 i + v 1 j + v 2 k : ℤ) = 0 := by
    have := abs_le.1 (v 0 i).2
    have := abs_le.1 (v 1 j).2
    have := abs_le.1 (v 2 k).2
    rw [Fin.ext_iff, Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  simp only [decide_eq_true_eq, Ne, Finset.sum_eq_zero_iff, Finset.mem_univ, true_imp_iff, ite_eq_right_iff, same,
    Prod.forall]
  grind

/-- The same algorithm for strings of bits. -/
theorem threeXor_quadratic [Scale] [Model] (c : ℕ) : Solvable ⊤ 2 (threeXor c) := by
  have := Grows.length
  have strings : Grows (fun N => 2 ^ (c * Nat.clog 2 N)) (c * max (0 + 1) 0) :=
    (Grows.pow (f := fun N => 2 * N + 1) c).of_le fun N => by
      rw [Nat.mul_comm, Nat.pow_mul]
      refine Nat.pow_le_pow_left ?_ c
      rcases Nat.lt_or_ge 1 N with large | small
      · have := Nat.pow_pred_clog_lt_self one_lt_two large
        rw [← Nat.succ_pred_eq_of_pos (Nat.clog_pos one_lt_two large), Nat.pow_succ]
        omega
      · rw [Nat.clog_of_right_le_one small]
        omega
  have found := Fast.tally (a := 2) (X := fun N => Fin 3 → Fin N → BitString (c * Nat.clog 2 N))
    (K := fun N => Fin (c * Nat.clog 2 N) → ZMod 2)
    (key := fun N v (p : Fin N × Fin N) l => ((v 0 p.1 l).toNat + (v 1 p.2 l).toNat : ZMod 2)) (value := fun _ _ _ => 1)
    (query := fun N v (k : Fin N) l => ((v 2 k l).toNat : ZMod 2)) .of_local .of_local .of_local
  have answer := ((Fast.total.mono (b := 2)).comp found).step fun _ _ total => decide (total ≠ 0)
  refine .of_computes answer.computes (.of_forall fun N v _ => ?_)
  have xor : ∀ x y z : Bool, (x.toNat + y.toNat : ZMod 2) = z.toNat ↔ (x ^^ y ^^ z) = false := by decide
  simp only [decide_eq_true_eq, Ne, Finset.sum_eq_zero_iff, Finset.mem_univ, true_imp_iff, ite_eq_right_iff, funext_iff,
    xor, Prod.forall, one_ne_zero, imp_false, not_forall, not_exists, not_not]
  exact ⟨fun ⟨k, i, j, zero⟩ => ⟨i, j, k, zero⟩, fun ⟨i, j, k, zero⟩ => ⟨k, i, j, zero⟩⟩

/-- For every `τ > 2`, circuits of size `N ^ τ` and a program of time `N ^ τ` solve 3SUM. -/
theorem threeSum_textbook (c : ℕ) {τ : ℝ} (lt : 2 < τ) :
    ∃ A : ∀ N, (threeSum c N).Input → Law (threeSum c N).Output,
      Explicit id A (fun N => (N : ℝ) ^ τ) ∧ ∀ᶠ N in atTop, (threeSum c N).SolvedBy (A N) := by
  let _ := Scale.polynomial
  let _ := circuitsAndPrograms
  obtain ⟨input, output, A, realized, solves⟩ := threeSum_quadratic c
  exact ⟨A, realized.explicit input output lt, solves.filter_mono (le_inf le_top le_rfl)⟩

/-- The same holds for 3XOR. -/
theorem threeXor_textbook (c : ℕ) {τ : ℝ} (lt : 2 < τ) :
    ∃ A : ∀ N, (threeXor c N).Input → Law (threeXor c N).Output,
      Explicit id A (fun N => (N : ℝ) ^ τ) ∧ ∀ᶠ N in atTop, (threeXor c N).SolvedBy (A N) := by
  let _ := Scale.polynomial
  let _ := circuitsAndPrograms
  obtain ⟨input, output, A, realized, solves⟩ := threeXor_quadratic c
  exact ⟨A, realized.explicit input output lt, solves.filter_mono (le_inf le_top le_rfl)⟩

/-- Bob sends random bits, and the last of them is the key. -/
def inTheClear (N : ℕ) : Protocol (BitString (N + 1)) (BitString (N + 1)) (BitString (N + 1)) where
  alice := unif _
  bob _ := law fun s : BitString (N + 1) => (s, s (.last N))
  aliceBit view := view.2 (.last N)

/-- Nearly linear cost suffices to break it, in both models. -/
theorem inTheClear_broken {e : ℝ} (lt : 1 < e) :
    ∃ eve : ∀ N, BitString (N + 1) × BitString (N + 1) → Law Bool,
      Explicit id eve (fun N => (N : ℝ) ^ e) ∧ ∀ N, (inTheClear N).advantage (eve N) = 1 / 2 := by
  let _ := Scale.polynomial
  let _ := circuitsAndPrograms
  have := Grows.length
  have fast : Fast 1 fun N (p : BitString (N + 1) × BitString (N + 1)) => p.2 ⟨N, N.lt_succ_self⟩ := .of_local
  refine ⟨_, fast.realized.explicit .written .written lt, fun N => ?_⟩
  have right (b : Bool) : (Law.pure b).pr (· = b) = 1 := by simp [Law.pr_pure]
  simp only [Protocol.advantage, inTheClear, law, Law.ex_map, Fin.last, right, Law.ex_const]
  norm_num

/-- So it is not secure under an assumption that is known to be true. -/
theorem inTheClear_insecure (c : ℕ) {τ e : ℝ} (hard : τ < 1) (lt : 1 < e) :
    ¬ SecureUnder id (threeSum c) (fun N => (N : ℝ) ^ τ) (fun N => (inTheClear N).advantage)
      (fun N => (N : ℝ) ^ e) fun _ => 1 / 2 := by
  intro secure
  obtain ⟨eve, explicit, wins⟩ := inTheClear_broken lt
  obtain ⟨N, secure, hard, size⟩ := (secure.circuits.and ((threeSum_hard_below_one c hard).1.and explicit.2)).exists
  exact (secure hard (eve N) size).ne (wins N)

end MerklePuzzles
