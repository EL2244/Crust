import RigidMatrices.Statements
import RigidMatrices.Decomposition.Rigidity
import RigidMatrices.Valiant.DepthReduction
import Shared.LinearAlgebra.Logb

/-!
# The lower bound for linear circuits

Cut a few wires so that the circuit becomes shallow. What flowed through the cut wires has low rank. What avoided them
is sparse, because in a shallow circuit each output sees few inputs.
-/

noncomputable section

namespace RigidMatrices

open Finset Filter Matrix Real

variable {F : Type} [Field F] {n : ℕ} {C : LinearCircuit F n} {M : Square n F}

/-- If the circuit has depth `d` without the wires in `cut`, then `2 ^ d` changes in each row bring the rank down to the
number of these wires. -/
theorem LinearCircuit.Computes.exists_low_rank (computes : C.Computes M) (cut : Finset (Fin C.gates × Fin 2))
    (level : Fin n ⊕ Fin C.gates → ℕ) {d : ℕ} (shallow : ∀ v, level v ≤ d)
    (rises : ∀ w ∉ cut, level (C.source w.1 w.2) < level (.inr w.1)) :
    ∃ L : Square n F, L.rank ≤ #cut ∧ changes M L ≤ n * 2 ^ d := by
  classical
  choose values gates outputs using fun i => computes (Pi.single i 1)
  -- The linear form that a node computes.
  let form (v : Fin n ⊕ Fin C.gates) (i : Fin n) : F := Sum.elim (Pi.single i 1) (values i) v
  have split (k : ℕ) : ∀ v, level v ≤ k → ∃ (through : cut → F) (seen : Finset (Fin n)), #seen ≤ 2 ^ k ∧
      ∀ i ∉ seen, form v i = ∑ w : cut, through w * form (C.source w.1.1 w.1.2) i := by
    induction k using Nat.strong_induction_on with | _ k ih
    rintro (i | g) low
    · exact ⟨0, {i}, by simpa using Nat.one_le_two_pow, fun i' ne => by simp_all [form]⟩
    have wire (j : Fin 2) : ∃ (through : cut → F) (seen : Finset (Fin n)), 2 * #seen ≤ 2 ^ k ∧
        ∀ i ∉ seen, form (C.source g j) i = ∑ w : cut, through w * form (C.source w.1.1 w.1.2) i := by
      by_cases h : (g, j) ∈ cut
      · exact ⟨fun w => if w = ⟨_, h⟩ then 1 else 0, ∅, by simp, fun i _ => by simp⟩
      · have lower : level (C.source g j) < k := (rises _ h).trans_le low
        obtain ⟨through, seen, few, e⟩ := ih _ lower _ le_rfl
        exact ⟨through, seen, by have := Nat.pow_le_pow_right Nat.two_pos lower; omega, e⟩
    choose through seen few e using wire
    refine ⟨fun w => ∑ j, C.coefficient g j * through j w, seen 0 ∪ seen 1, ?_, fun i unseen => ?_⟩
    · have := card_union_le (seen 0) (seen 1)
      have := few 0
      have := few 1
      omega
    · rw [mem_union, not_or] at unseen
      rw [show form (.inr g) i = ∑ j, C.coefficient g j * form (C.source g j) i from gates i g]
      simp only [Fin.sum_univ_two, e 0 i unseen.1, e 1 i unseen.2, add_mul, sum_add_distrib, Finset.mul_sum, mul_assoc]
  choose through seen few e using fun u => split d (C.output u) (shallow _)
  refine ⟨of through * of fun w : cut => form (C.source w.1.1 w.1.2), ?_, ?_⟩
  · exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans (by simp))
  · rw [changes_eq_sum]
    refine (sum_le_sum fun u _ => (card_le_card fun i changed => ?_).trans (few u)).trans (by simp)
    by_contra unseen
    have entry : form (C.output u) i = M u i := by simpa [form] using congrFun (outputs i) u
    exact (mem_filter.1 changed).2 (entry.symm.trans (e u i unseen))

/-- A circuit of depth `D ≥ B ^ j` computes a matrix that is not rigid at rank `size / j`. -/
theorem LinearCircuit.Computes.size_gt (computes : C.Computes M) {B D j : ℕ} (depth : C.DepthAtMost D) (base : 0 < B)
    (digits : 0 < j) (deep : B ^ j ≤ D) {r : ℝ} (rigid : Rigid M r (n * 2 ^ (2 * D / B))) : j * r < C.size := by
  obtain ⟨level, rises, shallow⟩ := depth
  obtain ⟨cut, relabel, few, lower, stillRises⟩ := depth_reduction (Wire := Fin C.gates × Fin 2)
    (fun w => level (C.source w.1 w.2)) (fun w => level (.inr w.1)) (fun w => rises w.1 w.2) base digits deep
  obtain ⟨L, rank, close⟩ := computes.exists_low_rank cut (relabel ∘ level)
    (fun v => lower _ (by exact_mod_cast shallow v)) stillRises
  have many : r < #cut := lt_of_not_ge fun le =>
    (rigid L (le_trans (by exact_mod_cast rank) le)).not_ge (by exact_mod_cast close)
  have : j * #cut ≤ C.size := by simpa [LinearCircuit.size, mul_comm] using few
  exact (mul_lt_mul_of_pos_left many (by positivity)).trans_le (by exact_mod_cast this)

/-- **Valiant's argument.** -/
theorem valiants_argument : ValiantsArgument := by
  intro F _ M r a ha rigid c
  -- The depth is at most `D = c' ⌊log n⌋`, and the base `B = 2 ^ i` is so large that `2 ^ (2 D / B) ≤ n ^ (a - 1)`.
  obtain ⟨c', hc⟩ := exists_nat_ge (max (2 * c) 1)
  obtain ⟨i, hi⟩ := exists_nat_gt (2 * c' / (a - 1))
  have gap : 0 < a - 1 := by linarith
  have c_pos : 1 ≤ c' := by exact_mod_cast le_of_max_le_right hc
  have i_pos : (0 : ℝ) < i := lt_of_le_of_lt (by positivity) hi
  have base : 1 < 2 ^ i := Nat.one_lt_two_pow (by exact_mod_cast i_pos.ne')
  refine ⟨1 / (2 * i), by positivity, ?_⟩
  filter_upwards [rigid, eventually_ge_atTop (2 ^ 2 ^ i)] with n rigid large C computes depth
  set D := c' * Nat.log 2 n with hD
  set j := Nat.log (2 ^ i) D
  have n_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.two_pow_pos _).trans_le large
  have log_large : 2 ^ i ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by omega) large
  have log_le : Nat.log 2 n ≤ D := Nat.le_mul_of_pos_left _ c_pos
  have digits : 0 < j := Nat.log_pos base (by omega)
  have one_le : (1 : ℝ) ≤ Nat.log 2 n := by exact_mod_cast (by omega : 1 ≤ Nat.log 2 n)
  have below := natLog_two_le_logb n
  have above := logb_lt_natLog_two_add_one n
  have depth' : C.DepthAtMost D := depth.imp fun _ h => ⟨h.1, fun v => (h.2 v).trans (by
    rw [hD, Nat.cast_mul]
    nlinarith [le_of_max_le_left hc, le_of_max_le_right hc])⟩
  have sparse : (n : ℝ) * 2 ^ (2 * D / 2 ^ i) ≤ (n : ℝ) ^ a := by
    have : ((2 * D / 2 ^ i : ℕ) : ℝ) ≤ logb 2 n * (a - 1) := by
      have : 2 * (c' : ℝ) ≤ (2 ^ i : ℕ) * (a - 1) :=
        (div_le_iff₀ gap).1 (hi.le.trans (by exact_mod_cast Nat.lt_two_pow_self.le))
      refine Nat.cast_div_le.trans ((div_le_iff₀ (by positivity)).2 ?_)
      rw [hD, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      linarith [mul_le_mul this below (by positivity) (by positivity)]
    calc (n : ℝ) * 2 ^ (2 * D / 2 ^ i) ≤ n * (2 : ℝ) ^ (logb 2 n * (a - 1)) := by
          rw [← rpow_natCast]
          exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le one_le_two this) n_pos.le
      _ = (n : ℝ) ^ a := by
          rw [rpow_mul zero_le_two, two_rpow_logb n_pos, rpow_sub_one n_pos.ne']
          field_simp
  have size := computes.size_gt depth' (Nat.two_pow_pos i) digits (Nat.pow_log_le_self _ (by omega))
    (rigid.mono le_rfl sparse)
  -- There are `j = Ω(log log n)` digits.
  have many : logb 2 (logb 2 n) ≤ (2 * i * j : ℕ) := by
    refine (logb_le_iff_le_pow one_lt_two (by linarith)).2 (above.le.trans ?_)
    have : D < (2 ^ i) ^ (2 * j) :=
      (Nat.lt_pow_succ_log_self base D).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
    rw [← pow_mul, show i * (2 * j) = 2 * i * j by ring] at this
    exact_mod_cast log_le.trans_lt this
  have nonneg : 0 ≤ logb 2 (logb 2 n) := logb_nonneg one_lt_two (by linarith)
  push_cast at many
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  rcases le_total (r n) 0 with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg h nonneg).trans (by positivity)
  · linarith [mul_le_mul_of_nonneg_left many h, mul_le_mul_of_nonneg_left size.le i_pos.le]

end RigidMatrices
