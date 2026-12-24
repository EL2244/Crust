import LogDepthKeys.Programs.Paths
import LogDepthKeys.Circuits.Computes

/-!
# Programs can be evaluated in depth `log²`

Put a loop on the first node of a program. Then its value is an entry of every large power of the matrix of its labels,
and repeated squaring computes such a power.
-/

noncomputable section

namespace LogDepthKeys

open Complexity Finset

section
variable {X : Type} {S : Set (X → F2)} {N k : ℕ} {label : ℕ → ℕ → X → F2} {node : ℕ → X → F2}

/-- The matrix of the labels, with a loop on the node 0. -/
def adjacency (label : ℕ → ℕ → X → F2) (N : ℕ) (x : X) : Matrix (Fin (N + 1)) (Fin (N + 1)) F2 :=
  .of fun i j => if i.val < j.val then label i j x else if i = 0 then 1 else 0

/-- A walk of `t` steps waits at the first node and then follows a path. -/
theorem IsPathSum.adjacency_pow (h : IsPathSum label N node) (x : X) {t : ℕ} (j : Fin (N + 1)) (hj : j.val ≤ t) :
    (adjacency label N x ^ t) 0 j = node j x := by
  induction t generalizing j with
  | zero =>
    obtain rfl : j = 0 := Fin.ext (Nat.le_zero.1 hj)
    simp [h.zero]
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply]
    generalize adjacency label N x ^ t = P at ih
    obtain ⟨_ | j, lt⟩ := j
    · simpa [adjacency] using ih 0 t.zero_le
    · refine (sum_congr rfl fun i _ => ?_).trans (h.sum_fin (j := j) (m := N + 1) (by omega) (by omega) x)
      simp only [adjacency, Matrix.of_apply, Nat.lt_succ_iff]
      by_cases hi : i.val ≤ j
      · rw [ite_eq_left hi, ite_eq_left hi, ih i (hi.trans (Nat.le_of_succ_le_succ hj))]
      · rw [ite_eq_right hi, ite_eq_right hi, ite_eq_right fun h => hi (by simp [h]), mul_zero]

/-- Each squaring of a matrix with `2 ^ k` rows takes depth `k + 1`. -/
theorem circ_pow_two_pow {ι : Type} [Fintype ι] [DecidableEq ι] (hι : Fintype.card ι ≤ 2 ^ k) {B : X → Matrix ι ι F2}
    (hB : ∀ i j, HasDepth S 0 fun x => B x i j) (t : ℕ) :
    Circ S ((t + 1) * 2 ^ (3 * k + 1)) (t * (k + 1)) (bitsOf fun x (p : ι × ι) => (B x ^ 2 ^ t) p.1 p.2) := by
  have entries {S d} {A : X → Matrix ι ι F2} (hd : d ≤ k + 1) (h : ∀ i j, HasDepth S d fun x => A x i j) :
      Circ S (2 ^ (3 * k + 1)) d (bitsOf fun x (p : ι × ι) => A x p.1 p.2) := by
    refine (Computes.range fun p : ι × ι => (h p.1 p.2).circ).mono ?_ le_rfl
    calc _ ≤ 2 ^ k * 2 ^ k * 2 ^ (k + 1) := by
          rw [Fintype.card_prod]
          exact Nat.mul_le_mul (Nat.mul_le_mul hι hι) (Nat.pow_le_pow_right two_pos hd)
      _ = _ := by ring
  induction t with
  | zero => simpa using entries (by omega) hB
  | succ t ih =>
    rw [Nat.succ_mul (t + 1), Nat.succ_mul t (k + 1)]
    refine (entries (A := fun x => B x ^ 2 ^ (t + 1)) le_rfl fun i j => ?_).comp ih
    have entry (i j) := HasDepth.bit (d := 0) (fun x (p : ι × ι) => (B x ^ 2 ^ t) p.1 p.2) (i, j)
    exact ((HasDepth.sum_univ hι fun l => (entry i l).mul (entry l j)).mono (by omega)).congr fun x => by
      rw [Nat.two_pow_succ, pow_add, Matrix.mul_apply]

end

/-- A program of size `2 ^ n` is evaluated in size `2 ^ O(n)` and depth `O(n²)`. -/
theorem HasProgram.circ {X : Type} {S : Set (X → F2)} {n : ℕ} {f : X → F2} (h : HasProgram S (2 ^ n) f) (hn : 1 ≤ n) :
    Circ S (2 ^ (20 * n)) (20 * n ^ 2) {f} := by
  obtain ⟨label, node, labels, paths, rfl⟩ := h.exists_paths
  have two : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right two_pos hn
  have power := circ_pow_two_pow (S := S) (k := n + 1) (B := adjacency label (2 ^ n + 1))
    (by rw [Fintype.card_fin]; omega) (fun i j => by
      by_cases hij : i.val < j.val
      · exact (labels i j).congr fun _ => ite_eq_left hij
      · exact (HasDepth.const _).congr fun _ => ite_eq_right hij) (n + 1)
  refine (power.mono ?_ (by nlinarith only [hn])).mono_outputs (Set.singleton_subset_iff.2 ⟨(0, Fin.last _), ?_⟩)
  · calc _ ≤ 2 ^ (n + 1) * 2 ^ (3 * (n + 1) + 1) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
  · exact funext fun x => paths.adjacency_pow x (Fin.last _) (by rw [Fin.val_last]; omega)

end LogDepthKeys
