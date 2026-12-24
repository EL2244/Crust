import Foundations.Program.Closure
import Foundations.Extra

/-! # Branching programs by repeated squaring

The argument of Lemma 12.7(c). With a loop added at the last node, one entry of every high power of the matrix of edge
labels is the path sum. So a branching program of size at most 2^d is evaluated by squaring a matrix d times
(`exists_squaring`), which takes only d layers of multiplications. -/

open scoped Classical

noncomputable section

namespace Pke.Keys

/-- The matrix with the labels above the diagonal, and a loop added at the last node. -/
def withLoop {R : Type} [CommSemiring R] {B : ℕ} (A : Fin (B + 1) → Fin (B + 1) → R) :
    Matrix (Fin (B + 1)) (Fin (B + 1)) R :=
  fun u v => if u < v then A u v else if u = Fin.last B ∧ v = Fin.last B then 1 else 0

/-- A walk of n ≥ B steps from the first node to the last is an increasing path followed by loops, so the corner of the
n-th power is the path sum. -/
theorem withLoop_pow {R : Type} [CommSemiring R] {B n : ℕ} (A : Fin (B + 1) → Fin (B + 1) → R) (h : B ≤ n) :
    (withLoop A ^ n) 0 (Fin.last B) = pathSum A := by
  -- From the last node there is only the loop, and from any other node a walk moves up.
  have last (k : ℕ) : (withLoop A ^ k) (Fin.last B) (Fin.last B) = 1 := by
    induction k with
    | zero => simp
    | succ k ih => simp [pow_succ', Matrix.mul_apply, withLoop, (Fin.le_last _).not_gt, ih]
  have step (k u) (hu : u ≠ Fin.last B) : (withLoop A ^ (k + 1)) u (Fin.last B) =
      ∑ v ∈ Finset.Ioi u, A u v * (withLoop A ^ k) v (Fin.last B) := by
    simp [pow_succ', Matrix.mul_apply, withLoop, hu, ← Finset.filter_lt_eq_Ioi, Finset.sum_filter]
  -- So the sum over the walks from u to the last node stops changing after B − u steps.
  have stable (k : ℕ) (u : Fin (B + 1)) (hu : B ≤ u + k) :
      (withLoop A ^ (k + 1)) u (Fin.last B) = (withLoop A ^ k) u (Fin.last B) := by
    induction k generalizing u with
    | zero => rw [Fin.last_le_iff.1 (show Fin.last B ≤ u from hu), last, last]
    | succ k ih =>
      by_cases top : u = Fin.last B
      · rw [top, last, last]
      · rw [step _ u top, step _ u top]
        exact Finset.sum_congr rfl fun v hv => by rw [ih v (by have := Fin.lt_def.1 (Finset.mem_Ioi.1 hv); omega)]
  -- These sums satisfy the backward recursion for the path sum.
  exact (pathSum_eq_of_backward A (fun u => (withLoop A ^ n) u (Fin.last B)) (last n) fun u hu =>
    (stable n u (by omega)).symm.trans (step n u hu)).symm

/-- If a function has a program of size at most `2 ^ d`, it is an entry of the matrix obtained by squaring an
affine matrix `d` times. -/
theorem exists_squaring {α : Type} [Bits α] {f : α → F2} {B d : ℕ} (h : HasProg f B) (hd : B ≤ 2 ^ d) :
    ∃ a : ℕ → Fin (B + 1) → Fin (B + 1) → α → F2, (∀ u v, IsAffine (a 0 u v)) ∧
      (∀ i u v x, a (i + 1) u v x = ∑ t, a i u t x * a i t v x) ∧ ∀ x, f x = a d 0 (Fin.last B) x := by
  obtain ⟨A, hA, e⟩ := hasProg_iff_pathSum.1 h
  refine ⟨fun i u v x => (withLoop (fun u v => A u v x) ^ 2 ^ i) u v, fun u v => ?_,
    fun i u v x => by simp only [pow_succ 2, pow_mul, sq, Matrix.mul_apply],
    fun x => (e x).trans (withLoop_pow _ hd).symm⟩
  simp only [pow_zero, pow_one, withLoop]
  split_ifs
  exacts [hA u v, .const _, .const _]

end Pke.Keys
