import SizeDepth.Statements
import SizeDepth.Speedup.Turing
import SizeDepth.Speedup.Time
import Shared.Complexity.PolyTime.Binary.Nat

/-!
# Theorem 1.2

The computation becomes a uniform formula (`definable_output`), and an alternating machine walks down that formula
(`Definable.mem_ATIME`). What is left here is to add up the time. With `H ≈ t^(1/4)`, the large sums take `H³ log³ t` steps,
which is within the bound, and the nodes only `H` times a polylogarithm.
-/

noncomputable section

namespace SizeDepth

open Complexity

/-- The short data of the formula: the length of the input and the time bound, in binary. -/
def lengthAndTime (t : ℕ → ℕ) (x : List Bool) : Tree := enc (Binary.mk x.length, Binary.mk (t x.length))

/-- `H` times a polynomial in `log n` and `log t` is `O(n + H²)`. -/
theorem bigO_phases_mul_polylog {t : ℕ → ℕ} {f : List Bool → ℕ} (c : ℕ) (h : PBound (lengthAndTime t) f) :
    BigO (fun x => phases c (t x.length) * f x) fun x => x.length + phases c (t x.length) ^ 2 := by
  have time (n t : ℕ) : Nat.log 2 t ≤ 2 * Nat.log 2 (n + phases c t ^ 2) + 2 := by
    refine (Nat.log_mono_right ?_).trans (Nat.log_pow_le Nat.one_lt_two _ 2)
    calc t ≤ (phases c t ^ 2) ^ 2 := by have := lt_phases_pow c t; rw [Nat.add_mul] at this; rw [← Nat.pow_mul]; grind
      _ ≤ _ := Nat.pow_le_pow_left (Nat.le_add_left ..) 2
  have square : BigO (fun x => f x ^ 2) fun x => x.length + phases c (t x.length) ^ 2 :=
    bigO_of_polylog (h.pow 2) <|
      (((bigO_size_binary.comp List.length).mono_right fun _ => Nat.log_mono_right (Nat.le_add_right ..)).add
        ((bigO_size_binary.comp fun x : List Bool => t x.length).trans ⟨2, fun x => time x.length _⟩)).add (.const 1)
  refine (BigO.rfl.add square).mono_left fun x => ?_
  rcases le_total (phases c (t x.length)) (f x) with le | le <;> nlinarith

/-- **Theorem 1.2.** -/
theorem alternating_speedup : AlternatingSpeedup := by
  classical
  rintro t two T constructible L ⟨M, c, decides⟩
  let e := lengthAndTime t
  let H (x : List Bool) := phases c (t x.length)
  let d (x : List Bool) := c + (Nat.log 2 (t x.length) + 1)
  have hn : BTime e fun x => x.length := PTree.fst (PTree.self (e := e))
  have ht : BTime e fun x => t x.length := PTree.snd (PTree.self (e := e))
  have hd : PTime e d := (PTime.const c).addNat ((BTime.const 2).log ht).succ
  have hH : BTime e H := (BTime.const _).mulNat ((BTime.nthRoot (.const 4) ht).addNat (.const 1))
  have log (x) : H x ≤ 2 ^ d x := Nat.pow_add 2 c _ ▸ Nat.mul_le_mul Nat.lt_two_pow_self
    (((Nat.le_self_pow (by omega) _).trans (Nat.pow_nthRoot_le (by omega))).trans_lt
      (Nat.lt_pow_succ_log_self Nat.one_lt_two _))
  -- The game on the formula for the first bit of the output.
  obtain ⟨a, game⟩ := (definable_output (x := fun x => x) (H := H) decides (fun _ => time_lt_phases_pow ..) log hn hH hd
    (.const 0) (.const (some true))).mem_ATIME
  -- Its time has three parts: reading the input, the large sums, and working out the nodes.
  have reading : BigO (fun x : List Bool => x.length) fun x => T x.length := .of_le fun _ => Nat.le_add_right ..
  have pos (x : List Bool) : 0 < Nat.log 2 (t x.length) := Nat.log_pos Nat.one_lt_two (two _)
  have sums : BigO (fun x => H x ^ 3 * (d x + 1) ^ 3) fun x => T x.length := by
    have digits : BigO (fun x => d x + 1) fun x => Nat.log 2 (t x.length) :=
      ((BigO.const c).add (BigO.rfl.add (.const 1))).add (.const 1)
    refine (bigO_mul .rfl ((bigO_pow digits pos 3).mono_right fun x => Nat.pow_le_pow_right (pos x) (Nat.le_succ 3))
      (fun _ => Nat.pow_pos (phases_pos ..)) fun x => Nat.pow_pos (pos x)).trans ?_
    refine (bigO_phases_cube c (F := fun x : List Bool => Real.logb 2 (t x.length) ^ 4)
      (fun _ => Nat.two_pos.trans_le (two _)) fun x => ?_).mono_right fun _ => Nat.le_add_left ..
    push_cast
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Real.natLog_two_le_logb _) 4
  have nodes : BigO (fun x => (e x).size ^ a * (H x * (d x + 1) ^ 2 + 1)) fun x => T x.length := by
    refine ((bigO_phases_mul_polylog c ((PBound.size.pow a).mul ((hd.succ.pbound.pow 2).add (.const 1)))).trans
      (reading.add (sums.mono_left fun x => ?_))).mono_left fun x => ?_
    · exact (Nat.pow_le_pow_right (phases_pos ..) (Nat.le_succ 2)).trans (Nat.le_mul_of_pos_right _ (by positivity))
    · rw [Nat.mul_left_comm, Nat.mul_add (phases ..)]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_pos (phases_pos ..) Nat.one_pos) _)
  exact game L (fun x => x) T (fun _ => rfl) (by simp)
    (.node (InTime.length.mono reading) (constructible.inTime_length fun _ => Nat.le_add_right ..))
    ((reading.add nodes).add sums)

end SizeDepth
