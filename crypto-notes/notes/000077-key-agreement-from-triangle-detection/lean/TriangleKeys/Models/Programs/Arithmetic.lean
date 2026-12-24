import TriangleKeys.Cost.Known
import Shared.Complexity.WordRAM.Fast.Turing

/-!
# Easy operations take a program time `Õ(1)`

The program writes a word out in binary, simulates the Turing machine on the digits, and reads the result back into a word.
`Fast T f` is the shared library's claim that one program computes `f` in time `Õ(T + 1)`.
-/

namespace TriangleKeys.Models.Programs
open Complexity WordRAM Shared

/-- The code of a number in `Binary ℕ`: its binary digits, lowest first, with one digit for 0. -/
def digits (k : ℕ) : List Bool := (List.range (k.log2 + 1)).map k.testBit

theorem length_digits (k : ℕ) : (digits k).length = k.log2 + 1 := by simp [digits]

/-- Horner's rule. -/
theorem foldl_digits (k : ℕ) : (digits k).reverse.foldl (flip Nat.bit) 0 = k := by
  have horner (w : ℕ) : ((List.range w).map k.testBit).reverse.foldl (flip Nat.bit) (k / 2 ^ w) = k := by
    induction w with
    | zero => simp
    | succ w ih =>
      have step : flip Nat.bit (k / 2 ^ (w + 1)) (k.testBit w) = k / 2 ^ w := by
        rw [flip, Nat.bit_val, Nat.toNat_testBit, pow_succ, ← Nat.div_div_eq_div_mul, Nat.div_add_mod]
      rw [List.range_succ, List.map_append, List.map_singleton, List.reverse_concat, List.foldl_cons, step, ih]
  simpa only [digits, Nat.div_eq_of_lt Nat.lt_log2_self] using horner (k.log2 + 1)

/-- Its intermediate results are at most the final one. -/
theorem le_foldl_bit (l : List Bool) (k : ℕ) : k ≤ l.foldl (flip Nat.bit) k := by
  induction l generalizing k with
  | nil => exact le_rfl
  | cons b l ih => exact le_trans (by rw [Nat.bit_val]; omega) (ih (Nat.bit b k))

section
variable {α : Type} [Stored α] {T v bound : α → ℕ}

theorem fast_digits (h : Fast T v) (time : ∀ a, (v a).log2 + 1 ≤ T a) : Fast T fun a => digits (v a) := by
  have alone : Fast (fun k : ℕ => k.log2 + 1) fun k => (List.range (k.log2 + 1)).map fun i => k.testBit i :=
    .map (.range (by fast) fun _ => le_rfl) (by fast) (by simp)
  exact alone.comp h time

theorem fast_of_digits (h : Fast T fun a => digits (v a)) (time : ∀ a, (v a).log2 + 1 ≤ T a) (computed : Fast T bound)
    (le : ∀ a, v a ≤ bound a) : Fast T v := by
  have short (a : α) : (digits (v a)).length ≤ T a := (length_digits _).trans_le (time a)
  refine ((h.reverse short).foldl (fun _ => flip Nat.bit) (fun _ _ => 0) (.const 0) (computed.small_one ?_)
    (by simp only [flip, Nat.bit_val]; fast) (Within.self.mono (by simpa using short))).congr fun a => (foldl_digits _).symm
  rintro a B - - fits _ ⟨start, ⟨rest, whole⟩, rfl⟩
  refine le_trans ?_ ((le a).trans fits)
  rw [← foldl_digits (v a), ← whole, List.foldl_append]
  exact le_foldl_bit ..

end

theorem within_polylog {T : ℕ → ℕ} (h : PolylogBounded T) : Within (fun _ => 0) T := by
  obtain ⟨c, le⟩ := polylogBounded_iff_le_pow.1 h
  refine .mono ?_ le
  clear le
  induction c with
  | zero => exact .of_le fun _ => le_rfl
  | succ c ih =>
    refine ((ih.log_mul .self).add ih).mono fun k => le_of_eq ?_
    rw [Nat.log2_eq_log_two]
    ring

/-- Polynomial time on a Turing machine, in the number of digits, is time `Õ(1)` for a program. -/
theorem fast_unary {G : ℕ → ℕ} (time : BTime enc fun k : Binary ℕ => G k.val) (short : PolyBounded G) :
    Fast (fun _ : ℕ => 0) G := by
  obtain ⟨M, c, runs⟩ := PTime.exists_machine (x := fun k : Binary ℕ => digits k.val) (y := fun k => digits (G k.val)) time
  obtain ⟨d, le⟩ := polyBounded_iff_le_pow.1 short
  have runs (k : ℕ) : M.Outputs (digits k) (digits (G k)) ((k.log2 + 3) ^ c) := by simpa only [length_digits] using runs ⟨k⟩
  have result : Fast (fun k : ℕ => k.log2 + 1 + (k.log2 + 3) ^ c) fun k => digits (G k) :=
    .turing (fast_digits .self fun _ => Nat.le_add_right ..) ((Fast.self.log2.addNat (.const 3)).powConst c)
      (fun k => (length_digits k).trans_le (Nat.le_add_right ..)) (fun _ => Nat.le_add_left ..) runs
  refine (fast_of_digits result (fun k => ?_) ((Fast.self.addNat (.const 2)).powConst d) le).within
    (within_polylog (by fun_prop))
  exact (length_digits _).ge.trans ((runs k).length_le.trans (Nat.le_add_left ..))

variable {α : Type} [Stored α] {T u v : α → ℕ}

theorem fast_param {N : ℕ → ℕ} {a : ℝ} (param : Param N a) (h : Fast T u) : Fast T fun s => N (u s) :=
  (fast_unary param.time param.polyBounded).comp h fun _ => Nat.zero_le _

/-- The two arguments are packed into one. -/
theorem fast_easy {g : ℕ → ℕ → ℕ} (easy : Easy g) (first : Fast T u) (second : Fast T v) :
    Fast T fun s => g (u s) (v s) := by
  obtain ⟨c, le⟩ := easy.short
  have halves : PTime enc fun k : Binary ℕ => (Binary.mk k.val.unpair.1, Binary.mk k.val.unpair.2) :=
    (PTime.pair Easy.unpair_fst.time Easy.unpair_snd.time).pull (fun k : Binary ℕ => (k, k)) (PTree.self.node .self)
  have short : PolyBounded fun k => g k.unpair.1 k.unpair.2 := polyBounded_iff_le_pow.2
    ⟨c, fun k => (le ..).trans (by grw [k.unpair_add_le])⟩
  have packed : Fast T fun s => Nat.pair (u s) (v s) := by unfold Nat.pair; fast
  exact ((fast_unary (G := fun k => g k.unpair.1 k.unpair.2) (PTime.pull easy.time _ halves) short).comp packed
    fun _ => Nat.zero_le _).congr (by simp)

end TriangleKeys.Models.Programs
