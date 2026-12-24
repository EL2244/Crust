import TriangleKeys.Cost.Known
import TriangleKeys.Models.Circuits.Size
import Shared.Complexity.DataMovement.Segments

/-!
# Circuits for operations on words

A *word* is a number with `O(log n)` binary digits: `bin w k` is the word of `k`, and `num` reads it back. An easy
operation on two words takes `Õ(1)` gates. Many reads at computed addresses take `Õ(1)` gates each, when a sorting network
brings the addresses together with the bits that they point to (Section 7).
-/

namespace TriangleKeys.Models.Circuits
open Complexity Shared
set_option synthInstance.maxSize 1024

/-- A word length that is `O(log n)` and can be computed. -/
structure Logarithmic (w : ℕ → ℕ) : Prop where
  time : PTime enc w
  short : PolyBounded fun n => 2 ^ w n

variable {a : ℝ} {w B L N : ℕ → ℕ}

theorem Logarithmic.polylog (h : Logarithmic w) : PolylogBounded w :=
  (PolylogBounded.log h.short.quasiPolyBounded 2).mono fun _ => (Nat.log_pow one_lt_two _).ge

/-- Polynomially bounded numbers fit into words. -/
theorem exists_logarithmic (h : PolyBounded B) : ∃ w, Logarithmic w ∧ ∀ n, B n < 2 ^ w n := by
  obtain ⟨c, le⟩ := polyBounded_iff_le_pow.1 h
  have bound : PolyBounded fun n => 2 * ((n + 2) ^ c + 1) := by fun_prop
  refine ⟨fun n => Nat.clog 2 ((n + 2) ^ c + 1), ⟨?_, ?_⟩, fun n => ?_⟩
  · exact (PTime.const 2).clog ((PTime.self.addNat (.const 2)).powConst c).succ
  · exact bound.mono fun _ => (Nat.pow_clog_lt_mul one_lt_two (Nat.succ_pos _)).le
  · exact (Nat.lt_succ_of_le (le n)).trans_le (Nat.le_pow_clog one_lt_two _)

/-- A machine that takes polynomial time on two words becomes a circuit whose size is polynomial in the word length. -/
theorem word_op {g : ℕ → ℕ → ℕ} (easy : Easy g) (words : Logarithmic w) :
    HasCircuits enc 0 fun n (p : Str (w n) × Str (w n)) => bin (w n) (g (num p.1) (num p.2)) := by
  have numbers : PTime (ext enc fun w : ℕ => Str w × Str w) fun p => (Binary.mk (num p.2.1), Binary.mk (num p.2.2)) := by
    unfold num
    polytime
  have result : BTime (ext enc fun w : ℕ => Str w × Str w) fun p => g (num p.2.1) (num p.2.2) := easy.time.pull _ numbers
  have time : PTime (ext enc fun w : ℕ => Str w × Str w) fun p => bin p.1 (g (num p.2.1) (num p.2.2)) := by
    unfold bin binDigit
    polytime
  obtain ⟨s, bound, circuits⟩ := PTime.uCirc (f := fun (w : ℕ) (p : Str w × Str w) => bin w (g (num p.1) (num p.2))) time
    ((PSpace.cube .self).prod (.cube .self)) (.cube .self)
  obtain ⟨c, -, le⟩ := bound.exists_le_poly (t := fun w => w) 0
  exact ⟨_, SoftO.of_polylog (PolyBounded.comp_polylog ⟨c, le⟩ words.polylog), circuits.pull w words.time⟩

/-- A chain of adders. -/
theorem word_sum (count : Param N a) (words : Logarithmic w) :
    HasCircuits enc a fun n (z : Fin (N n) → Str (w n)) => bin (w n) (∑ j, num (z j)) := by
  have time := words.time
  refine ((((word_op .add words).chain (ptime_of_param count) (.of_param count) (PSpace.cube time).idx).inputs
    (fun n (z : Fin (N n) → Str (w n)) => (bin (w n) 0, z)) (by ptime)).mono (add_zero a).le).congr fun n z => ?_
  have running (l : List (Fin (N n))) (k : ℕ) : bin (w n) (k + (l.map fun j => num (z j)).sum) =
      l.foldl (fun y j => bin (w n) (num y + num (z j))) (bin (w n) k) := by
    induction l generalizing k with
    | nil => rfl
    | cons j l ih =>
      rw [List.foldl_cons, num_bin_eq_mod, ← bin_mod _ (k % _ + _), Nat.mod_add_mod, bin_mod, ← ih, List.map_cons,
        List.sum_cons, add_assoc]
  rw [Fin.sum_univ_def, ← running, zero_add]

/-- The bit at an address, or 0 beyond the end. -/
def memory {L : ℕ} (x : Str L) (k : ℕ) : F2 := (List.ofFn x).getD k 0

/-- A read is a search among the records that pair each address with its bit. -/
theorem search_addresses {L w : ℕ} (fits : L ≤ 2 ^ w) (x : Str L) (address : Str w) :
    Record.search (fun j : Fin L => (bin w j.val, fun _ : Unit => x j)) address () = memory x (num address) := by
  have same (j : Fin L) : bin w j.val = address ↔ j.val = num address :=
    ⟨fun eq => by rw [← eq, num_bin (j.2.trans_le fits)], fun eq => by rw [eq, bin_num]⟩
  have found : (∃ j : Fin L, bin w j.val = address ∧ x j = 1) ↔ memory x (num address) = 1 := by
    simp only [same, memory, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    split_ifs with inside
    · exact ⟨fun ⟨j, eq, one⟩ => by simpa [← eq] using one, fun one => ⟨⟨_, inside⟩, rfl, one⟩⟩
    · exact iff_of_false (fun ⟨j, eq, _⟩ => inside (eq ▸ j.2)) zero_ne_one
  simp only [Record.search, found, ← F2.eq_ite]

theorem binDigit_val (b : F2) (t : ℕ) : binDigit b.val t = if t = 0 then b else 0 := by
  rcases t with _ | t
  · revert b; decide
  · simp [binDigit, Nat.testBit_succ, Nat.div_eq_of_lt b.val_lt]

/-- A batch of `N` reads in a table of `L` bits takes `Õ(L + N)` gates. -/
theorem word_reads (input : Param L a) (count : Param N a) (words : Logarithmic w) (fits : ∀ n, L n + N n ≤ 2 ^ w n) :
    HasCircuits enc a fun n (p : Str (L n) × (Fin (N n) → Str (w n))) i => bin (w n) (memory p.1 (num (p.2 i))).val := by
  have time := words.time
  have search := UCircO.search_by_network (ptime_of_param input) (ptime_of_param count) time.succ time (.const Unit)
    ((Cryptography.pbound_of_polyBounded words.short).mul (.const 2))
    (fun n => (fits n).trans (Nat.pow_le_pow_right two_pos (Nat.le_succ _))) fun _ => Nat.lt_succ_self _
  have records := search.inputs
    (fun n (p : Str (L n) × (Fin (N n) → Str (w n))) => (fun j => (bin (w n) j.val, fun _ => p.1 j), p.2)) (by ptime)
  obtain ⟨C, circuits⟩ := records.outputs
    (fun n (y : Fin (N n) → Unit → F2) i (t : Fin (w n)) => if t.val = 0 then y i () else 0) (by ptime)
  have one := Grows.const 1 input.nonneg
  have depth := words.polylog.succ
  have size := (Grows.const C le_rfl).mul ((((((Grows.of_param input).add (.of_param count)).add one).mul_polylog
    (depth.pow 2)).mul_polylog (depth.add (.const (Fintype.card Unit)))).add one)
  refine ⟨_, size.mono (zero_add a).le, circuits.congr fun n p => funext₂ fun i t => ?_⟩
  simp only [search_addresses (le_of_add_le_left (fits n))]
  exact binDigit_val ..

end TriangleKeys.Models.Circuits
