import TriangleKeys.Models.Circuits.Words

/-!
# A circuit evaluates a formula at many arguments

The circuit goes through the formula once, with an array that has a word for each argument. Inside a sum the array is longer,
with a word for each argument and each term. All the reads at one place in the formula are made together, by sorting.
-/

namespace TriangleKeys.Models.Circuits
open Complexity Shared Finset
set_option synthInstance.maxSize 1024

variable {a b c d : ℝ} {B L M N : ℕ → ℕ}

/-- The numbers `v n x i` with `i < N n` are polynomially bounded, and explicit circuits of size `Õ(n ^ a)` compute them
from `x` whenever the words are long enough. -/
def Numbers (a : ℝ) (N : ℕ → ℕ) (v : ∀ n, Str (L n) → ℕ → ℕ) : Prop :=
  ∃ B, PolyBounded B ∧ (∀ n x, ∀ i < N n, v n x i ≤ B n) ∧
    ∀ w, Logarithmic w → (∀ n, B n < 2 ^ w n) → HasCircuits enc a fun n x (i : Fin (N n)) => bin (w n) (v n x i)

/-- The place of the entry `(i, j)` in an array that holds `N` rows of `M` entries. -/
theorem place_lt {M N i j : ℕ} (row : i < N) (column : j < M) : i * M + j < N * M :=
  mul_comm M i ▸ Nat.mul_add_lt_mul_of_lt_of_lt row column

namespace Numbers
variable {u v : ∀ n, Str (L n) → ℕ → ℕ}

theorem congr (h : Numbers a N u) (eq : ∀ n x i, v n x i = u n x i) : Numbers a N v := (funext₃ eq : v = u) ▸ h

/-- Numbers that do not depend on the input are wired in. -/
theorem fixed (v : ℕ → ℕ → ℕ) (nonneg : 0 ≤ a) (time : PTime (ext enc fun n => Fin (N n)) fun p => v p.1 p.2)
    (small : PolyBounded B) (le : ∀ n, ∀ i < N n, v n i ≤ B n) : Numbers a N fun n (_ : Str (L n)) => v n :=
  ⟨B, small, fun n _ => le n, fun _ words _ =>
    .wiring nonneg (.lam (.fixed (PSpace.cube words.time.weaken).read (.bin words.time.weaken time)))⟩

theorem op {g : ℕ → ℕ → ℕ} (easy : Easy g) (count : Param N a) (hu : Numbers a N u) (hv : Numbers a N v) :
    Numbers a N fun n x i => g (u n x i) (v n x i) := by
  obtain ⟨B, small, le, first⟩ := hu
  obtain ⟨B', small', le', second⟩ := hv
  obtain ⟨c, short⟩ := easy.short
  refine ⟨fun n => (B n + B' n + 2) ^ c + (B n + B' n), by fun_prop, fun n x i lt => ?_, fun w words fits => ?_⟩
  · exact le_add_right ((short ..).trans (Nat.pow_le_pow_left (by have := le n x i lt; have := le' n x i lt; omega) c))
  have fit (n : ℕ) : B n < 2 ^ w n := (le_add_left (Nat.le_add_right ..)).trans_lt (fits n)
  have fit' (n : ℕ) : B' n < 2 ^ w n := (le_add_left (Nat.le_add_left ..)).trans_lt (fits n)
  have operands := ((first w words fit).pair (second w words fit')).outputs
    (fun n (p : (Fin (N n) → Str (w n)) × (Fin (N n) → Str (w n))) i => (p.1 i, p.2 i)) (by ptime)
  refine ((((word_op easy words).each (ptime_of_param count) (.of_param count)).mono (add_zero a).le).comp operands).congr
    fun n x => funext fun i => ?_
  simp only [num_bin ((le n x i i.2).trans_lt (fit n)), num_bin ((le' n x i i.2).trans_lt (fit' n))]

theorem read (input : Param L a) (count : Param N a) (h : Numbers a N u) :
    Numbers a N fun n x i => (memory x (u n x i)).val := by
  obtain ⟨B, small, le, addresses⟩ := h
  refine ⟨fun n => L n + N n + B n + 1, ((input.polyBounded.add count.polyBounded).add small).add (.const 1),
    fun _ _ _ _ => le_add_left (Nat.le_of_lt_succ (ZMod.val_lt _)), fun w words fits => ?_⟩
  have fit (n : ℕ) : B n < 2 ^ w n ∧ L n + N n ≤ 2 ^ w n := by have := fits n; dsimp only at this; omega
  refine ((word_reads input count words fun n => (fit n).2).comp
    ((HasCircuits.wiring input.nonneg .id).pair (addresses w words fun n => (fit n).1))).congr fun n x => funext fun i => ?_
  simp only [num_bin ((le n x i i.2).trans_lt (fit n).1)]

/-- Each number is repeated `M` times. -/
theorem spread (copies : Param M d) (h : Numbers a N u) : Numbers a (fun n => N n * M n) fun n x i => u n x (i / M n) := by
  obtain ⟨B, small, le, circuits⟩ := h
  have time := ptime_of_param copies
  have row {n i : ℕ} (lt : i < N n * M n) : i / M n < N n := Nat.div_lt_of_lt_mul (mul_comm (N n) _ ▸ lt)
  exact ⟨B, small, fun n x i lt => le n x _ (row lt), fun w words fits => (circuits w words fits).outputs
    (fun n (y : Fin (N n) → Str (w n)) (i : Fin (N n * M n)) => y ⟨i.val / M n, row i.2⟩) (by ptime)⟩

/-- Each run of `M` numbers is added up. -/
theorem sum (count : Param N c) (terms : Param M d) (few : c + d ≤ a) (h : Numbers a (fun n => N n * M n) u) :
    Numbers a N fun n x i => ∑ j ∈ range (M n), u n x (i * M n + j) := by
  obtain ⟨B, small, le, circuits⟩ := h
  refine ⟨fun n => M n * B n + B n, (terms.polyBounded.mul small).add small, fun n x i lt => ?_, fun w words fits => ?_⟩
  · exact le_add_right ((sum_le_sum fun j mem => le n x _ (place_lt lt (mem_range.1 mem))).trans_eq (by simp))
  have time := ptime_of_param terms
  have fit (n : ℕ) : B n < 2 ^ w n := (Nat.le_add_left ..).trans_lt (fits n)
  have rows := (circuits w words fit).outputs (fun n (y : Fin (N n * M n) → Str (w n)) (i : Fin (N n)) (j : Fin (M n)) =>
    y ⟨i.val * M n + j.val, place_lt i.2 j.2⟩) (by ptime)
  refine ((((word_sum terms words).each (ptime_of_param count) (.of_param count)).mono few).comp rows).congr
    fun n x => funext fun i => congrArg _ ((sum_range _).trans (sum_congr rfl fun j _ => ?_))
  exact (num_bin ((le n x _ (place_lt i.2 j.2)).trans_lt (fit n))).symm

/-- A formula with `Õ(n ^ b)` terms is evaluated at `Õ(n ^ c)` computed arguments. -/
theorem formula {F : ℕ → (ℕ → F2) → ℕ → ℕ} (input : Param L a) (h : Formula b F) (nonneg : 0 ≤ b) (count : Param N c)
    (le : c + b ≤ a) (arguments : Numbers a N u) : Numbers a N fun n x i => F n (memory x) (u n x i) := by
  induction h generalizing N c u with
  | size => exact fixed (fun n _ => n) input.nonneg PTime.self.weaken .id fun _ _ _ => le_rfl
  | arg => exact arguments
  | read => exact arguments.read input (count.mono (by linarith))
  | op easy _ _ first second =>
    exact op easy (count.mono (by linarith)) (first nonneg count le arguments) (second nonneg count le arguments)
  | comp _ _ outer inner => exact outer nonneg count le (inner nonneg count le arguments)
  | @sum b d M F terms few _ term =>
    have time := ptime_of_param terms
    have all : Param (fun n => N n * M n) (c + d) := .mul
    have lengths := fixed (L := L) (N := fun n => N n * M n) (fun n _ => M n) input.nonneg time.weaken terms.polyBounded
      fun _ _ _ => le_rfl
    have columns := fixed (L := L) (N := fun n => N n * M n) (fun n i => i % M n) input.nonneg (by ptime) all.polyBounded
      fun _ _ lt => (Nat.mod_le ..).trans lt.le
    have many := all.mono (b := a) (by linarith)
    have inner := op .add many (op .mul many (arguments.spread terms) lengths) columns
    refine (sum count terms (by linarith) (term (sub_nonneg.2 few) all (by linarith) inner)).congr
      fun n x i => sum_congr rfl fun j mem => ?_
    have lt := mem_range.1 mem
    rw [mul_comm i, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt, add_zero]

end Numbers

theorem binDigit_zero (k : ℕ) : binDigit k 0 = k := by
  rw [binDigit, Nat.testBit_zero, ← ZMod.natCast_mod k 2]
  rcases Nat.mod_two_eq_zero_or_one k with parity | parity <;> simp [parity]

/-- The parities of a formula at the arguments below `N`. -/
theorem hasCircuits_formula {F : ℕ → (ℕ → F2) → ℕ → ℕ} (input : Param L a) (output : Param N c) (le : c ≤ a)
    (h : Formula (a - c) F) : HasCircuits enc a fun n (x : Str (L n)) (k : Fin (N n)) => (F n (memory x) k : F2) := by
  obtain ⟨B, small, -, circuits⟩ := Numbers.formula input h (sub_nonneg.2 le) output (by linarith)
    (.fixed (fun _ k => k) input.nonneg (by ptime) output.polyBounded fun _ _ => le_of_lt)
  obtain ⟨w, words, fits⟩ := exists_logarithmic small.succ
  have pos (n : ℕ) : 0 < w n := Nat.pos_of_ne_zero fun zero => by simpa [zero] using fits n
  exact ((circuits w words fun n => Nat.lt_of_succ_lt (fits n)).outputs
    (fun n (y : Fin (N n) → Str (w n)) k => y k ⟨0, pos n⟩) (by ptime)).congr
    fun _ _ => funext fun _ => (binDigit_zero _).symm

end TriangleKeys.Models.Circuits
