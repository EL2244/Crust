import EKEM.Definitions.Assumption
import EKEM.Straight.Enumeration
import EKEM.Straight.Strings

/-! # Reading the instance -/

noncomputable section
namespace EKEM
open Complexity

variable {N k : ℕ}

/-- An element of a list of blocks of one length. -/
theorem getElem?_flatMap {α β : Type} {f : α → List β} {a : ℕ} (length : ∀ x, (f x).length = a) (l : List α) (i : ℕ)
    {j : ℕ} (hj : j < a) : (l.flatMap f)[a * i + j]? = l[i]?.bind fun x => (f x)[j]? := by
  induction l generalizing i with
  | nil => rfl
  | cons x l ih =>
    cases i with
    | zero => simp [List.getElem?_append_left, length, hj]
    | succ i =>
      rw [List.flatMap_cons, List.getElem?_append_right (by rw [length, Nat.mul_succ]; omega), length,
        show a * (i + 1) + j - a = a * i + j by rw [Nat.mul_succ]; omega, ih, List.getElem?_cons_succ]

theorem length_describeCode (Y : Code N) : (describeCode Y).length = 6 * (N * Y.dim) := by
  simp [describeCode, List.length_flatMap, length_echelonBasis, mul_comm]

/-- The span of `k` rows, read from a string. -/
def readCode (N k : ℕ) (s : ℕ → Bool) : Code N :=
  .span F (Set.range fun (i : Fin k) (j : Fin N) => (number (.ofFn fun b : Fin 6 => s (6 * (N * i + j) + b)) : F))

theorem readCode_describe {Y : Code N} (dim : Y.dim = k) {s : ℕ → Bool}
    (agree : ∀ i < 6 * (N * k), s i = padded (describeCode Y) i) : readCode N k s = Y := by
  refine (congrArg (fun g => Submodule.span F (Set.range g)) (funext₂ fun i j => ?_)).trans (span_basisRows dim.le)
  have row : (echelonBasis Y)[i.val]? = some (basisRows k Y i) := by
    have lt : i.val < (echelonBasis Y).length := by simp [length_echelonBasis, dim]
    exact (List.getElem?_eq_getElem lt).trans (congrArg some (List.getElem_eq_getD 0))
  have bit (b : Fin 6) : s (6 * (N * i + j) + b) = (basisRows k Y i j).val.testBit b := by
    rw [agree _ (by nlinarith [i.2, j.2, b.2]), padded, describeCode, List.getD_eq_getElem?_getD,
      getElem?_flatMap (fun _ => length_binary) _ _ b.2, getElem?_flatMap (fun _ => List.length_ofFn) _ _ j.2, row]
    simp [binary]
  rw [funext bit, ← first_eq_ofFn, ← binary, number_binary ((ZMod.val_lt _).trans (by norm_num)), ZMod.natCast_zmod_val]

theorem straight_readCode {α : Type} [Bits α] {f : α → List Bool} {a : ℕ} (hN : N ≤ 20000) (hk : k ≤ 10000)
    (hf : StraightString f a 0) (start : ℕ) :
      Straight (fun x => readCode N k fun i => padded (f x) (start + i)) (2 ^ 50) :=
  (Straight.vector fun i : Fin k => Straight.vector fun j : Fin N =>
    (hf.read fun b : Fin 6 => start + (6 * (N * i + j) + b)).small fun v => (number (.ofFn v) : F)).span.mono
    (by add_up using [hN, hk])

end EKEM
