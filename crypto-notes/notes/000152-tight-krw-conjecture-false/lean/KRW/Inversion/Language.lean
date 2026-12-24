import KRW.Inversion.Basic
import Shared.Complexity.Definitions.CircuitClasses
import Shared.Complexity.PolyTime

/-! # Inversion as a language in `P` -/

noncomputable section

namespace KRW

open Complexity Matrix

variable {l : ℕ}

/-- The entry `(i, j)` of a string that is read as a square matrix, row after row. -/
def squareEntry (x : List Bool) (i j : ℕ) : F2 := if x.getD (j + x.length.sqrt * i) false then 1 else 0

/-- `b U⁻¹ y`, where `b` is the first row of that matrix, `y` is its first column, and `U` is the rest. -/
def invertString (l : ℕ) (x : List Bool) : F2 :=
  (fun j : Fin l => squareEntry x 0 (j + 1)) ⬝ᵥ
    ((of fun i j : Fin l => squareEntry x (i + 1) (j + 1))⁻¹ *ᵥ fun i : Fin l => squareEntry x (i + 1) 0)

/-- The strings with `b U⁻¹ y = 1`. -/
def inversion : Lang := {x | invertString (x.length.sqrt - 1) x = 1}

theorem inversion_mem_P : inversion ∈ P := mem_P_iff.2 (by polytime)

/-- The matrix `U` with the row `b` above it and the column `y` to its left. -/
def bordered (τ : Triple l) : Fin (l + 1) → Fin (l + 1) → F2 := Fin.cons (Fin.cons 0 τ.2.1) fun i => Fin.cons (τ.2.2 i) (τ.1.1 i)

theorem isProj_bordered (i j : Fin (l + 1)) : IsProj fun τ : Triple l => bordered τ i j := by
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [bordered, Fin.cons_zero, Fin.cons_succ]
  exacts [.const _, (IsProj.apply _).comp IsProj.id.snd.fst, (IsProj.apply _).comp IsProj.id.snd.snd,
    isProj_entry (isProj_val IsProj.id.fst) _ _]

/-- Inversion in dimension `l` is a projection of the language at the length `(l + 1)²`. -/
theorem Δ_le_inversion (M : Measure) (u : ℕ) : Δ M u ≤ M.of (atLength inversion ((2 ^ u + 1) * (2 ^ u + 1))) := by
  rw [Δ_le_iff]
  generalize 2 ^ u = l
  let string (τ : Triple l) (p : Fin ((l + 1) * (l + 1))) : Bool :=
    bordered τ (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 = 1
  refine ((M.decides_of _).comp_proj string (.pi fun _ => isProj_decide (isProj_bordered _ _))).congr fun τ => ?_
  have side : (List.ofFn (string τ)).length.sqrt = l + 1 := by rw [List.length_ofFn, Nat.sqrt_eq]
  have entry (i j : Fin (l + 1)) : squareEntry (List.ofFn (string τ)) i j = bordered τ i j := by
    have get (p : Fin ((l + 1) * (l + 1))) : (List.ofFn (string τ)).getD p false = string τ p := by simp [-List.ofFn_succ]
    rw [squareEntry, side, show j.1 + (l + 1) * i = finProdFinEquiv (i, j) from rfl, get]
    simp only [string, Equiv.symm_apply_apply]
    exact toF2_decide _
  have row (j : Fin l) : squareEntry (List.ofFn (string τ)) 0 (j + 1) = τ.2.1 j := entry 0 j.succ
  have column (i : Fin l) : squareEntry (List.ofFn (string τ)) (i + 1) 0 = τ.2.2 i := entry i.succ 0
  have rest (i j : Fin l) : squareEntry (List.ofFn (string τ)) (i + 1) (j + 1) = τ.1.1 i j := entry i.succ j.succ
  have value : invertString l (List.ofFn (string τ)) = invert τ := by
    simp only [invertString, row, column, rest]
    rfl
  simp only [atLength, decide_eq_true_eq]
  change invertString _ _ = 1 ↔ _
  rw [side, Nat.add_sub_cancel, value]

end KRW
