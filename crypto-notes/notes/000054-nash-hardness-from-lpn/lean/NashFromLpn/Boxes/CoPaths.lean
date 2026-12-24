import PathHiding.Trees.Basic
import Shared.Complexity.Circuit.Boolean

/-!
# Co-paths, and lists in registers

The co-path of a node lists the states at the siblings of the path to it (Definition 6.1). Its length varies with the node, so a
circuit holds it in a register of a fixed length, padded with zeros.
-/

noncomputable section
namespace NashFromLpn
open Complexity Cryptography PathHiding

variable {α β State Out : Type} {n : ℕ}

/-! ## Registers -/

section
variable [Zero α] [Zero β] {l : List α}

/-- The list `l` in a register with `n` places. -/
def register (n : ℕ) (l : List α) : Fin n → α := fun j => l.getD j 0

@[simp] theorem register_nil : register n ([] : List α) = 0 := rfl

@[simp] theorem register_ofFn (v : Fin n → α) : register n (List.ofFn v) = v := funext fun j => by simp [register]

theorem register_append_zeros (m : ℕ) : register n (l ++ List.replicate m 0) = register n l := funext fun j => by
  simp only [register]
  grind

theorem ofFn_register (fits : l.length ≤ n) : List.ofFn (register n l) = l ++ List.replicate (n - l.length) 0 :=
  List.ext_getElem (by simp; omega) fun j _ _ => by
    simp only [List.getElem_ofFn, register]
    grind

theorem register_map {f : α → β} (zero : f 0 = 0) : register n (l.map f) = fun j => f (register n l j) := funext fun j => by
  simp only [register, List.getD_eq_getElem?_getD, List.getElem?_map, ← zero, Option.getD_map]

theorem front_register (fits : l.length < n) (x : α) : front (register n (x :: l)) = x := dite_eq_left (by omega)

theorem shiftIn_register (fits : l.length < n) (x : α) : shiftIn (register n (x :: l)) 0 = register n l := funext fun j => by
  simp only [shiftIn, register]
  grind

@[simp] theorem front_zero : front (0 : Fin n → α) = 0 := by simp [front]

@[simp] theorem shiftIn_zero : shiftIn (0 : Fin n → α) 0 = 0 := funext fun j => by simp [shiftIn]

/-- Filling a register takes no gates. -/
theorem isProj_register [Bits α] {m : ℕ} (l : List α) : IsProj fun v : Fin m → α => register n (l ++ List.ofFn v) := by
  refine .pi fun j => ?_
  simp only [register, List.getD_eq_getElem?_getD, List.getElem?_append, List.getElem?_ofFn]
  split_ifs
  exacts [.const _, .apply _, .const _]

end

/-! ## Co-paths -/

variable (P : TreeProgram State Out)

/-- The co-path of the node `p`, for the program started in the state `a`. -/
def Co (a : State) : List F2 → List State
  | [] => []
  | b :: p => P.next a (b + 1) :: Co (P.next a b) p

@[simp] theorem length_Co (a : State) (p : List F2) : (Co P a p).length = p.length := by
  induction p generalizing a <;> simp [Co, *]

theorem Co_append (a : State) (p q : List F2) : Co P a (p ++ q) = Co P a p ++ Co P (P.walk a p) q := by
  induction p generalizing a <;> simp [Co, *]

theorem getElem_Co (a : State) {p : List F2} {j : ℕ} (h : j < (Co P a p).length) :
    (Co P a p)[j] = P.walk a (p.take j ++ [p[j]'(length_Co P a p ▸ h) + 1]) := by
  induction p generalizing a j with
  | nil => simp at h
  | cons b p ih => cases j <;> simp [Co, ih]

theorem Co_ofFn (a : State) (z : Str n) : Co P a (List.ofFn z) = List.ofFn (P.coPath a z) :=
  List.ext_getElem (by simp) fun j _ _ => by simp [getElem_Co, TreeProgram.coPath, sibling]

theorem coPath_eq_register [Zero State] (a : State) (z : Str n) : P.coPath a z = register n (Co P a (List.ofFn z)) := by
  rw [Co_ofFn, register_ofFn]

/-! ## A state that moves to itself -/

variable {P} {dead : State} (stays : ∀ b, P.next dead b = dead)
include stays

theorem walk_dead (p : List F2) : P.walk dead p = dead := by
  induction p <;> simp [*]

theorem Co_dead (p : List F2) : Co P dead p = List.replicate p.length dead := by
  induction p <;> simp [Co, List.replicate_succ, *]

end NashFromLpn
