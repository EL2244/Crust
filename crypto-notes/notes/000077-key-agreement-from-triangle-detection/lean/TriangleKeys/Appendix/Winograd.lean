import TriangleKeys.Appendix.Blocks

/-!
# The tensor of Coppersmith and Winograd

The tensor `W` has border rank `q + 2`. It is graded of degree 2, and each of its six components is a matrix product.
-/

noncomputable section
namespace TriangleKeys.Appendix
open Finset Real

/-- The variables with the subscripts `0`, `1, …, q` and `q + 1`. -/
inductive Var (q : ℕ)
  | first
  | middle (i : Fin q)
  | last
  deriving DecidableEq

variable {q : ℕ}

namespace Var

def equivSum (q : ℕ) : Unit ⊕ Fin q ⊕ Unit ≃ Var q where
  toFun := Sum.elim (fun _ => first) (Sum.elim middle fun _ => last)
  invFun | first => .inl () | middle i => .inr (.inl i) | last => .inr (.inr ())
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _) <;> rfl

instance : Fintype (Var q) := .ofEquiv _ (equivSum q)

theorem sum_univ {M : Type} [AddCommMonoid M] (f : Var q → M) : ∑ v, f v = f first + (∑ i, f (middle i) + f last) := by
  rw [← (equivSum q).sum_comp]
  simp [equivSum]

def level : Var q → ℕ
  | first => 0
  | middle _ => 1
  | last => 2

/-- The variable that forms a monomial with this one and the variable `0`. -/
def partner : Var q → Var q
  | first => last
  | middle i => middle i
  | last => first

theorem partner_injective : Function.Injective (partner : Var q → Var q) :=
  Function.Involutive.injective fun v => by cases v <;> rfl

theorem level_add_level_partner (v : Var q) : v.level + v.partner.level = 2 := by cases v <;> rfl

end Var

open Var

/-- A monomial of `W` has the variable `0` in one direction, and two partners in the others. -/
def W (q : ℕ) : Tensor (Var q) := fun v => ∃ j, v j = first ∧ v (j + 2) = (v (j + 1)).partner

theorem W_iff {j : Fin 3} {v : Fin 3 → Var q} (zero : v j = first) : W q v ↔ v (j + 2) = (v (j + 1)).partner := by
  simp only [W, exists_directions j, next_next, zero]
  cases v (j + 1) <;> cases v (j + 2) <;> simp [partner]

theorem W.sum_level {v : Fin 3 → Var q} (monomial : W q v) : ∑ j, (v j).level = 2 := by
  obtain ⟨j, zero, partners⟩ := monomial
  rw [sum_directions j, zero, partners, add_assoc, level_add_level_partner, level]

/-! ## Border rank -/

section
variable {R : Type} [CommRing R]

/-- `W` as a trilinear form. -/
def trilinear (x y z : Var q → R) : R :=
  ∑ i, (x first * y (middle i) * z (middle i) + x (middle i) * y first * z (middle i) +
      x (middle i) * y (middle i) * z first) +
    (x first * y first * z last + x first * y last * z first + x last * y first * z first)

open Classical in
theorem trilinear_single (v : Fin 3 → Var q) :
    trilinear (Pi.single (v 0) 1) (Pi.single (v 1) 1) (Pi.single (v 2) 1) = if W q v then (1 : R) else 0 := by
  simp only [W, exists_directions 0, Fin.reduceAdd]
  cases v 0 <;> cases v 1 <;> cases v 2 <;> simp [trilinear, partner, Pi.single_apply, eq_comm]

/-- The `q + 2` linear forms, which are the same in all directions. -/
def linearForm (ε : R) (x : Var q → R) : Var q → R
  | first => x first + ε ^ 2 * ∑ i, x (middle i)
  | middle i => x first + ε * x (middle i)
  | last => x first + ε ^ 3 * x last

/-- The coefficients of the `q + 2` products. -/
def scalar (ε : R) : Var q → R
  | first => -1
  | middle _ => ε
  | last => 1 - q * ε

/-- The congruence of Section A.3. -/
theorem border_identity (ε : R) (x y z : Var q → R) : ∃ rest,
    ∑ s, scalar ε s * linearForm ε x s * linearForm ε y s * linearForm ε z s = ε ^ 3 * (trilinear x y z + ε * rest) := by
  have expand (δ x' y' z' : R) : ∃ rest, (x first + δ * x') * (y first + δ * y') * (z first + δ * z') =
      x first * y first * z first + δ * (x first * y first * z' + x first * y' * z first + x' * y first * z first) +
        δ ^ 2 * rest :=
    ⟨x first * y' * z' + x' * y first * z' + x' * y' * z first + δ * x' * y' * z', by ring⟩
  obtain ⟨rest₂, second⟩ := expand (ε ^ 2) (∑ i, x (middle i)) (∑ i, y (middle i)) (∑ i, z (middle i))
  obtain ⟨rest₃, third⟩ := expand (ε ^ 3) (x last) (y last) (z last)
  have each (x' y' z' : R) : ε * (x first + ε * x') * (y first + ε * y') * (z first + ε * z') =
      ε * x first * y first * z first + ε ^ 2 * (x first * y first * z' + x first * z first * y' + y first * z first * x') +
        ε ^ 3 * (x first * y' * z' + x' * y first * z' + x' * y' * z first) + ε ^ 4 * (x' * y' * z') := by ring
  refine ⟨∑ i, x (middle i) * y (middle i) * z (middle i) - rest₂ + (1 - q * ε) * ε ^ 2 * rest₃ -
    q * (x first * y first * z last + x first * y last * z first + x last * y first * z first), ?_⟩
  simp only [Var.sum_univ, scalar, linearForm, trilinear, each, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum]
  linear_combination (1 - q * ε) * third - second

end

open Polynomial in
theorem hasBorderRank_W (q : ℕ) : (W q).HasBorderRank (q + 2) 3 := by
  refine ⟨Var q, inferInstance, fun s j v => (if j = 0 then scalar X s else 1) * linearForm X (Pi.single v 1) s, ?_,
    fun v => ?_⟩
  · simp +arith [← Fintype.card_congr (equivSum q)]
  obtain ⟨rest, identity⟩ := border_identity (X : (ZMod 2)[X]) (Pi.single (v 0) 1) (Pi.single (v 1) 1) (Pi.single (v 2) 1)
  refine ⟨_, .trans (by simp [Fin.prod_univ_three]) identity, ?_⟩
  rw [trilinear_single, Tensor.coefficient]
  split_ifs <;> simp

/-! ## The components -/

/-- The component `011` has the sides `q, 1, 1`, the component `002` has the sides `1, 1, 1`, and so on cyclically. -/
def componentSides (q : ℕ) (e : Levels) (j : Fin 3) : ℝ := if e j = 0 ∧ e (j + 1) = 1 then logb 2 q else 0

theorem hasProduct_component (pos : 0 < q) {e : Levels} (total : ∑ j, e j = 2) :
    (W q).HasProduct (fun j v => v.level = e j) (componentSides q e) := by
  obtain ⟨j, zero⟩ : ∃ j, e j = 0 := (exists_directions 0).2 (by rw [sum_directions 0] at total; omega)
  rw [sum_directions j] at total
  have count : #{v : Var q | v.level = e (j + 1)} = if e (j + 1) = 1 then q else 1 := by
    obtain eq | eq | eq : e (j + 1) = 0 ∨ e (j + 1) = 1 ∨ e (j + 1) = 2 := by omega
    all_goals rw [card_filter, Var.sum_univ]; simp [level, eq]
  refine (Tensor.hasProduct_of_matching (B := fun j v => v.level = e j) j first partner_injective (fun _ => W_iff)
    (s := {v | v.level = e (j + 1)}) (by rw [count]; split_ifs <;> omega) fun v mem => ?_).mono (fun _ _ => id) ?_
  · have here := (mem_filter.1 mem).2
    have opposite := level_add_level_partner v
    exact ⟨zero.symm, here, by omega⟩
  · simp only [forall_directions j, componentSides, next_next, cyclic_first, cyclic_second, cyclic_third, count]
    exact ⟨by by_cases one : e (j + 1) = 1 <;> simp [zero, one], (ite_eq_right (by omega)).le, (ite_eq_right (by omega)).le⟩

end TriangleKeys.Appendix
