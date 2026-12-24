import Mathlib

/-! Defines strictly triangular maps on vectors, where each output coordinate depends only on input coordinates
of lower rank, and proves that such a map has at most one fixed point. -/

noncomputable section

namespace Pke.Map

variable {ι A : Type}

/-- The `i`-th coordinate of `Φ y` is determined by those coordinates of `y` whose rank is below that of `i`. -/
def Strict (rk : ι → ℕ) (Φ : (ι → A) → ι → A) : Prop := ∀ i y y', (∀ j, rk j < rk i → y j = y' j) → Φ y i = Φ y' i

/-- Keeps the coordinates whose rank is smaller than the rank of `i` and sets the rest to zero. -/
def below [Zero A] (y : ι → A) (rk : ι → ℕ) (i : ι) : ι → A := fun j => if rk j < rk i then y j else 0

variable {rk : ι → ℕ} {R : ℕ} {Φ Φ' : (ι → A) → ι → A}

/-- Two vectors that both satisfy the equations of rank below `b` coincide in all coordinates of rank below `b`. -/
theorem Strict.eq_below (h : Strict rk Φ) {y y' : ι → A} {b : ℕ} (hy : ∀ i, rk i < b → y i = Φ y i)
    (hy' : ∀ i, rk i < b → y' i = Φ y' i) : ∀ i, rk i < b → y i = y' i := by
  intro i
  induction hn : rk i using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    intro hi
    rw [hy i (hn ▸ hi), hy' i (hn ▸ hi)]
    exact h i _ _ fun j hj => ih _ (hn ▸ hj) j rfl (by omega)

theorem Strict.unique (h : Strict rk Φ) {y y' : ι → A} (hy : y = Φ y) (hy' : y' = Φ y') : y = y' :=
  funext fun i => h.eq_below (b := rk i + 1) (fun j _ => congrFun hy j) (fun j _ => congrFun hy' j) i
    (Nat.lt_succ_self _)

end Pke.Map
