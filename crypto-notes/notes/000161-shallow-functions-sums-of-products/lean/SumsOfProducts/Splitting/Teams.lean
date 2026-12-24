import Mathlib

/-!
# Teams from polynomials in two variables (Step 3 of Proposition 9.7)

A list is named by a polynomial `g` in two variables, and a helper by a point `a` and a polynomial in one variable. The
helpers `(a, g(a, ·))` will end up with the list `g`. We call them its *heirs*; they are the paper's `Q_a(g)`. The team
`b` of `g` consists of the other helpers whose polynomial agrees with `g(a, ·)` at `b`. A helper is on few teams of `g`,
and yet the team `b` of `g` contains nearly all the heirs of any other list that has the same column `g(·, b)`.

A polynomial of degree below `d` in each variable is given by its coefficients.
-/

noncomputable section

namespace SumsOfProducts.Splitting

variable {K : Type} [Field K] {d : ℕ}

/-- The names of the lists: polynomials in two variables. -/
abbrev Name (K : Type) (d : ℕ) := Fin d → Fin d → K

/-- The helpers: a point and a polynomial in one variable. -/
abbrev Helper (K : Type) (d : ℕ) := K × (Fin d → K)

/-- The value of a polynomial at `b`. -/
def value (f : Fin d → K) (b : K) : K := ∑ i, f i * b ^ (i : ℕ)

/-- The polynomial `g(a, ·)`. -/
def row (g : Name K d) (a : K) : Fin d → K := fun j => value (fun i => g i j) a

/-- The polynomial `g(·, b)`. -/
def column (g : Name K d) (b : K) : Fin d → K := fun i => value (g i) b

/-- The team `b` of the list `g`. -/
def team (g : Name K d) (b : K) : Set (Helper K d) := {v | value v.2 b = value (row g v.1) b ∧ v.2 ≠ row g v.1}

/-- The helpers who end up with the list `g`, one for each point. -/
def heir (g : Name K d) : K ↪ Helper K d := ⟨fun a => (a, row g a), fun _ _ h => congrArg Prod.fst h⟩

theorem value_row (g : Name K d) (a b : K) : value (row g a) b = value (column g b) a := by
  simp only [value, row, column, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_right_comm _ _ _

variable [Finite K]

/-- Different polynomials agree at few points, since a Vandermonde matrix is invertible. -/
theorem ncard_agree_le {f f' : Fin d → K} (ne : f ≠ f') : {b | value f b = value f' b}.ncard ≤ d := by
  refine le_of_not_ge fun many => ne (sub_eq_zero.1 ?_)
  have := Fintype.ofFinite {b | value f b = value f' b}
  obtain ⟨point⟩ : Nonempty (Fin d ↪ {b | value f b = value f' b}) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin, Set.fintypeCard_eq_ncard])
  refine Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero (Subtype.val_injective.comp point.injective) fun j => ?_
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  exact sub_eq_zero.2 (point j).2

/-- A helper is on few teams of one list. -/
theorem ncard_teams_le (g : Name K d) (v : Helper K d) : {b | v ∈ team g b}.ncard ≤ d := by
  by_cases own : v.2 = row g v.1
  · simp [team, own]
  · exact (ncard_agree_le own).trans' (Set.ncard_le_ncard fun _ h => h.1)

/-- Equation (9.1). If two lists have the same column `b`, then the team `b` of one has nearly all heirs of the
other. -/
theorem ncard_heirs_outside_le {g g' : Name K d} {b : K} (ne : g' ≠ g) (same : column g' b = column g b) :
    {a | heir g a ∉ team g' b}.ncard ≤ d := by
  obtain ⟨j, differs⟩ : ∃ j, (fun i => g i j) ≠ fun i => g' i j :=
    not_forall.1 fun h => ne (funext fun i => funext fun j => (congrFun (h j) i).symm)
  refine (ncard_agree_le differs).trans' (Set.ncard_le_ncard fun a outside => ?_)
  have agrees : value (row g a) b = value (row g' a) b := by rw [value_row, value_row, same]
  have equal : row g a = row g' a := by_contra fun h => outside ⟨agrees, h⟩
  exact congrFun equal j

end SumsOfProducts.Splitting
