import RefutingSat.Dense.System

/-!
# Random equations

A walk absorbs a list of letters whose sum we know. Such a list, with its sum, is an equation. The walks of the paper
are put together from a few operations on random equations, which we define here. Two numbers measure the harm that a
random equation can do, and both add up under these operations: the probability that it is wrong, and the mean total of
a cost that is charged for each letter.
-/

noncomputable section
namespace RefutingSat.Dense.Walks
open Complexity

variable {V α M : Type}

/-! ## Sums over lists -/

/-- The sum of `g` over the letters of `w`, with multiplicity. -/
def total [AddCommMonoid M] (g : V → M) (w : List V) : M := (w.map g).sum

section
variable [AddCommMonoid M] (g g' : V → M) (w w' : List V)

@[simp] theorem total_nil : total g [] = 0 := rfl

@[simp] theorem total_cons (a : V) : total g (a :: w) = g a + total g w := rfl

@[simp] theorem total_append : total g (w ++ w') = total g w + total g w' := by simp [total]

@[simp] theorem total_reverse : total g w.reverse = total g w := by simp [total]

theorem total_add : total (g + g') w = total g w + total g' w := List.sum_map_add

@[simp] theorem total_zero : total (0 : V → M) w = 0 := List.sum_map_zero

end

theorem total_mono {g g' : V → ℝ} (h : ∀ a, g a ≤ g' a) (w : List V) : total g w ≤ total g' w :=
  List.sum_le_sum fun a _ => h a

theorem total_nonneg {g : V → ℝ} (h : ∀ a, 0 ≤ g a) (w : List V) : 0 ≤ total g w :=
  (total_zero w).ge.trans (total_mono h w)

/-! ## The operations -/

/-- The pair `(w, y)` stands for the equation `x(w) = y`. -/
abbrev Equation (V : Type) : Type := List V × F2

/-- This is 0 if `x` satisfies the equation, and 1 if not. -/
def residue (x : V → F2) (e : Equation V) : F2 := total x e.1 + e.2

/-- The equation `0 = 0`. -/
def nothing : Law (Equation V) := Law.pure ([], 0)

/-- A single uniform letter. -/
def letter [Fintype V] [Nonempty V] : Law (Equation V) := (unif V).map fun a => ([a], 0)

/-- The sum of two independent equations. -/
def add (μ ν : Law (Equation V)) : Law (Equation V) := μ.bind fun e => ν.map fun e' => (e.1 ++ e'.1, e.2 + e'.2)

/-- A fair coin chooses between two laws. -/
def mix (μ ν : Law α) : Law α := (unif Bool).bind fun b => bif b then ν else μ

/-- Half of the time, do nothing. -/
def lazy (μ : Law (Equation V)) : Law (Equation V) := mix nothing μ

/-- The sum of a given number of independent equations. -/
def times (μ : Law (Equation V)) : ℕ → Law (Equation V)
  | 0 => nothing
  | j + 1 => add μ (times μ j)

/-- The sum of independent equations, whose number is uniform between `0` and `K`. -/
def upTo (K : ℕ) (μ : Law (Equation V)) : Law (Equation V) := (unif (Fin (K + 1))).bind fun j => times μ j

/-- An equation from `μ`, between a word from `ν` and its reverse. These cancel. This is the paper's `[N]`. -/
def around (ν μ : Law (Equation V)) : Law (Equation V) :=
  ν.bind fun u => μ.map fun e => (u.1.reverse ++ e.1 ++ u.1, e.2)

variable (μ ν : Law (Equation V))

theorem ex_mix (μ ν : Law α) (φ : α → ℝ) : (mix μ ν).ex φ = (μ.ex φ + ν.ex φ) / 2 := by
  rw [mix, Law.ex_bind, ex_unif_bool]
  rfl

theorem pr_mix (μ ν : Law α) (E : α → Prop) : (mix μ ν).pr E = (μ.pr E + ν.pr E) / 2 := ex_mix μ ν _

theorem ex_upTo (K : ℕ) (φ : Equation V → ℝ) :
    (upTo K μ).ex φ = (∑ j ∈ Finset.range (K + 1), (times μ j).ex φ) / (K + 1) := by
  rw [upTo, Law.ex_bind, ex_unif, Fin.sum_univ_eq_sum_range fun j => (times μ j).ex φ, Fintype.card_fin, Nat.cast_succ]

theorem nothing_add : add nothing μ = μ := Law.ext' fun φ => by simp [add, nothing]

theorem add_upTo (K : ℕ) : add ν (upTo K μ) = (unif (Fin (K + 1))).bind fun j => add ν (times μ j) :=
  ν.bind_comm (unif (Fin (K + 1))) fun e j => (times μ j).map fun e' => (e.1 ++ e'.1, e.2 + e'.2)

theorem times_succ' (j : ℕ) : times μ (j + 1) = add (times μ j) μ := by
  induction j with
  | zero => exact Law.ext' fun φ => by simp [times, add, nothing, Law.ex_bind, Law.ex_map, Law.ex_pure]
  | succ j ih =>
    conv_lhs => rw [times, ih]
    exact Law.ext' fun φ => by simp only [times, add, Law.ex_bind, Law.ex_map, List.append_assoc, add_assoc]

/-! ## Wrong equations and costly letters -/

/-- The probability that `x` violates the equation. -/
def wrong (x : V → F2) (μ : Law (Equation V)) : ℝ := μ.pr (residue x · ≠ 0)

/-- The mean total of `g` over the letters. -/
def load (g : V → ℝ) (μ : Law (Equation V)) : ℝ := μ.ex fun e => total g e.1

variable (x : V → F2) {g : V → ℝ}

theorem load_nonneg (h : ∀ a, 0 ≤ g a) : 0 ≤ load g μ := μ.ex_nonneg _ fun _ => total_nonneg h _

theorem wrong_nothing : wrong x nothing = 0 := by simp [wrong, nothing, Law.pr_pure, residue]

theorem load_nothing : load g nothing = 0 := rfl

theorem wrong_mix : wrong x (mix μ ν) = (wrong x μ + wrong x ν) / 2 := pr_mix μ ν _

theorem load_mix : load g (mix μ ν) = (load g μ + load g ν) / 2 := ex_mix μ ν _

theorem wrong_around : wrong x (around ν μ) = wrong x μ := by
  have cancel : ∀ a b : F2, a + b + a = b := by decide
  simp only [wrong, around, Law.pr_bind, Law.pr_map, residue, total_append, total_reverse, cancel, Law.ex_const]

theorem load_around : load g (around ν μ) = load g ν + load g μ + load g ν := by
  simp only [load, around, Law.ex_bind, Law.ex_map, total_append, total_reverse, Law.ex_add, Law.ex_const]

theorem wrong_add : wrong x (add μ ν) ≤ wrong x μ + wrong x ν := by
  have split : ∀ a b c d : F2, a + b + (c + d) ≠ 0 → a + c ≠ 0 ∨ b + d ≠ 0 := by decide
  have := (μ.prod ν).pr_le_add fun p => split (total x p.1.1) (total x p.2.1) p.1.2 p.2.2
  rw [Law.pr_prod, Law.pr_prod', Law.pr_prod] at this
  simpa only [wrong, add, Law.pr_bind, Law.pr_map, residue, total_append, Law.ex_const] using this

theorem load_add : load g (add μ ν) = load g μ + load g ν := by
  simp only [load, add, Law.ex_bind, Law.ex_map, total_append, Law.ex_add, Law.ex_const]

/-- A subadditive cost grows at most linearly with the number of summands. -/
theorem ex_upTo_le {φ : Equation V → ℝ} (zero : nothing.ex φ = 0) (nonneg : 0 ≤ μ.ex φ)
    (subadditive : ∀ ν, (add μ ν).ex φ ≤ μ.ex φ + ν.ex φ) (K : ℕ) : (upTo K μ).ex φ ≤ K * μ.ex φ := by
  have linear (j : ℕ) : (times μ j).ex φ ≤ j * μ.ex φ := by
    induction j with
    | zero => simp [times, zero]
    | succ j ih => exact (subadditive _).trans (by push_cast; linarith)
  rw [upTo, Law.ex_bind]
  exact Law.ex_le_const _ fun j =>
    (linear j).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_of_lt_succ j.2)) nonneg)

theorem wrong_upTo (K : ℕ) : wrong x (upTo K μ) ≤ K * wrong x μ :=
  ex_upTo_le μ (wrong_nothing x) (μ.pr_nonneg _) (wrong_add μ · x) K

theorem load_upTo (h : ∀ a, 0 ≤ g a) (K : ℕ) : load g (upTo K μ) ≤ K * load g μ :=
  ex_upTo_le μ load_nothing (load_nonneg μ h) (fun ν => (load_add μ ν).le) K

end RefutingSat.Dense.Walks
