import EKEM.Background.RandomCodes

/-! # A uniform chain of self-orthogonal codes, built from the bottom -/

noncomputable section
namespace EKEM.Flag
open Module Submodule QuadraticSpace

variable {V : Type} [AddCommGroup V] [Module F V] [QuadraticSpace F V] {X Y : Submodule F V} {v : V}

/-- Adding `v` to the self-orthogonal code `X` gives a larger one. -/
def Extends (X : Submodule F V) (v : V) : Prop := (v ∈ X.ortho ∧ form v v = 0) ∧ v ∉ X

theorem extends_smul (g : Isometries V) (X : Submodule F V) (v : V) : Extends (g • X) (g • v) ↔ Extends X v := by
  simp [Extends, ← g.smul_ortho]

variable [Finite V]

def pick (X : Submodule F V) : Law V := (unif V).cond (Extends X)

/-- The mean of `f` over the self-orthogonal codes with one more dimension. -/
def up (f : Submodule F V → ℝ) (X : Submodule F V) : ℝ := (pick X).ex fun v => f (X ⊔ span F {v})

/-- A random self-orthogonal code with `d` more dimensions. -/
def grow : (d : ℕ) → Submodule F V → Law (Submodule F V)
  | 0, X => .pure X
  | d + 1, X => (grow d X).bind fun Y => (pick Y).map fun v => Y ⊔ span F {v}

theorem ex_grow_succ (d : ℕ) (X : Submodule F V) (f : Submodule F V → ℝ) :
    (grow (d + 1) X).ex f = (grow d X).ex (up f) := rfl

theorem ex_grow_add (a d : ℕ) (X : Submodule F V) (f : Submodule F V → ℝ) :
    (grow (a + d) X).ex f = (grow a X).ex fun Y => (grow d Y).ex f := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih => exact ih (up f)

theorem ex_grow_smul (g : Isometries V) (d : ℕ) (X : Submodule F V) (f : Submodule F V → ℝ) :
    ((grow d X).ex fun Y => f (g • Y)) = (grow d (g • X)).ex f := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih =>
    rw [ex_grow_succ, ex_grow_succ, ← ih]
    refine Law.ex_congr _ fun Y => ?_
    simp only [up, g.smul_sup, g.smul_span_singleton]
    exact invariant_unif.ex_cond g (extends_smul g Y) fun v => f (g • Y ⊔ span F {v})

/-- Far from the top of the chain, about one vector in 37 of `X^⊥` extends `X`. -/
theorem le_pr_extends (room : 2 * finrank F X + 4 ≤ finrank F V) :
    1 / 37 ^ finrank F X / 39 ≤ (unif V).pr (Extends X) := by
  have isotropic := (abs_le.1 (abs_pr_length_sub_le X.ortho 0 (m := finrank F X + 2) (by omega))).1
  have inside := pr_mem_subspace_le (X := X) (m := finrank F X + 4) (by omega)
  have := (unif V).pr_le_add (E := fun v => v ∈ X.ortho ∧ form v v = 0) (F := Extends X) (G := (· ∈ X))
    fun v h => (em' _).imp_left fun out => ⟨h, out⟩
  rw [pow_add, ← div_div] at isotropic inside
  rw [pr_mem_ortho] at isotropic
  have pos : (0 : ℝ) < 1 / 37 ^ finrank F X := by positivity
  generalize (1 : ℝ) / 37 ^ finrank F X = x at *
  linarith

theorem pr_extends_pos (room : 2 * finrank F X + 4 ≤ finrank F V) : 0 < (unif V).pr (Extends X) :=
  lt_of_lt_of_le (by positivity) (le_pr_extends room)

theorem of_mem_grow {d : ℕ} (hX : X ≤ X.ortho) (room : 2 * (finrank F X + d) + 2 ≤ finrank F V)
    (h : Y ∈ (grow d X).support) : X ≤ Y ∧ Y ≤ Y.ortho ∧ finrank F Y = finrank F X + d := by
  induction d generalizing Y with
  | zero =>
    obtain rfl : Y = X := by simpa [grow] using h
    exact ⟨le_rfl, hX, rfl⟩
  | succ d ih =>
    obtain ⟨Y, hY, h⟩ := Law.mem_support_bind.1 h
    obtain ⟨v, hv, rfl⟩ := Law.mem_support_map.1 h
    obtain ⟨le, hY, dim⟩ := ih (by omega) hY
    obtain ⟨-, hv, new⟩ := (Law.mem_support_cond (pr_extends_pos (by omega))).1 hv
    exact ⟨le.trans le_sup_left, sup_span_le_ortho hY hv.1 hv.2, by rw [finrank_sup_span_singleton new, dim, add_assoc]⟩

end EKEM.Flag
