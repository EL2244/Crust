import FunctionInversion.Parameters
import FunctionInversion.Trees

/-!
# Admissible functions

The two halves of the proof meet in Definition 5.1. An inverter with little advice makes many functions admissible
(`Reduction.lean`), and whatever the trees are, few functions are admissible (`FewAdmissible.lean`).
-/

noncomputable section
namespace FunctionInversion
open Finset

/-- The setting of Sections 6 to 8: a set `U` of points, a set `Y` of at least `L ^ 20` values, and a decision tree of
depth at most `L` for each value. The paper also assumes `|U| ≤ 2 |Y|`, which this proof does not need. -/
class Setting [Parameters] where
  /-- The points. -/
  U : Type
  /-- The values. -/
  Y : Type
  [fintypeU : Fintype U] [decEqU : DecidableEq U] [fintypeY : Fintype Y] [decEqY : DecidableEq Y]
  /-- The tree for each challenge. -/
  tree : Y → Tree U Y
  depth : ∀ y i f, (tree y).first i f ⊆ (tree y).first L f
  many_values : L ^ 20 ≤ Fintype.card Y

export Setting (U Y tree)

variable [Parameters] [Setting]

instance : Fintype U := Setting.fintypeU
instance : DecidableEq U := Setting.decEqU
instance : Fintype Y := Setting.fintypeY
instance : DecidableEq Y := Setting.decEqY

/-- The number of values. -/
def n : ℕ := Fintype.card Y

theorem card_Y : Fintype.card Y = n := rfl
theorem n_large : (L : ℝ) ^ 20 ≤ n := by rw [← Nat.cast_pow]; exact Nat.cast_le.2 Setting.many_values
theorem n_pos : (0 : ℝ) < n := (pow_pos L_pos _).trans_le n_large

positivity_lemma n_pos

instance : Nonempty Y := Fintype.card_pos_iff.1 (Nat.cast_pos.1 n_pos)

/-- The run `R_y(f)`, as the set of points that the tree of `y` queries. -/
def run (y : Y) (f : U → Y) : Finset U := (tree y).first L f

theorem first_subset_run (y : Y) (i : ℕ) (f : U → Y) : (tree y).first i f ⊆ run y f := Setting.depth y i f
theorem card_run (y : Y) (f : U → Y) : #(run y f) ≤ L := (tree y).card_first L f

/-- The number of runs through `x`. -/
def degree (f : U → Y) (x : U) : ℕ := #{y | x ∈ run y f}

/-- The runs through `x` that share at least `κL` points with `Q`. When `Q` is the part of the run for `x` that has been
executed so far, these are the *hosts* of `x`. -/
def hosts (f : U → Y) (x : U) (Q : Finset U) : Finset Y := {y | x ∈ run y f ∧ κL ≤ #(run y f ∩ Q)}

/-- **Definition 5.1.** No point is extremely popular, and `W` is a large set of ordinary points, with distinct values,
that have many hosts by the end of their runs. -/
structure AdmissibleWith (f : U → Y) (W : Finset U) : Prop where
  degree_le : ∀ z, degree f z ≤ L ^ 3
  large : η * n / 2 ≤ #W
  injective : Set.InjOn f W
  ordinary : ∀ x ∈ W, degree f x ≤ L / η
  hosted : ∀ x ∈ W, κL ≤ #(hosts f x (run (f x) f))

@[inherit_doc AdmissibleWith]
def Admissible (f : U → Y) : Prop := ∃ W, AdmissibleWith f W

/-- The probability that a uniformly random function is admissible. -/
def admissibleDensity : ℝ := Pr[f : U → Y | Admissible f]

end FunctionInversion
