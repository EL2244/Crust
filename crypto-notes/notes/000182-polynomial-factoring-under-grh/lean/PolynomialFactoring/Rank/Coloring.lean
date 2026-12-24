import PolynomialFactoring.Definitions

/-!
# The standing assumption

From Section 10 on, the paper works in a closed configuration that has few classes of points over every tuple
(Assumption 10.2), and loses factors of `n ^ O(η)` freely. Here the constants are explicit. A tuple is *short* if its
length is at most `shortLength`, and `η` is so small that any loss from a short tuple is at most `slack Ω`, the
millionth root of `n`.

A `Coloring` is what the proof uses of such a configuration. Long tuples never occur as parameters. They are fixed one
short tuple at a time, by passing to a finer coloring, and the *depth* says how often this can still be done.
-/

noncomputable section

namespace PolynomialFactoring

open Classical Finset

/-- The bound on the length of a short tuple. Any large constant would do, and `id` keeps Lean from evaluating it. -/
@[irreducible] def shortLength : ℕ := 2 ^ id 1000

theorem two_pow_le_shortLength {h : ℕ} (le : h ≤ 1000) : 2 ^ h ≤ shortLength := by
  unfold shortLength
  exact Nat.pow_le_pow_right Nat.two_pos le

theorem shortLength_pos : 0 < shortLength := two_pow_le_shortLength (h := 0) (by omega)

section
variable (Ω : Type) [Fintype Ω]

/-- The number of points, `n`. -/
def size : ℝ := Fintype.card Ω

/-- The factor that may be lost in an estimate. The paper's `x ≲ y` is `x ≤ slack Ω ^ c * y` for some numeral `c`. -/
def slack : ℝ := size Ω ^ (1 / 1000000 : ℝ)

/-- The factor that may be lost for each entry of a tuple, the paper's `n ^ (2η)`. -/
def pointSlack : ℝ := slack Ω ^ ((shortLength : ℝ)⁻¹)

/-- A little more than `log log n`: the number of times that anything can be squared. -/
def rounds : ℕ := Nat.clog 2 (Nat.clog 2 (Fintype.card Ω)) + 10

/-- A relation "lie in one class" between tuples of any one shape. -/
def Likeness : Type 1 := ∀ ⦃ι : Type⦄, (ι → Ω) → (ι → Ω) → Prop
end

namespace Likeness

variable {Ω : Type}

/-- Lying in one class when `W` is fixed. -/
def given (R : Likeness Ω) {κ : Type} (W : κ → Ω) : Likeness Ω := fun _ u v => R (Sum.elim W u) (Sum.elim W v)

/-- `E` is an invariant equivalence relation on some of the tuples of length `l`. -/
structure IsBlocks (R : Likeness Ω) {l : ℕ} (E : (Fin l → Ω) → (Fin l → Ω) → Prop) : Prop where
  symm : ∀ {u v}, E u v → E v u
  trans : ∀ {u v x}, E u v → E v x → E u x
  invariant : ∀ {u v u' v'}, R (Sum.elim u v) (Sum.elim u' v') → E u v → E u' v'

/-- What holds of the short tuples of a configuration. -/
structure IsCoherent (R : Likeness Ω) : Prop where
  equivalence : ∀ ι, Equivalence (@R ι)
  parts : ∀ {ι κ : Type} {u v : ι → Ω}, R u v → ∀ π : κ → ι, R (u ∘ π) (v ∘ π)
  equalities : ∀ {ι : Type} {u v : ι → Ω}, R u v → ∀ {i j}, u i = u j → v i = v j
  /-- The extensions of two tuples of one class can be matched class by class. -/
  counts : ∀ {ι : Type} [Fintype ι] {u v : ι → Ω}, Fintype.card ι ≤ shortLength → R u v →
    ∃ σ : Ω ≃ Ω, ∀ a, R (Sum.elim u ![a]) (Sum.elim v ![σ a])

variable [Fintype Ω]

/-- What holds of the short tuples of a closed configuration with few classes. -/
structure IsRegular (R : Likeness Ω) : Prop extends R.IsCoherent where
  /-- A class of points is a single point or is large. -/
  gap : ∀ {l} (W : Fin l → Ω) (a : Ω), l ≤ shortLength →
    (∀ a', R.given W ![a'] ![a] → a' = a) ∨ size Ω ≤ pointSlack Ω * #{a' | R.given W ![a'] ![a]}
  /-- There are few classes of points. -/
  few : ∀ {l} (W : Fin l → Ω), l ≤ shortLength →
    ∃ T : Finset Ω, #T ≤ pointSlack Ω ∧ ∀ a, ∃ t ∈ T, R.given W ![a] ![t]
  /-- (Large index): within the class of `u`, a block that goes beyond another is far larger than any class over `u`
  that lies in both. -/
  index : ∀ {l} {E₁ E₂ : (Fin l → Ω) → (Fin l → Ω) → Prop} {u v₁ v₂}, l ≤ shortLength → R.IsBlocks E₁ → R.IsBlocks E₂ →
    R v₁ u → R v₂ u → E₁ u v₁ → E₂ u v₁ → E₂ u v₂ → ¬ E₁ u v₂ →
    size Ω * #{v | R.given u v v₁} ≤ pointSlack Ω * #{v | R v u ∧ E₂ u v}

/-- `R` is regular, and stays so while `d` short tuples are fixed. -/
def StaysRegular (R : Likeness Ω) : ℕ → Prop
  | 0 => R.IsRegular
  | d + 1 => R.IsRegular ∧ ∀ l ≤ shortLength, ∀ W : Fin l → Ω, (R.given W).StaysRegular d

end Likeness

/-- A closed configuration on many points under the standing assumption. -/
structure Coloring (Ω : Type) [Fintype Ω] : Type 1 where
  /-- The two tuples lie in one class. -/
  Rel : Likeness Ω
  /-- The number of short tuples that can still be fixed. -/
  depth : ℕ
  staysRegular : Rel.StaysRegular depth
  /-- There are so many points that the slack absorbs constant factors. -/
  le_slack : 1000 ≤ slack Ω

namespace Coloring

variable {Ω : Type} [Fintype Ω] (M : Coloring Ω)

theorem regular : M.Rel.IsRegular := by
  have h := M.staysRegular
  generalize M.depth = d at h
  cases d
  exacts [h, h.1]

include M

theorem one_lt_slack : 1 < slack Ω := by linarith [M.le_slack]

theorem slack_pos : 0 < slack Ω := by linarith [M.le_slack]

omit M in
theorem _root_.PolynomialFactoring.slack_pow (c : ℕ) : slack Ω ^ c = size Ω ^ (c / 1000000 : ℝ) := by
  rw [slack, ← Real.rpow_natCast, ← Real.rpow_mul (show 0 ≤ size Ω from Nat.cast_nonneg _)]
  congr 1
  ring

theorem one_lt_size : 1 < size Ω := by
  by_contra h
  exact (Real.rpow_le_one (Nat.cast_nonneg _) (not_lt.1 h) (by norm_num)).not_gt M.one_lt_slack

theorem size_pos : 0 < size Ω := by linarith [M.one_lt_size]

/-- A bounded power of the slack is less than any fixed power of `n`. -/
theorem slack_pow_lt (c : ℕ) {e : ℝ} (h : c / 1000000 < e) : slack Ω ^ c < size Ω ^ e := by
  rw [slack_pow]
  exact Real.rpow_lt_rpow_of_exponent_lt M.one_lt_size h

theorem slack_pow_lt_size (c : ℕ) (h : c < 1000000 := by omega) : slack Ω ^ c < size Ω := by
  have : (c : ℝ) < 1000000 := by exact_mod_cast h
  simpa using M.slack_pow_lt c (e := 1) (by linarith)

omit M in
theorem _root_.PolynomialFactoring.card_le_two_pow_two_pow : Fintype.card Ω ≤ 2 ^ 2 ^ (rounds Ω - 10) :=
  (Nat.le_pow_clog Nat.one_lt_two _).trans (Nat.pow_le_pow_right Nat.two_pos (Nat.le_pow_clog Nat.one_lt_two _))

omit M in
theorem _root_.PolynomialFactoring.ten_le_rounds : 10 ≤ rounds Ω := Nat.le_add_left _ _

end Coloring

end PolynomialFactoring
