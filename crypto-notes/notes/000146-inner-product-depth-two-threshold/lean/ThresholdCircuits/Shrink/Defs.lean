import ThresholdCircuits.Formulas.Basic
import ThresholdCircuits.Expansions.Functions
import ThresholdCircuits.Shrink.Magnitudes

/-!
# Shrinking a formula

We trade degree for size. Merging `β` nodes of a network into one divides the number of nodes by `β`, and it may
multiply the number of bits at a node by `β`. If crossings could be undone, then the second factor would be only
`β ^ ε`. For a formula, the number of nodes is the degree, and the number of bits is the logarithm of the size.

This folder proves that claim, `FormulasShrink`. It replaces the paper's sections "Partitioning a region" and "Two
networks for all outcomes".

* `Base`: formulas of a large constant degree shrink, by uncrossing.
* `Step`: if formulas of some degree shrink, then so do formulas of a far larger degree, nearly as well.
* `Recursion`: repeating this step reaches any polynomial degree.

Here we say what shrinking means, and show that it can be repeated.
-/

noncomputable section

namespace ThresholdCircuits

open Counters Magnitude

variable {Ω ι : Type}

/-- In the rounds `R`, the function `f` expands into formulas in the given cells. The number of terms and their counters
have magnitude `count`, and the formulas have magnitude `size`. The degree of a term is at most `worst` in any case, and
it is at most `target` up to the term's excess. -/
def Simplifies (R : Rounds) (cells : Ω → ι → ℕ) (f : Ω → ℤ) (count size worst : ℕ) (target : ℝ) : Prop :=
  ExpandsInto R.count f 1 (mag count) fun κ G =>
    κ.Bounded (mag count) ∧ ∃ m, Cheap cells (mag size) m G ∧ m ≤ worst ∧ m ≤ target + R.excess κ

theorem Simplifies.mono {R : Rounds} {cells : Ω → ι → ℕ} {f : Ω → ℤ} {a a' s s' W W' : ℕ} {m m' : ℝ}
    (h : Simplifies R cells f a s W m) (ha : a ≤ a') (hs : s ≤ s') (hW : W ≤ W') (hm : m ≤ m') :
    Simplifies R cells f a' s' W' m' :=
  ExpandsInto.mono h le_rfl (le_mag le_rfl ha) fun _ _ ⟨bounded, k, cheap, worst, target⟩ =>
    ⟨bounded.mono (le_mag le_rfl ha), k, cheap.mono (le_mag le_rfl hs) le_rfl, worst.trans hW, by linarith⟩

theorem Counters.bounded_only_neg (k : Counter) (H : ℕ) : (only k (-H)).Bounded H :=
  bounded_only (by rw [abs_neg, Nat.abs_cast])

/-- How well formulas shrink. Each field is the binary logarithm of what its comment describes. -/
structure Rates where
  /-- The largest degree that can be handled. Each input cell counts as one unit of degree. -/
  degree : ℕ
  /-- The factor by which the degree falls, up to the excess. -/
  gain : ℕ
  /-- The factor by which the square root of the logarithm of the size grows. -/
  growth : ℕ
  /-- The factor by which the degree grows at worst. -/
  blowup : ℕ
  /-- The degree that remains for each input cell. -/
  overhead : ℕ
  /-- The number of rounds. The formulas must be large compared to it. -/
  rounds : ℕ

/-- The rounds `R` shrink all formulas of magnitude `2 δ`. The counters have only about half of that magnitude, so that
they are negligible, and a weight as large as the number of bits in a cell costs no more than the overhead. -/
structure Rounds.Shrink (R : Rounds) (p : Rates) (δ : ℕ) : Prop where
  count_le : R.count ≤ 2 ^ p.rounds
  total_le : R.total * 2 ^ (2 * δ) ≤ 2 ^ p.overhead
  simplifies {Ω ι : Type} [Fintype ι] {cells : Ω → ι → ℕ} {m : ℕ} {f : Ω → ℤ}
    (small : ∀ ω i, cells ω i < mag (2 * δ)) (cheap : Cheap cells (mag (2 * δ)) m f)
    (fits : m + Fintype.card ι ≤ 2 ^ p.degree) :
    Simplifies R cells f (δ + p.rounds) (2 * (δ + p.growth)) (2 ^ p.blowup * (m + Fintype.card ι))
      (m / 2 ^ p.gain + 2 ^ p.overhead * (Fintype.card ι + 1))

/-- All large enough formulas shrink at the rates `p`. -/
def Shrinks (p : Rates) : Prop := ∀ δ, p.rounds ≤ δ → ∃ R : Rounds, R.Shrink p δ

/-- **The goal.** Any polynomial degree can be removed, at the price of an arbitrarily small polynomial. -/
def FormulasShrink : Prop :=
  ∀ a, ∀ᶠ t in Filter.atTop,
    Shrinks { degree := a * t, gain := a * t, growth := t, blowup := t ^ 2, overhead := t, rounds := t }

/-- **The base.** Formulas of a large constant degree shrink by any factor, and their size grows very little. -/
def ConstantFormulasShrink : Prop :=
  ∀ᶠ u in Filter.atTop, ∀ gain, ∃ rounds,
    Shrinks { degree := 2 ^ u, gain, growth := 8 * u, blowup := 2 ^ (3 * u), overhead := 4, rounds }

theorem Rounds.total_mul_le (R : Rounds) {x y : ℕ} (h : x ≤ y) : R.total * 2 ^ x ≤ R.total * 2 ^ y :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two h) R.total_nonneg

namespace Shrinks

variable {p p' : Rates}

/-- The rates can be made worse. -/
theorem mono (h : Shrinks p)
    (worse : p'.degree ≤ p.degree ∧ p'.gain ≤ p.gain ∧ p.growth ≤ p'.growth ∧ p.blowup ≤ p'.blowup ∧
      p.overhead ≤ p'.overhead ∧ p.rounds ≤ p'.rounds := by dsimp only; omega) : Shrinks p' := by
  intro δ hδ
  obtain ⟨degree, gain, growth, blowup, overhead, rounds⟩ := worse
  obtain ⟨R, h⟩ := h δ (by omega)
  refine ⟨R, le_two_pow h.count_le, h.total_le.trans (pow_le_pow_right₀ one_le_two overhead), fun small cheap fits =>
    (h.simplifies small cheap (le_two_pow fits)).mono (by omega) (by omega) ?_ ?_⟩
  all_goals gcongr <;> norm_num

/-- The rates of two shrinkings in a row. -/
def _root_.ThresholdCircuits.Rates.andThen (p p' : Rates) : Rates where
  degree := p.degree
  gain := p.gain + p'.gain
  growth := p.growth + p'.growth
  blowup := p.blowup + 1 + p'.blowup
  overhead := max p.overhead p'.overhead + 2
  rounds := max p.rounds (p.growth + p'.rounds) + 1

/-- Shrink a formula, and then shrink each term. The excess of the first rounds is divided by the second gain. -/
theorem trans (h : Shrinks p) (h' : Shrinks p') (room : p.degree + p.blowup < p'.degree) :
    Shrinks (p.andThen p') := by
  intro δ hδ
  dsimp only [Rates.andThen] at hδ ⊢
  obtain ⟨R, h⟩ := h δ (by omega)
  obtain ⟨R', h'⟩ := h' (δ + p.growth) (by omega)
  have gain : (1 : ℝ) ≤ 2 ^ p'.gain := one_le_pow₀ one_le_two
  have overhead : (2 ^ p.overhead + (2 ^ p'.overhead + 2 ^ p'.overhead) : ℝ) ≤ 2 ^ (max p.overhead p'.overhead + 2) :=
    mod_cast add_le_two_pow le_rfl (add_le_two_pow (z := p'.overhead + 1) le_rfl le_rfl)
  refine ⟨(R.scale (2 ^ p'.gain)⁻¹ (by positivity)).append R',
    add_le_two_pow h.count_le h'.count_le (by dsimp only; omega), ?_, fun {Ω ι _ cells m f} small cheap fits => ?_⟩
  · have first := div_le_self (mul_nonneg R.total_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ (2 * δ))) gain
    have second := (R'.total_mul_le (show 2 * δ ≤ _ by omega)).trans h'.total_le
    rw [Rounds.append_total, Rounds.scale_total, add_mul, mul_assoc, inv_mul_eq_div]
    linarith [h.total_le, (by positivity : (0 : ℝ) ≤ 2 ^ p'.overhead)]
  dsimp only at fits ⊢
  refine (ExpandsInto.bind (ℓ := 2 ^ (δ + p.rounds)) (c' := mag (δ + p.growth + p'.rounds))
    (h.simplifies small cheap fits) le_rfl ?_).mono le_rfl (mul_le_mag le_rfl le_rfl) fun _ _ => id
  rintro κ G ⟨bounded, m₁, cheap₁, worst₁, target₁⟩
  have middle : m₁ + Fintype.card ι ≤ 2 ^ (p.blowup + 1) * (m + Fintype.card ι) := by
    have := Nat.le_mul_of_pos_left (m + Fintype.card ι) p.blowup.two_pow_pos
    rw [pow_succ', mul_assoc]
    omega
  refine ExpandsInto.mono (h'.simplifies (fun ω i => le_mag (small ω i)) cheap₁
    (middle.trans (mul_le_two_pow le_rfl fits))) le_rfl le_rfl ?_
  rintro κ' G' ⟨bounded', m₂, cheap₂, worst₂, target₂⟩
  refine ⟨(bounded.mono (le_mag le_rfl)).append ((bounded'.add (bounded_only_neg _ _)).mono
    (add_le_mag le_rfl (le_mag_of_le_two_pow le_rfl le_rfl))), m₂, cheap₂.mono (le_mag le_rfl) le_rfl, ?_, ?_⟩
  · exact worst₂.trans ((Nat.mul_le_mul_left _ middle).trans_eq (by ring))
  -- The weights of the later rounds are lowered by the logarithm of the number of earlier terms.
  have lowered := (R'.total_mul_le (show δ + p.rounds ≤ _ by omega)).trans h'.total_le
  have divided := div_le_div_of_nonneg_right target₁ (zero_le_one.trans gain)
  have cells₁ := div_le_self (by positivity : (0 : ℝ) ≤ 2 ^ p.overhead * (Fintype.card ι + 1)) gain
  have cells₂ := mul_le_mul_of_nonneg_right overhead (by positivity : (0 : ℝ) ≤ Fintype.card ι + 1)
  rw [add_div, add_div, div_div, ← pow_add] at divided
  rw [← R.scale_count (c := (2 ^ p'.gain)⁻¹) (by positivity), Rounds.append_excess, Rounds.scale_excess,
    Rounds.excess_add, Rounds.excess_only_weight, inv_mul_eq_div]
  push_cast
  linarith [(by positivity : (0 : ℝ) ≤ 2 ^ p'.overhead * Fintype.card ι)]

/-- Shrink `r + 1` times in a row. -/
theorem iterate (h : Shrinks p) (r k : ℕ) (room : k + r * (p.blowup + 1) ≤ p.degree) :
    Shrinks { degree := k, gain := (r + 1) * p.gain, growth := (r + 1) * p.growth, blowup := (r + 1) * (p.blowup + 1),
              overhead := p.overhead + 2 * r, rounds := p.rounds + r * (p.growth + 1) } := by
  induction r generalizing k with
  | zero => exact h.mono
  | succ r ih =>
    simp only [add_one_mul] at room ih ⊢
    have first : Shrinks { p with degree := k } := h.mono
    exact (first.trans (ih (k + (p.blowup + 1)) (by omega)) (by simp)).mono (by dsimp only [Rates.andThen]; omega)

end Shrinks

end ThresholdCircuits
