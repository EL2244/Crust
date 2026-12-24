import RangeAvoidance.Layers.Definitions

/-!
# What checksums are for

Arthur reads the checksums of two tables at one random position, and gets from them a fair sample of the places where
the tables differ, however few these are (Section 3.1).
-/

noncomputable section

namespace RangeAvoidance

open Complexity

variable {h : ℕ} {V : Type}

/-- A change of a table: its position, the old entry and the new one. -/
abbrev Change (h : ℕ) (V : Type) : Type := Str h × V × V

/-- A sample is a number `k` and a set of changes, each of which stands for `2 ^ k`. -/
abbrev Sample (h : ℕ) (V : Type) : Type := ℕ × Finset (Change h V)

open Classical in
/-- The positions at which two tables differ. -/
def differences (w w' : Str h → V) : Finset (Str h) := Finset.univ.filter fun a => w a ≠ w' a

/-- The sample estimates the sum of `g` over all changes from `w` to `w'`, with an error of at most `η` for each change. -/
def Sample.Estimates (S : Sample h V) (w w' : Str h → V) (g : Change h V → ℝ) (η : ℝ) : Prop :=
  |2 ^ S.1 * ∑ t ∈ S.2, g t - ∑ a ∈ differences w w', g (a, w a, w' a)| ≤ η * (differences w w').card

/-- Checksums of precision `1 / (q + 1)`, for tables with entries in `V`. -/
structure Checksums (h : ℕ) (V : Type) (q : ℕ) where
  width : ℕ
  sums : (Str h → V) → Str h → Str width
  sample : Str width → Str width → Sample h V
  fair : ∀ (w w' : Str h → V) (g : Change h V → ℝ), (∀ t, |g t| ≤ 1) →
    (unif (Str h)).pr (fun a => ¬(sample (sums w a) (sums w' a)).Estimates w w' g (1 / (q + 1))) ≤ 1 / 100

/-- The checksums are computed in layers, and the sample in polynomial time. -/
structure Checksums.Efficient {α : Type} (e : α → Tree) {h q : α → ℕ} {V : α → Type} [∀ p, Coded (V p)]
    (C : ∀ p, Checksums (h p) (V p) (q p)) : Prop where
  width : PTime e fun p => (C p).width
  sums : InLayers e fun p => (C p).sums
  sample : PTime (ext e fun p => Str (C p).width × Str (C p).width) fun x => (C x.1).sample x.2.1 x.2.2

end RangeAvoidance
