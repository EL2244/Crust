import ThreeXors.IndependentFactors.ShallowCircuit.MaskUnderTwoLabels

/-! # Quadratic generators

Definition 21.19. A quadratic generator outputs Y₀ + Σ_t Y_{t,0} · Y_{t,1}. The summand Y₀ and the factors are its
*roles*, and the table of each role is a sum of independent uniform *components*, each blind to a window. The generator
is secure if this output looks like a uniform table.

The rest of the folder proves that one with large windows is secure. The reduction (Section 21.6) starts in
`SettingAndInclusions` and ends in `PseudorandomnessFromHintProblem`. The choice of the windows (Section 21.7) starts in
`TemplateOfCodes` and ends in `GeneratorIsPseudorandom`. `WindowsAtPrescribedCut` builds the generator family of Section
21.8. -/

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys Classical

/-- A quadratic generator with the types `Pr`, one for each product, and the components `Co`. A component has a window
and a role `word`, which is either the summand Y₀ (`none`) or one factor of a product. -/
structure Quadratic (X Pr Co : Type) : Type where
  /-- The role of a component. -/
  word : Co → Option (Pr × Fin 2)
  /-- The window of a component. -/
  win : Co → Finset X

namespace Quadratic
variable {X Pr Co : Type} [Fintype Pr] [Fintype Co]

section Ring
variable {R R' : Type} [CommRing R] [CommRing R']

/-- The role sum: the sum of the components that have the role `o`. -/
noncomputable def total (word : Co → Option (Pr × Fin 2)) (t : Co → R) (o : Option (Pr × Fin 2)) : R :=
  ∑ γ with word γ = o, t γ

/-- The output Y₀ + Σ_t Y_{t,0} · Y_{t,1} of the generator on the components `t`. -/
noncomputable def value (word : Co → Option (Pr × Fin 2)) (t : Co → R) : R :=
  total word t none + ∑ π, total word t (some (π, 0)) * total word t (some (π, 1))

variable (word : Co → Option (Pr × Fin 2))

/-- The generator commutes with ring homomorphisms. -/
theorem map_value (f : R →+* R') (t : Co → R) : f (value word t) = value word fun γ => f (t γ) := by
  simp only [value, total, map_add, map_sum, map_mul]

/-- The generator acts on tables point by point. -/
theorem value_apply {Y : Type} (t : Co → Y → R) (y : Y) : value word t y = value word fun γ => t γ y :=
  map_value word (Pi.evalRingHom _ y) t

omit [Fintype Pr] in
theorem total_add (t t' : Co → R) (o) : total word (t + t') o = total word t o + total word t' o :=
  Finset.sum_add_distrib

end Ring

variable [Fintype X] [DecidableEq X] (q : Quadratic X Pr Co) {s : ℕ} {ε : ℝ}

/-- The generator is secure on `D`: on independent uniform components that are also blind to `D`, its output looks like
a uniform table blind to `D`. -/
def HoldsOn (D : Finset X) (s : ℕ) (ε : ℝ) : Prop :=
  (law fun t : ∀ γ, Bl (D ∪ q.win γ) => value q.word fun γ => (t γ : Table X)) ≈[s, ε]
    law fun t : Bl D => (t : Table X)

omit [Fintype Pr] [Fintype Co] in
/-- Uniform tables blind to given windows can be sampled as uniform tables that are read with the coordinates of the
windows set to zero. -/
theorem law_windows {ι β : Type} [Finite ι] (W : ι → Finset X) (Φ : (ι → Table X) → β) :
    (law fun t : ∀ i, Bl (W i) => Φ fun i => t i) = law fun t : ι → Table X => Φ fun i x => t i (zeroOn (W i) x) :=
  law_comp_congr (law_pi_congr fun i => law_comp_zeroOn (W i)).symm Φ

/-- **Lemma 21.20(a).** A secure generator is secure on every set `D`: set the coordinates in `D` to zero. -/
theorem HoldsOn.of_empty {q : Quadratic X Pr Co} (h : q.HoldsOn ∅ s ε) (D : Finset X) : q.HoldsOn D s ε := by
  have twice (W : Finset X) (x) : zeroOn (∅ ∪ W) (zeroOn D x) = zeroOn (D ∪ W) x := funext fun c => by
    by_cases c ∈ W <;> by_cases c ∈ D <;> simp [zeroOn, *]
  have := Indist.map_proj h (f := fun (T : Table X) x => T (zeroOn D x)) (by fun_prop)
  rw [law_windows, ← law_comp_zeroOn, law_map, law_map] at this
  rw [HoldsOn, law_windows, ← law_comp_zeroOn]
  convert this using 4 with t x t x
  · simp only [value_apply, twice]
  · simp [zeroOn]

end Quadratic

end Pke.IndependentFactors
