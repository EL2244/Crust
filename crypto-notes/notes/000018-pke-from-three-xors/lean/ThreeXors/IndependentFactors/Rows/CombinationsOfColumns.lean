import ThreeXors.Background.Probability.UniformOnSubspace
import ThreeXors.ThinTables.Tables.RestrictionToPublicSet

/-! # Random combinations of uniform columns

The notions of Section 16.5, in an abstract form. A column is the tuple of the coefficients of several forms at one
wire. The goal, `Columns.Comb`, is that a sample plus a random combination of uniform columns looks uniform even given
the columns. A `Columns.Embedding` is a reduction that writes such a sample as a combination in which one multiplier is
a hidden bit. Proposition 16.22 is split at this point: `EmbeddingIntoColumns` builds an embedding, and
`HidingByRandomCombinations` derives the goal from it.

All tables may be restricted to a public set with indicator `A k` (`onSet`). For rows that set is everything. -/

open scoped Classical

noncomputable section

namespace Pke.Keys

/-- A random circuit of size `Z` predicts the bit `x i` from a random instance `y i ξ`, with advantage `η` for every
`i`. -/
def Predicted {I Ξ Y : Type} [Finite Ξ] [Nonempty Ξ] [Bits Y] (y : I → Ξ → Y) (x : I → F2) (Z : ℕ) (η : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Finite Ω) (_ : Nonempty Ω) (S : Ω → Y → F2), (∀ ω, HasCirc (S ω) Z) ∧
    ∀ i, 1 / 2 + η ≤ (unif (Ω × Ξ)).pr fun p => S p.1 (y i p.2) = x i

/-- The spaces of a combination Σ γ_w T_w. The multiplier γ_w lies in `coeff w`, the column T_w in `range w` and their
product in `space`. The column `main`, whose multiplier will be the hidden bit, ranges over all of `space`. -/
structure Columns (R M W : Type) [AddCommGroup R] [Module F2 R] [AddCommGroup M] [Module F2 M] [SMul R M] : Type where
  /-- The space of the sample and of the combination. -/
  space : Submodule F2 M
  /-- The space of the multiplier of each column. -/
  coeff : W → Submodule F2 R
  /-- The space of each column. -/
  range : W → Submodule F2 M
  /-- The column whose multiplier is the hidden bit. -/
  main : W
  smul_mem : ∀ w, ∀ a ∈ coeff w, ∀ v ∈ range w, a • v ∈ space
  range_main : range main = space

/-- The combination of the columns `T` with the multipliers `γ`. -/
def comb {R M W : Type} [Fintype W] [AddCommMonoid M] [SMul R M] (γ : W → R) (T : W → M) : M := ∑ w, γ w • T w

/-- The columns, their multipliers and one more of each have at most `σ` bits in all, with a bit to spare for each. This
bounds the size of the circuits that combine them. -/
def Width (R M W : Type) [Bits R] [Bits M] [Fintype W] (σ : ℕ) : Prop :=
  (Fintype.card W + 1) * (len M + len R + 1) ≤ σ

section Comb
variable {α R M W : Type} [Fintype W] [CommRing R] [AddCommGroup M] [Module R M]

theorem smul_comb (a : R) (γ : W → R) (T : W → M) : a • comb γ T = comb γ (a • T) := by
  simp only [comb, Finset.smul_sum, Pi.smul_apply, smul_comm a]

theorem comb_add_left (γ γ' : W → R) (T : W → M) : comb (γ + γ') T = comb γ T + comb γ' T := by
  simp only [comb, Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- Adding `v` to one column changes the combination by `v` times the multiplier of that column. -/
theorem comb_add_single [DecidableEq W] (γ : W → R) (T : W → M) (w : W) (v : M) :
    comb γ (T + Pi.single w v) = comb γ T + γ w • v := by
  simp [comb, Finset.sum_add_distrib, Pi.single_apply]

variable [Bits α] [Bits R] [Bits M] [LinearBits M] [Pointwise R M] {σ : ℕ}

/-- A combination with fixed multipliers takes one gate for each bit of each column. -/
theorem hasCirc_const_comb (γ : W → R) {T : α → W → M} (hT : IsProj T) :
    HasCirc (fun x => comb γ (T x)) (Fintype.card W * len M) :=
  (HasCirc.sum Finset.univ fun w _ => (isProj_const_smul (γ w) ((IsProj.apply w).comp hT)).hasCirc (s := 0)).mono
    (by simp)

omit [CommRing R] [AddCommGroup M] [Module R M] [LinearBits M] [Pointwise R M] in
/-- The bound `Width`, multiplied out. -/
theorem Width.add_le (h : Width R M W σ) :
    Fintype.card W * len M + Fintype.card W * (len R + 1) + len M + len R + 1 ≤ σ :=
  le_of_eq_of_le (by ring) h

end Comb

namespace Columns
variable {R M W K K' : Type} [CommRing R] [Module F2 R] [Finite R] [AddCommGroup M] [Module F2 M] [Module R M]
  [Finite M] [Fintype W] [Bits M] [Finite K] [Nonempty K] [Bits K] (C : Columns R M W)

/-- The space of all families of multipliers. -/
abbrev coeffs : Submodule F2 (W → R) := .pi Set.univ C.coeff

/-- The space of all families of columns. -/
abbrev ranges : Submodule F2 (W → M) := .pi Set.univ C.range

/-- The conclusion of Proposition 16.22: a sample of `D` plus a random combination of uniform columns looks uniform,
even given the columns. -/
def Comb (D : Law M) (A : K → R) (s : ℕ) (ε : ℝ) : Prop :=
  onSet A ((unifOn C.ranges).bind fun T => D.bind fun d => (unifOn C.coeffs).map fun γ => (T, d + comb γ T)) ≈[s, ε]
    onSet A ((unifOn C.ranges).prod (unifOn C.space))

/-- A reduction of size `Z₀`, with coins `Θ`, that maps an instance `y i ξ` to columns and a constant term. The unknown
multipliers `value`, whose main one is the bit `x i`, combine them into what looks like a sample of `D`, and next to
that sample the columns look uniform. -/
structure Embedding (D : Law M) (A : K → R) {I Ξ Y : Type} [Finite Ξ] [Nonempty Ξ] [Bits Y] (y : I → Ξ → Y)
    (x : I → F2) (Θ : Type) [Finite Θ] [Nonempty Θ] (Z₀ S : ℕ) (ε : ℝ) : Type where
  /-- The columns that the reduction computes. -/
  cols : Θ → Y → W → M
  /-- The constant term that the reduction computes. -/
  const : Θ → Y → M
  /-- The values of the wires, which the reduction does not know. -/
  value : I → Ξ → Θ → W → R
  circ : ∀ θ, HasCirc (fun u => (cols θ u, const θ u)) Z₀
  value_mem : ∀ i ξ θ w, value i ξ θ w ∈ C.coeff w
  value_main : ∀ i ξ θ, value i ξ θ C.main = x i • (1 : R)
  /-- The columns look uniform and independent of the true combination, which looks like a sample of `D`. -/
  hidden : ∀ i, onSet A (law fun p : Ξ × Θ =>
      (cols p.2 (y i p.1), const p.2 (y i p.1) + comb (value i p.1 p.2) (cols p.2 (y i p.1)))) ≈[S, ε]
    onSet A ((unifOn C.ranges).prod D)

end Columns

end Pke.Keys
