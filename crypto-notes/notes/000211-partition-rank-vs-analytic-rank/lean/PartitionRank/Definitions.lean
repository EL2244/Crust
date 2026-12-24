import Mathlib

/-!
# Two ranks of a multilinear form

A form is a `MultilinearMap K V K`. Its arguments are indexed by `ι`, and the `i`-th one is a vector of the space `V i`
over the field `K`. For a tuple `x` of arguments, `S.restrict x` is the paper's `x_S`. On a finite type, `𝔼 x, f x` is
the mean of `f`, and `dens {x | E x}` is the probability of the event `E` at a uniform point.
-/

noncomputable section

namespace PartitionRank

open Finset ComplexConjugate
open scoped BigOperators

variable {ι : Type} [DecidableEq ι] [Fintype ι] {K : Type} [Field K]
  {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]

/-! ## Partition rank -/

/-- A product splits the arguments into two nonempty groups, and multiplies a multilinear form in one group by a
multilinear form in the other. -/
def IsProduct (P : (∀ i, V i) → K) : Prop :=
  ∃ (S : Finset ι) (a : MultilinearMap K (fun i : ↥S => V i) K) (b : MultilinearMap K (fun i : ↥Sᶜ => V i) K),
    S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ x, P x = a (S.restrict x) * b (Sᶜ.restrict x)

/-- `T` is a sum of `m` products. Each of them may split the arguments in its own way. -/
def IsSumOfProducts (T : (∀ i, V i) → K) (m : ℕ) : Prop :=
  ∃ P : Fin m → (∀ i, V i) → K, (∀ j, IsProduct (P j)) ∧ ∀ x, T x = ∑ j, P j x

/-- The partition rank: the least number of products that add up to `T`. There is such a number for every form in two
or more arguments on finite-dimensional spaces over a finite field, by `PartitionRankIsAttained`. -/
def prank (T : MultilinearMap K V K) : ℕ := sInf {m | IsSumOfProducts T m}

/-! ## Analytic rank

Over a finite field, a space is finite-dimensional exactly when it is finite. -/

variable [Fintype K] [∀ i, Fintype (V i)]

open scoped Classical in
/-- The bias: how much more often `T` takes the value `0` than the value `1`. This agrees with both of the usual
definitions, by `BiasFormulas`. -/
def bias (T : MultilinearMap K V K) : ℝ := (dens {x | T x = 0} : ℝ) - (dens {x | T x = 1} : ℝ)

/-- The analytic rank: the real number `r` such that the bias is `q ^ (-r)`, where the field has `q` elements. -/
def arank (T : MultilinearMap K V K) : ℝ := -Real.logb (Fintype.card K) (bias T)

/-! ## For the consequences -/

/-- The direct sum of forms is their sum on disjoint sets of variables: `T j` reads the `j`-th block of each
argument. -/
def directSum {m : ℕ} {V : Fin m → ι → Type} [∀ j i, AddCommGroup (V j i)] [∀ j i, Module K (V j i)]
    (T : ∀ j, MultilinearMap K (V j) K) : MultilinearMap K (fun i => ∀ j, V j i) K :=
  ∑ j, (T j).compLinearMap fun _ => LinearMap.proj j

/-- The polynomial `P` is a sum of `m` products of two homogeneous polynomials whose degrees are less than `k` and add
up to `k`. The least such `m` is known as the strength, or Schmidt rank. -/
def IsSumOfLowerProducts {n : ℕ} (k : ℕ) (P : MvPolynomial (Fin n) K) (m : ℕ) : Prop :=
  ∃ A B : Fin m → MvPolynomial (Fin n) K,
    (∀ j, ∃ a < k, ∃ b < k, a + b = k ∧ (A j).IsHomogeneous a ∧ (B j).IsHomogeneous b) ∧ P = ∑ j, A j * B j

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- The mean of `f` after `k` multiplicative derivatives in independent random directions. -/
def gowersMean : ℕ → (G → ℂ) → ℂ
  | 0, f => 𝔼 x, f x
  | k + 1, f => 𝔼 y, gowersMean k fun x => f (x + y) * conj (f x)

/-- The Gowers `U^k` norm. For `k ≥ 1` the mean is real and nonnegative, so taking its absolute value changes nothing.
This agrees with the definition by cubes and with the paper's formula, by `GowersFormulas`. -/
def gowersNorm (k : ℕ) (f : G → ℂ) : ℝ := ‖gowersMean k f‖ ^ ((2 : ℝ) ^ k)⁻¹

end PartitionRank
