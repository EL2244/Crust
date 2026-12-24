import Digest.Ring
import Common.Prog
/-! # A uniform row against a fixed short vector (Lemma 1 of designs/d-lattice/proofs.md)

The ring is `ℤ[X]/(X^d + 1)` with `d` a power of two, and the modulus `q ≥ 1` is arbitrary. The vector `x` and the
offset `o` are fixed; the row `a` is uniform modulo `q`. -/
noncomputable section
namespace Vrf.Torus
open Digest Finset

/-- The chance of `E` under the uniform law. -/
def chance {α : Type} [Fintype α] [Nonempty α] (E : Set α) : ℝ :=
  ((PMF.uniformOfFintype α).toOuterMeasure E).toReal

instance {d : ℕ} {α : Type} [AddCommGroup α] : Nonempty (Poly d α) := ⟨0⟩

variable {d q : ℕ} [NeZero d] {ι : Type} [Fintype ι]

/-- The product `a·x` of a row modulo `q` with an integral vector. -/
def dot (a : ι → Poly d (ZMod q)) (x : ι → Poly d ℤ) : Poly d (ZMod q) :=
  ∑ l, a l * Digest.Poly.map (Int.castRingHom (ZMod q)) (x l)
/-- The sum of the sizes of the coefficients. -/
def l1 (f : Poly d ℤ) : ℤ := ∑ v, |f v|
/-- Each coefficient `u ∈ s` of `y` is among the `W u` residues from `lo u` on. -/
def InCells (s : Finset (Fin d)) (lo : Fin d → ZMod q) (W : Fin d → ℕ) (y : Poly d (ZMod q)) : Prop :=
  ∀ u ∈ s, ∃ j : ℕ, j < W u ∧ y u = lo u + j
/-- `|y| ≤ E`: each coefficient of the centred residue is at most `E` in size. -/
def Small (E : ℝ) (y : Poly d (ZMod q)) : Prop := ∀ u, |((y u).valMinAbs : ℝ)| ≤ E
/-- The tail condition on the factor `b`: `2d·exp(-6b²/d) ≤ 1/2`. -/
def Factor (d : ℕ) (b : ℝ) : Prop := 0 ≤ b ∧ 2 * d * Real.exp (-6 * b ^ 2 / d) ≤ 1 / 2

/-- Worst-case form: cells of `W u` residues are met with chance at most `∏ (W u - 1 + |x_l|₁)/q`, for each nonzero
entry `x_l`. -/
def Cells : Prop := ∀ (d k q : ℕ) [NeZero d] [NeZero q] (ι : Type) [Fintype ι] [DecidableEq ι], d = 2 ^ k →
  ∀ (x : ι → Poly d ℤ) (l : ι), x l ≠ 0 → ∀ (o : Poly d (ZMod q)) s lo W,
    chance {a : ι → Poly d (ZMod q) | InCells s lo W (o + dot a x)} ≤ ∏ u ∈ s, ((W u : ℝ) - 1 + l1 (x l)) / q

/-- Subgaussian form for cells of at least one residue: the chance is at most `2·∏ (W u - 1 + 2bX)/q`. -/
def CellsTail : Prop := ∀ (d k q : ℕ) [NeZero d] [NeZero q] (ι : Type) [Fintype ι] [DecidableEq ι], d = 2 ^ k →
  ∀ (b X : ℝ), Factor d b → ∀ x : ι → Poly d ℤ, x ≠ 0 → (∀ l v, |(x l v : ℝ)| ≤ X) →
  ∀ (o : Poly d (ZMod q)) s lo W, (∀ u ∈ s, 0 < W u) →
    chance {a : ι → Poly d (ZMod q) | InCells s lo W (o + dot a x)} ≤ 2 * ∏ u ∈ s, ((W u : ℝ) - 1 + 2 * b * X) / q

/-- Subgaussian form: `|o + a·x| ≤ E` has chance at most `2((2E + 2bX)/q)^d`. -/
def Cube : Prop := ∀ (d k q : ℕ) [NeZero d] [NeZero q] (ι : Type) [Fintype ι] [DecidableEq ι], d = 2 ^ k →
  ∀ (b X E : ℝ), Factor d b → 0 ≤ E → ∀ x : ι → Poly d ℤ, x ≠ 0 → (∀ l v, |(x l v : ℝ)| ≤ X) →
  ∀ o : Poly d (ZMod q),
    chance {a : ι → Poly d (ZMod q) | Small E (o + dot a x)} ≤ 2 * ((2 * E + 2 * b * X) / q) ^ d

/-- The same for a matrix of independent rows. -/
def CubeRows : Prop := ∀ (d k q : ℕ) [NeZero d] [NeZero q] (ρ ι : Type) [Fintype ρ] [DecidableEq ρ] [Fintype ι]
  [DecidableEq ι], d = 2 ^ k →
  ∀ (b X E : ℝ), Factor d b → 0 ≤ E → ∀ x : ι → Poly d ℤ, x ≠ 0 → (∀ l v, |(x l v : ℝ)| ≤ X) →
  ∀ o : ρ → Poly d (ZMod q),
    chance {A : ρ → ι → Poly d (ZMod q) | ∀ r, Small E (o r + dot (A r) x)} ≤
      (2 * ((2 * E + 2 * b * X) / q) ^ d) ^ Fintype.card ρ

/-- The worst-case form for a matrix of independent rows. -/
def CellsRows : Prop := ∀ (d k q : ℕ) [NeZero d] [NeZero q] (ρ ι : Type) [Fintype ρ] [DecidableEq ρ] [Fintype ι]
  [DecidableEq ι], d = 2 ^ k →
  ∀ (x : ι → Poly d ℤ) (l : ι), x l ≠ 0 →
  ∀ (o : ρ → Poly d (ZMod q)) (s : ρ → _) (lo : ρ → _) (W : ρ → _),
    chance {A : ρ → ι → Poly d (ZMod q) | ∀ r, InCells (s r) (lo r) (W r) (o r + dot (A r) x)} ≤
      ∏ r, ∏ u ∈ s r, ((W r u : ℝ) - 1 + l1 (x l)) / q

/-- Lemma 1 as on the page, at `d = 256` with `b = 17.5`, for `m` independent rows (the page has one). -/
def Lemma1 : Prop := ∀ (q m n : ℕ) [NeZero q] (X E : ℝ), 0 ≤ E → ∀ x : Fin n → Poly 256 ℤ, x ≠ 0 →
  (∀ l v, |(x l v : ℝ)| ≤ X) →
    chance {A : Fin m → Fin n → Poly 256 (ZMod q) | ∀ r, Small E (dot (A r) x)} ≤
      (2 * ((2 * E + 35 * X) / q) ^ 256) ^ m
end Vrf.Torus
