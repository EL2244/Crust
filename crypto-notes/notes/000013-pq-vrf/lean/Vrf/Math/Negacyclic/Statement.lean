import Vrf.Math.Ring
import Common.Tools.Product
/-! # Coefficients of A·x for a uniform matrix A over S[X]/(X^d + 1)

The facts on codes and floors that d-lattice uses in Lemmas 7 and 8 and Theorems 3 and 5. -/
noncomputable section
namespace Vrf.Math.Negacyclic
open Common Digest Vrf.Math.Ring Finset Classical
open scoped ENNReal
variable {d : ℕ} [NeZero d] {S ι ρ τ : Type} [CommRing S] [Fintype ι]

/-- Any `w` cyclically consecutive coefficients of a·x take all values as the row a varies. -/
def Onto (w : ℕ) (x : ι → Poly d S) : Prop :=
  ∀ (s : Fin d) (y : Poly d S), ∃ a : ι → Poly d S, ∀ j, (j - s).val < w → (∑ l, a l * x l) j = y j
/-- Distinct places (row, coefficient). Those of one row lie among `w` cyclically consecutive coefficients. -/
def Window (w : ℕ) (pl : τ → ρ × Fin d) : Prop :=
  pl.Injective ∧ ∀ r, ∃ s : Fin d, ∀ t, (pl t).1 = r → ((pl t).2 - s).val < w
/-- The coefficients of A·x at the places, plus an offset. -/
def pick (x : ι → Poly d S) (pl : τ → ρ × Fin d) (off : τ → S) (A : ρ → ι → Poly d S) : τ → S :=
  fun t => (∑ l, A (pl t).1 l * x l) (pl t).2 + off t
/-- A vector of integer elements modulo `q`. -/
abbrev red (q : ℕ) (x : ι → Poly d ℤ) : ι → Poly d (ZMod q) := fun l => cast (ZMod q) (x l)

/-! ## Laws -/
/-- For a uniform matrix the picked coefficients are uniform, so they lie in given sets with the product of the shares. -/
def Uniform : Prop := ∀ (d : ℕ) [NeZero d] (S ι ρ τ : Type) [CommRing S] [Fintype S] [Fintype ι] [Fintype ρ] [Fintype τ]
  [DecidableEq ι] [DecidableEq ρ] [DecidableEq τ] (w : ℕ) (x : ι → Poly d S) (pl : τ → ρ × Fin d) (off : τ → S), Onto w x → Window w pl →
    (unif (ρ → ι → Poly d S)).map (pick x pl off) = unif (τ → S) ∧
    ∀ T : τ → Finset S, (unif (ρ → ι → Poly d S)).toOuterMeasure {A | ∀ t, pick x pl off A t ∈ T t} =
      ∏ t, (#(T t) : ℝ≥0∞) / Fintype.card S

/-! ## A prime modulus -/
/-- The norm of x is at most |x|₂^d. If that is below q^(κ+1), the annihilator of x modulo q has dimension at most κ. -/
def Annihilator : Prop := ∀ (d : ℕ) [Pow2 d] (q κ : ℕ) [Fact q.Prime] (x : Poly d ℤ), x ≠ 0 →
  (∑ j, x j ^ 2) ^ d < (q : ℤ) ^ (2 * (κ + 1)) →
    Module.finrank (ZMod q) (LinearMap.ker (LinearMap.mulLeft (ZMod q) (cast (ZMod q) x))) ≤ κ
/-- One such entry makes windows of width d - κ onto. -/
def Short : Prop := ∀ (d : ℕ) [Pow2 d] (q κ w : ℕ) (ι : Type) [Fintype ι] (x : ι → Poly d ℤ) (l : ι), q.Prime → x l ≠ 0 →
  (∑ j, x l j ^ 2) ^ d < (q : ℤ) ^ (2 * (κ + 1)) → w + κ ≤ d → Onto w (red q x)
/-- An entry that is an integer prime to the modulus makes whole rows onto. -/
def Scalar : Prop := ∀ (d : ℕ) [NeZero d] (q w : ℕ) (ι : Type) [Fintype ι] (x : ι → Poly d ℤ) (l : ι) (c : ℤ),
  x l = c → IsCoprime c q → Onto w (red q x)
/-- The prime of category 1, and that of categories 3 and 5. -/
abbrev q1 : ℕ := 2 ^ 48 - 5 * 2 ^ 27 + 1
abbrev q3 : ℕ := 2 ^ 52 - 15 * 2 ^ 29 + 1
def Primes : Prop := q1.Prime ∧ q3.Prime ∧ q1 ≡ 1 [MOD 4 * 2 ^ 25] ∧ q3 ≡ 1 [MOD 4 * 2 ^ 27]
/-- At d = 256, a nonzero entry of size at most p = (q - 1)/Δ serves for every width up to `W` (the page uses 64), and
`W` is the most that the bound on the norm gives. -/
def Sized (q Δ W : ℕ) : Prop :=
  (∀ (ι : Type) [Fintype ι] (x : ι → Poly 256 ℤ) (l : ι), x l ≠ 0 → (∀ j, |x l j| ≤ ((q - 1) / Δ : ℕ)) →
    ∀ w ≤ W, Onto w (red q x)) ∧
  IsLeast {κ | (256 * ((q - 1) / Δ) ^ 2) ^ 256 < q ^ (2 * (κ + 1))} (256 - W)
def Widths : Prop := Sized q1 (2 ^ 25) 113 ∧ Sized q3 (2 ^ 27) 114

/-! ## Floors -/
/-- The differences of two residues whose floors ⌊·/Δ⌋ agree, and agree modulo 4. -/
def sameFloor (q Δ : ℕ) : Set (ZMod q) := {y | ∃ φ φ' : ZMod q, φ.val / Δ = φ'.val / Δ ∧ y = φ - φ'}
def sameFloor4 (q Δ : ℕ) : Set (ZMod q) := {y | ∃ φ φ' : ZMod q, φ.val / Δ % 4 = φ'.val / Δ % 4 ∧ y = φ - φ'}
def Floors : Prop := ∀ (q Δ : ℕ) [NeZero q], 0 < Δ →
  (unif (ZMod q)).toOuterMeasure (sameFloor q Δ) ≤ (2 * Δ - 1 : ℕ) / q ∧
  ((2 * Δ - 1 : ℕ) / q : ℝ≥0∞) ≤ 2 / ((q - 1) / Δ : ℕ) ∧
  (q ≡ 1 [MOD 4 * Δ] → (unif (ZMod q)).toOuterMeasure (sameFloor4 q Δ) ≤ (q + 1) / (2 * q) ∧
    (50 < q → ((q + 1) / (2 * q) : ℝ≥0∞) < 51 / 100))
/-- Two families of residues that differ by A·x plus an offset have the same floors at all the places with chance at most
(2/p)^places, and the same floors modulo 4 with chance at most 0.51^places. -/
def Agree : Prop := ∀ (d : ℕ) [NeZero d] (q Δ : ℕ) [NeZero q] (ι ρ τ : Type) [Fintype ι] [Fintype ρ] [Fintype τ]
  [DecidableEq ι] [DecidableEq ρ] (w : ℕ) (x : ι → Poly d (ZMod q)) (pl : τ → ρ × Fin d) (off : τ → ZMod q) (φ φ' : (ρ → ι → Poly d (ZMod q)) → τ → ZMod q),
  0 < Δ → Onto w x → Window w pl → (∀ A, φ A - φ' A = pick x pl off A) →
    (unif _).toOuterMeasure {A | ∀ t, (φ A t).val / Δ = (φ' A t).val / Δ} ≤ (2 / ((q - 1) / Δ : ℕ)) ^ Fintype.card τ ∧
    (q ≡ 1 [MOD 4 * Δ] → 50 < q →
      (unif _).toOuterMeasure {A | ∀ t, (φ A t).val / Δ % 4 = (φ' A t).val / Δ % 4} ≤ (51 / 100) ^ Fintype.card τ)

/-! ## A power of two -/
/-- Every entry is divisible by (1 + X)^(d - m + 1) modulo 2. -/
def Deep (m : ℕ) (k : ι → Poly d ℤ) : Prop := ∀ l, (1 + X) ^ (d + 1 - m) ∣ cast (ZMod 2) (k l)
/-- Otherwise windows of width m are onto modulo 2^e. -/
def Scalars : Prop := ∀ (d : ℕ) [Pow2 d] (e m : ℕ) (ι : Type) [Fintype ι] (k : ι → Poly d ℤ), ¬ Deep m k → Onto m (red (2 ^ e) k)
/-- So coefficients 0 to m - 1 of b·k are uniform for uniform b. -/
def Dot : Prop := ∀ (d : ℕ) [Pow2 d] (e m : ℕ) (hm : m ≤ d) (ι : Type) [Fintype ι] [DecidableEq ι] (k : ι → Poly d ℤ),
  ¬ Deep m k → (unif (ι → Poly d (ZMod (2 ^ e)))).map (fun b (i : Fin m) => (∑ l, b l * red (2 ^ e) k l) (i.castLE hm)) =
    unif (Fin m → ZMod (2 ^ e))
/-- Elements with independent coefficients. -/
def indep (μ : ι → Fin d → PMF ℤ) : PMF (ι → Poly d ℤ) := Subgaussian.pi fun l => Subgaussian.pi (μ l)
/-- If no coefficient has one parity with chance above r, the exception has chance at most (2^(m-1)·r^d)^entries. -/
def Exception : Prop := ∀ (d : ℕ) [Pow2 d] (m : ℕ) (ι : Type) [Fintype ι] (μ : ι → Fin d → PMF ℤ) (r : ℝ≥0∞),
  (∀ l j (b : ZMod 2), (μ l j).toOuterMeasure {z | (z : ZMod 2) = b} ≤ r) →
    (indep μ).toOuterMeasure {k | Deep m k} ≤ (2 ^ (m - 1) * r ^ d) ^ Fintype.card ι
/-- The chance of the exception for n uniform ternary elements at d = 256. -/
def deep (n m : ℕ) : ℝ≥0∞ := (indep fun (_ : Fin n) (_ : Fin 256) => interval (-1) 2).toOuterMeasure {k | Deep m k}
/-- Categories 1, 3 and 5, the set of section 9, and one bound for all. -/
def Ternary : Prop := deep 36 4 < 2⁻¹ ^ 5283 ∧ deep 48 8 < 2⁻¹ ^ 6852 ∧ deep 63 8 < 2⁻¹ ^ 8993 ∧ deep 44 4 < 2⁻¹ ^ 6457 ∧
  ∀ n ≥ 36, ∀ m ≤ 8, deep n m < 2⁻¹ ^ 5000
/-- One coefficient of a·x modulo 2^e, for x nonzero modulo 2^(i+1): it reaches every multiple of 2^i, so for a uniform row
its law does not change under a shift by one. -/
def OneScalar : Prop := ∀ (d : ℕ) [NeZero d] (e i : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (x : ι → Poly d ℤ) (c : Fin d)
  (off t : ZMod (2 ^ e)), red (2 ^ (i + 1)) x ≠ 0 →
    (∃ a : ι → Poly d (ZMod (2 ^ e)), (∑ l, a l * red (2 ^ e) x l) c = 2 ^ i * t) ∧
    let law := (unif (ι → Poly d (ZMod (2 ^ e)))).map fun a => (∑ l, a l * red (2 ^ e) x l) c + off
    law.map (· + 2 ^ i * t) = law
end Vrf.Math.Negacyclic
