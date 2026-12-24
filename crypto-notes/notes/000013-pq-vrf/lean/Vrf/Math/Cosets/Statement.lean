import Common.Prog
import Vrf.Math.Ring
/-! # Uniform rows modulo a power of two

The ring is R = (Z/q)[X]/(X^d + 1), with d and q powers of two. A matrix A over R is uniform, and x is a fixed vector with
integer coefficients. The statements say on which cosets A·x is uniform, and bound the chance that it falls in a box.
Lemmas and theorems are those of designs/d-lattice/proofs.md. -/
noncomputable section
namespace Vrf.Math.Cosets
open Common Digest Vrf.Math.Ring
open scoped ENNReal
variable {d q : ℕ} {ι κ : Type}

/-- Some coefficient of some entry is not a multiple of `m`. -/
def Nonzero (m : ℕ) (x : ι → Poly d ℤ) : Prop := ∃ l u, ¬ (m : ℤ) ∣ x l u
/-- A matrix over R, with rows `κ` and columns `ι`. -/
abbrev Mat (κ ι : Type) (d q : ℕ) := κ → ι → Poly d (ZMod q)
/-- A·x modulo q. -/
def app [NeZero d] [Fintype ι] (A : Mat κ ι d q) (x : ι → Poly d ℤ) : κ → Poly d (ZMod q) :=
  fun i => ∑ l, A i l * cast (ZMod q) (x l)
/-- A modulo `m`. -/
def low (m : ℕ) (A : Mat κ ι d q) : κ → ι → Fin d → ℕ := fun i l u => (A i l u).val % m
/-- What Theorem 5 conditions on: A modulo `m`, and c·t + A·z. -/
def view [NeZero d] [Fintype ι] (m : ℕ) (c : Poly d ℤ) (z : ι → Poly d ℤ) (t : κ → Poly d (ZMod q)) (A : Mat κ ι d q) :=
  (low m A, fun i => cast (ZMod q) c * t i + app A z i)
/-- The largest share that `S` has of a coset of m·(Z/q). -/
def share [NeZero q] (m : ℕ) (S : Set (ZMod q)) : ℝ≥0∞ := ⨆ r, (unif (ZMod q)).toOuterMeasure {y | r + m * y ∈ S}
/-- The residues of the `w` integers from `lo` on. -/
def interval (q : ℕ) (lo : ℤ) (w : ℕ) : Set (ZMod q) := {y | ∃ n : ℤ, lo ≤ n ∧ n < lo + w ∧ y = n}
/-- Some entry is not a multiple of (1 + X)^j modulo q. -/
def Shallow [NeZero d] (q j : ℕ) (x : ι → Poly d ℤ) : Prop := ∃ l, ¬ (1 + X) ^ j ∣ cast (ZMod q) (x l)
/-- Coefficient `a + u`, one of the `m` from `a` on. -/
def place {a m : ℕ} (h : a + m ≤ d) (u : Fin m) : Fin d := ⟨a + u, by omega⟩

variable (d q ι κ) [Pow2 d] [Pow2 q] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-! ## The ring -/
/-- 2 is a unit times (1 + X)^d. -/
def Two : Prop := 1 < d → ∃ u : (Poly d (ZMod q))ˣ, (2 : Poly d (ZMod q)) = (u : Poly d (ZMod q)) * (1 + X) ^ d
/-- Every ideal is a power of (1 + X). -/
def Ideals : Prop := 1 < d → ∀ I : Ideal (Poly d (ZMod q)), ∃ j, I = Ideal.span {(1 + X) ^ j}
/-- If x is nonzero modulo 2^s, the ideal of its entries contains 2^s. -/
def Contains : Prop := ∀ (s : ℕ) (x : ι → Poly d ℤ), Nonzero (2 ^ s) x → ∃ g : ι → Poly d (ZMod q), ∑ l, g l * cast (ZMod q) (x l) = 2 ^ s

/-! ## Lemma 7 -/
/-- The law of A·x does not change when any element of 2^s·R is added to each row. -/
def Invariant : Prop := ∀ (s : ℕ) (x : ι → Poly d ℤ), Nonzero (2 ^ s) x → ∀ y : κ → Poly d (ZMod q),
  (unif (Mat κ ι d q)).map (fun A i => app A x i + 2 ^ s * y i) = (unif (Mat κ ι d q)).map (app · x)
/-- The chance that each coefficient of o + A·x lies in its set. -/
def Box : Prop := ∀ (s : ℕ) (x : ι → Poly d ℤ), Nonzero (2 ^ s) x → ∀ (o : κ → Poly d (ZMod q)) (S : κ → Fin d → Set (ZMod q)),
  (unif (Mat κ ι d q)).toOuterMeasure {A | ∀ i u, (o i + app A x i) u ∈ S i u} ≤ ∏ i, ∏ u, share (2 ^ s) (S i u)
/-- The same for one row. -/
def BoxRow : Prop := ∀ (s : ℕ) (x : ι → Poly d ℤ), Nonzero (2 ^ s) x → ∀ (o : Poly d (ZMod q)) (S : Fin d → Set (ZMod q)),
  (unif (ι → Poly d (ZMod q))).toOuterMeasure {a | ∀ u, (o + ∑ l, a l * cast (ZMod q) (x l)) u ∈ S u} ≤ ∏ u, share (2 ^ s) (S u)
/-- Of the `n` residues in a coset of m·(Z/mn), an interval of `w` residues holds at most ⌈w/m⌉. -/
def Interval : Prop := ∀ (m n : ℕ) [NeZero (m * n)] (lo : ℤ) (w : ℕ), share m (interval (m * n) lo w) ≤ (w ⌈/⌉ m : ℕ) / n

/-! ## Theorem 5 -/
/-- Let c be nonzero modulo 2^r, and t and A uniform. Given A modulo 2^r and c·t + A·z, the law of A·x does not change when
any element of 2^(s + r)·R is added to each row. Theorem 5 has r = 1. -/
def Given : Prop := ∀ (r s : ℕ) (c : Poly d ℤ) (z x : ι → Poly d ℤ), (∃ u, ¬ 2 ^ r ∣ c u) → Nonzero (2 ^ s) x → ∀ y : κ → Poly d (ZMod q),
  (unif ((κ → Poly d (ZMod q)) × Mat κ ι d q)).map (fun K => (view (2 ^ r) c z K.1 K.2, fun i => app K.2 x i + 2 ^ (s + r) * y i)) =
    (unif ((κ → Poly d (ZMod q)) × Mat κ ι d q)).map fun K => (view (2 ^ r) c z K.1 K.2, app K.2 x)
/-- The chance that each coefficient of A·x lies in its set, where the sets may depend on that view. -/
def GivenBox : Prop := ∀ (r s : ℕ) (c : Poly d ℤ) (z x : ι → Poly d ℤ), (∃ u, ¬ 2 ^ r ∣ c u) → Nonzero (2 ^ s) x →
  ∀ (S : (κ → ι → Fin d → ℕ) × (κ → Poly d (ZMod q)) → κ → Fin d → Set (ZMod q)) (ρ : κ → Fin d → ℝ≥0∞),
    (∀ v i u, share (2 ^ (s + r)) (S v i u) ≤ ρ i u) →
    (unif ((κ → Poly d (ZMod q)) × Mat κ ι d q)).toOuterMeasure {K | ∀ i u, app K.2 x i u ∈ S (view (2 ^ r) c z K.1 K.2) i u} ≤ ∏ i, ∏ u, ρ i u

/-! ## Lemma 8 -/
/-- A character that is not trivial on 2^s·R^κ has mean 0 at A·x. -/
def Character : Prop := ∀ (s : ℕ) (x : ι → Poly d ℤ), Nonzero (2 ^ s) x → ∀ χ : AddChar (κ → Poly d (ZMod q)) ℂ,
  (∃ y : κ → Poly d (ZMod q), χ (fun i => 2 ^ s * y i) ≠ 1) → ∑ A : Mat κ ι d q, χ (app A x) = 0
/-- The same for a character read on chosen coefficients of chosen rows. Lemma 8 has s = 2. -/
def Places : Prop := ∀ (s : ℕ) (x : ι → Poly d ℤ), Nonzero (2 ^ s) x → ∀ (τ : Type) (π : τ → κ × Fin d), π.Injective →
  ∀ χ : AddChar (τ → ZMod q) ℂ, (∃ w : τ → ZMod q, χ (fun j => 2 ^ s * w j) ≠ 1) →
    ∑ A : Mat κ ι d q, χ (fun j => app A x (π j).1 (π j).2) = 0
/-- One coefficient gains a bit: x is nonzero modulo 2^(s + 1), and the character is not trivial on 2^s·(Z/q). Lemma 8 has
s = 1 for a scalar of Dot. -/
def Scalar : Prop := ∀ (s : ℕ) (x : ι → Poly d ℤ), Nonzero (2 ^ (s + 1)) x → ∀ (u : Fin d) (χ : AddChar (ZMod q) ℂ),
  (∃ w, χ (2 ^ s * w) ≠ 1) → ∑ a : ι → Poly d (ZMod q), χ ((∑ l, a l * cast (ZMod q) (x l)) u) = 0

/-! ## Theorem 3 -/
/-- Unless every entry of x is a multiple of (1 + X)^(d - m + 1), any `m` consecutive coefficients of a·x are uniform. -/
def Window : Prop := 1 < d → ∀ (a m : ℕ) (h : a + m ≤ d) (x : ι → Poly d ℤ), Shallow q (d - m + 1) x →
  (unif (ι → Poly d (ZMod q))).map (fun b u => (∑ l, b l * cast (ZMod q) (x l)) (place h u)) = unif (Fin m → ZMod q)
end Vrf.Math.Cosets
