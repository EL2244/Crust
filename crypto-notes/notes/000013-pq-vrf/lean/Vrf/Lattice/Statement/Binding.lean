import Digest.Ring
import Common.Dist
import Vrf.Core.Statement.Work
/-! # Binding by length (proofs.md, Lemma 2), for any decoder -/
noncomputable section
namespace Vrf.Lattice.Binding
open Classical Common Digest
variable {d n rows T : ℕ} [NeZero d] {Body : Type}

/-- A decoder gives each body its pairs (c[j], z_j). It reads neither the binding rows, nor the input, nor the claim. -/
abbrev Decoder (d n T : ℕ) (Body : Type) := Body → Fin T → ℤ × (Fin n → Poly d ℤ)
/-- The difference of two bodies' pairs at one index, where c̄ is odd. -/
def Difference (D : Decoder d n T Body) (x : ℤ × (Fin n → Poly d ℤ)) : Prop := Odd x.1 ∧ ∃ b b' j, x = D b j - D b' j
/-- |c̄·t + A·z̄| < Δ, for centred residues modulo q. -/
def Fits (q Δ : ℕ) (t : Fin rows → Poly d ℤ) (A : Fin rows → Fin n → Poly d ℤ) (x : ℤ × (Fin n → Poly d ℤ)) : Prop :=
  ∀ i k, ∃ e : ℤ, |e| < Δ ∧ (x.1 * t i + ∑ l, A i l * x.2 l : Poly d ℤ) k ≡ e [ZMOD q]
/-- The matrix is an exception: under some t, two differences fit with different ratios. -/
def Loose (D : Decoder d n T Body) (q Δ : ℕ) (A : Fin rows → Fin n → Poly d ℤ) : Prop :=
  ∃ t x y, Difference D x ∧ Difference D y ∧ Fits q Δ t A x ∧ Fits q Δ t A y ∧ x.1 • y.2 ≠ y.1 • x.2
/-- K: J times the ratio of a difference that fits, or zero if none does. -/
def ratio (D : Decoder d n T Body) (J q Δ : ℕ) (t : Fin rows → Poly d ℤ) (A : Fin rows → Fin n → Poly d ℤ) : Fin n → Poly d ℤ :=
  if h : ∃ x, Difference D x ∧ Fits q Δ t A x then (J / h.choose.1) • h.choose.2 else 0
/-- A uniform matrix, with coefficients in [0, q). -/
def matrix (d rows n q : ℕ) [NeZero q] : PMF (Fin rows → Fin n → Poly d ℤ) :=
  (unif (Fin rows → Fin n → Fin d → Fin q)).map fun A i l => .of fun k => (A i l k).val
/-- **Lemma 2,** in degree d = 2^k, for |c| ≤ C and z in [0, p]. At d = 256, b = 17.5 meets the premise. -/
def ByLength : Prop := ∀ (k n rows T q Δ C p : ℕ) [NeZero q] (Body : Type) [Fintype Body] (D : Decoder (2 ^ k) n T Body) (b : ℝ),
  0 ≤ b → 2 * 2 ^ k * Real.exp (-6 * b ^ 2 / 2 ^ k) ≤ 1 / 2 → 1 ≤ C →
  (∀ y j, |(D y j).1| ≤ C ∧ ∀ l u, 0 ≤ (D y j).2 l u ∧ (D y j).2 l u ≤ p) →
  Core.mass (matrix (2 ^ k) rows n q) {A | Loose D q Δ A} ≤
    T ^ 2 * Fintype.card Body ^ 4 * (2 * (((4 * C - 2) * (2 * Δ + 2 * b * p)) / q) ^ 2 ^ k) ^ rows
/-- Outside the exceptions, J·z̄ = c̄·K for each difference that fits, if each odd number up to 2C - 1 divides J. -/
def Pinned : Prop := ∀ (d n rows T J q Δ C : ℕ) [NeZero d] (Body : Type) (D : Decoder d n T Body) (t : Fin rows → Poly d ℤ) A,
  (∀ y j, |(D y j).1| ≤ C) → (∀ c : ℤ, Odd c → |c| < 2 * C → c ∣ J) → ¬ Loose D q Δ A →
  ∀ x, Difference D x → Fits q Δ t A x → (J : ℤ) • x.2 = x.1 • ratio D J q Δ t A
end Vrf.Lattice.Binding
