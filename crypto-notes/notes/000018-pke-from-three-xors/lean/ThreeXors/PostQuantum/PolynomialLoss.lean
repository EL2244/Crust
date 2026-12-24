import ThreeXors.Statements.InFull
import Shared.LinearAlgebra.Growth
import Shared.LinearAlgebra.GrowthTactic

/-! # Reductions with a polynomial loss

A reduction that turns an attacker of size S into one of size poly(S, n) preserves both the polynomial and the
subexponential case. -/

namespace ThreeXors.PostQuantum
open Filter Shared

/-- At the key length n = 2^u, the sizes up to 2^(ℓ u) are allowed. -/
def upTo (ℓ : ℕ → ℕ) (u j : ℕ) : Prop := j ≤ ℓ u

/-- The assumption T, against the size (2 n S)^K, gives the assumption T' against the size S. -/
def Reduces (T T' : (ℕ → ℕ → Prop) → Prop) : Prop :=
  ∃ K, ∀ ℓ ℓ' : ℕ → ℕ, (∀ᶠ u in atTop, K * (u + ℓ' u + 1) ≤ ℓ u) → T (upTo ℓ) → T' (upTo ℓ')

/-- A polynomial in n = 2^u and S = 2^j is at most (2 n S)^K. -/
theorem exists_loss (C : ℕ) {b : ℕ → ℕ} (hb : PolyBounded b) :
    ∃ K, ∀ u j J, K * (u + j + 1) ≤ J → (b (2 ^ u) + 2 * 2 ^ j + 1) ^ C ≤ 2 ^ J := by
  obtain ⟨g, hg, monotone, above⟩ := hb.exists_monotone
  obtain ⟨K, bound⟩ := (((hg.add .id).add (.const 1)).pow C).exists_le_pow
  have pow {x y : ℕ} (h : x ≤ y) : 2 ^ x ≤ 2 ^ y := Nat.pow_le_pow_right two_pos h
  refine ⟨K, fun u j J room => ?_⟩
  have first : b (2 ^ u) ≤ g (2 ^ (u + j + 1)) := (above _).trans (monotone (pow (by omega)))
  have second : 2 * 2 ^ j ≤ 2 ^ (u + j + 1) := (pow_succ' 2 j).ge.trans (pow (by omega))
  calc (b (2 ^ u) + 2 * 2 ^ j + 1) ^ C
      ≤ (g (2 ^ (u + j + 1)) + 2 ^ (u + j + 1) + 1) ^ C := Nat.pow_le_pow_left (by omega) C
    _ ≤ (2 ^ (u + j + 1)) ^ K := bound _ (pow (x := 1) (by omega))
    _ ≤ 2 ^ J := (pow_mul' 2 K _).ge.trans (pow room)

variable {T T' H H' : (ℕ → ℕ → Prop) → Prop} {A A' X X' : Prop}

/-- A reduction preserves hardness against all polynomial sizes. -/
theorem Reduces.polynomial (h : Reduces T T') (hard : ∀ j, T (polynomialSize j)) (j : ℕ) : T' (polynomialSize j) := by
  obtain ⟨K, h⟩ := h
  refine h (fun u => K * (j + 2) * u) (fun u => j * u) ?_ (hard (K * (j + 2)))
  filter_upwards [eventually_ge_atTop 1] with u pos
  rw [mul_assoc, add_mul]
  exact Nat.mul_le_mul_left K (by omega)

/-- A reduction preserves subexponential hardness, with 2r in place of r. -/
theorem Reduces.subexponential (h : Reduces T T') {r : ℕ} (hr : 0 < r) (hard : T (subexponentialSize r)) :
    T' (subexponentialSize (r * 2)) := by
  obtain ⟨K, h⟩ := h
  obtain ⟨N, small⟩ := eventually_atTop.1 (by growth : ∀ᶠ v : ℕ in atTop, K * (r * 2 * (v + 1) + 1) ≤ 2 ^ v)
  refine h (fun u => 2 ^ (u / r)) (fun u => 2 ^ (u / (r * 2))) ?_ hard
  filter_upwards [eventually_ge_atTop (N * (r * 2))] with u large
  replace small := small (u / (r * 2)) ((Nat.le_div_iff_mul_le (by omega)).2 large)
  have below : u < r * 2 * (u / (r * 2) + 1) := Nat.lt_mul_div_succ u (by omega)
  have twice : u / (r * 2) + u / (r * 2) ≤ u / r := by rw [← Nat.div_div_eq_div_mul]; omega
  generalize u / (r * 2) = v at *
  calc K * (u + 2 ^ v + 1) ≤ K * ((r * 2 * (v + 1) + 1) * 2 ^ v) := by
        have := Nat.le_mul_of_pos_right (r * 2 * (v + 1)) (Nat.two_pow_pos v)
        exact Nat.mul_le_mul_left K (by rw [add_mul]; omega)
    _ ≤ 2 ^ v * 2 ^ v := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ small
    _ ≤ 2 ^ (u / r) := by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos twice

/-- If T' gives the conclusions in both cases, then so does every assumption T that gives T'. -/
theorem Reduces.inBothCases (h : Reduces T T') (known : InBothCases A' X' T') (a : A' → A) (x : X' → X) :
    InBothCases A X T :=
  ⟨fun hard => a (known.1 (h.polynomial hard)),
    fun r hr hard => x (known.2 (r * 2) (by omega) (h.subexponential hr hard))⟩

/-- The same for a pair of assumptions. -/
theorem Reduces.bothGive (h : Reduces T T') (h' : Reduces H H') (known : InFull.BothGive A' X' T' H') (a : A' → A)
    (x : X' → X) : InFull.BothGive A X T H :=
  ⟨fun hard hard' => a (known.1 (h.polynomial hard) (h'.polynomial hard')), fun r r' hr hr' hard hard' =>
    x (known.2 (r * 2) (r' * 2) (by omega) (by omega) (h.subexponential hr hard) (h'.subexponential hr' hard'))⟩

end ThreeXors.PostQuantum
