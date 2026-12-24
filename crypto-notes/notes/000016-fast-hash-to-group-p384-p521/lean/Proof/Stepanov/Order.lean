import Proof.Stepanov.Core
import Proof.Stepanov.Square
import Mathlib.RingTheory.Polynomial.Wronskian
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Algebra.Polynomial.Derivation

/-! # Orders of vanishing, and the kernel of the derivative in degree below p -/
namespace HashToGroup.Proof.Stepanov
open Finset Polynomial

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [Algebra (ZMod p) R]
  {δ : Derivation (ZMod p) R R} {ev : R →ₐ[ZMod p] ZMod p} {K : ℕ} {x y : R}

theorem Vanishes.zero_order : Vanishes δ ev 0 x := fun _ h => absurd h (Nat.not_lt_zero _)

theorem vanishes_succ : Vanishes δ ev (K + 1) x ↔ ev x = 0 ∧ Vanishes δ ev K (δ x) :=
  ⟨fun h => ⟨h 0 K.succ_pos, fun k hk => h (k + 1) (by omega)⟩, fun h k hk => by
    rcases k with _ | k
    · exact h.1
    · exact h.2 k (by omega)⟩

theorem Vanishes.mono {L : ℕ} (h : Vanishes δ ev K x) (hL : L ≤ K) : Vanishes δ ev L x :=
  fun k hk => h k (by omega)

theorem Vanishes.add (hx : Vanishes δ ev K x) (hy : Vanishes δ ev K y) : Vanishes δ ev K (x + y) := by
  induction K generalizing x y with
  | zero => exact .zero_order
  | succ K ih =>
    rw [vanishes_succ] at *
    exact ⟨by simp [hx.1, hy.1], by rw [map_add]; exact ih hx.2 hy.2⟩

theorem Vanishes.neg (hx : Vanishes δ ev K x) : Vanishes δ ev K (-x) := by
  induction K generalizing x with
  | zero => exact .zero_order
  | succ K ih =>
    rw [vanishes_succ] at *
    exact ⟨by simp [hx.1], by rw [map_neg]; exact ih hx.2⟩

theorem Vanishes.mul {m n : ℕ} (hx : Vanishes δ ev m x) (hy : Vanishes δ ev n y) :
    Vanishes δ ev (m + n) (x * y) := by
  induction hK : m + n generalizing m n x y with
  | zero => exact .zero_order
  | succ K ih =>
    rw [vanishes_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_mul]
    refine ⟨?_, .add ?_ ?_⟩
    · rcases m with _ | m
      · obtain rfl : n = K + 1 := by omega
        simp [(vanishes_succ.1 hy).1]
      · simp [(vanishes_succ.1 hx).1]
    · rcases n with _ | n
      · exact ih (hx.mono (L := K) (by omega)) (n := 0) .zero_order rfl
      · exact ih hx (vanishes_succ.1 hy).2 (by omega)
    · rcases m with _ | m
      · exact ih (hy.mono (L := K) (by omega)) (n := 0) .zero_order rfl
      · exact ih hy (vanishes_succ.1 hx).2 (by omega)

theorem Vanishes.cancel (hy : ev y ≠ 0) (h : Vanishes δ ev K (y * x)) : Vanishes δ ev K x := by
  induction K generalizing x with
  | zero => exact .zero_order
  | succ K ih =>
    have h1 := ih (h.mono K.le_succ)
    rw [vanishes_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_mul] at h
    refine vanishes_succ.2 ⟨(mul_eq_zero.1 h.1).resolve_left hy, ih ?_⟩
    have := h.2.add (h1.mul (n := 0) (y := δ y) .zero_order).neg
    rwa [add_neg_cancel_right] at this

/-- Order K ≤ p gives multiplicity at least K. -/
theorem Vanishes.pow_dvd {a : ZMod p} {n : (ZMod p)[X]} (h : Vanishes derivative' (aeval a) K n) (hK : K ≤ p) :
    (X - C a) ^ K ∣ n := by
  induction K generalizing n with
  | zero => simp
  | succ K ih =>
    obtain ⟨m, rfl⟩ := ih (h.mono K.le_succ) (by omega)
    rw [vanishes_succ] at h
    have h2 : _ ∣ derivative _ := ih h.2 (by omega)
    rw [pow_succ]
    refine mul_dvd_mul_left _ (dvd_iff_isRoot.2 ?_)
    rcases K with _ | K
    · simpa using h.1
    · rw [derivative_mul, derivative_X_sub_C_pow, dvd_add_left (dvd_mul_right _ _), pow_succ,
        Nat.add_sub_cancel, mul_comm _ ((X - C a) ^ K), mul_assoc,
        mul_dvd_mul_iff_left (pow_ne_zero _ (X_sub_C_ne_zero a)), dvd_iff_isRoot] at h2
      have hK' : ((K + 1 : ℕ) : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt K.succ_pos (by omega)
      simpa [-Nat.cast_add, hK'] using h2

theorem sum_le_natDegree {n : (ZMod p)[X]} (hn : n ≠ 0) (m : ZMod p → ℕ) (h : ∀ a, (X - C a) ^ m a ∣ n) :
    ∑ a, m a ≤ n.natDegree := by
  refine le_trans ?_ (card_roots' n)
  rw [← Multiset.sum_count_eq_card (s := univ) (fun _ _ => mem_univ _)]
  exact sum_le_sum fun a _ => by rw [count_roots]; exact (le_rootMultiplicity_iff hn).2 (h a)

private theorem natDegree_eq_zero {f : (ZMod p)[X]} (hd : f.natDegree < p) (h : derivative f = 0) :
    f.natDegree = 0 := by
  by_contra h0
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have h1 := coeff_derivative f n
  have h2 : ((n + 1 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt n.succ_pos (by omega)
  rw [h, coeff_zero, ← Nat.cast_succ, eq_comm, mul_eq_zero, or_iff_left h2, ← Nat.succ_eq_add_one, ← hn,
    coeff_natDegree, leadingCoeff_eq_zero] at h1
  simp [h1] at h0

/-- In degree below p a quotient with derivative zero is constant. -/
theorem exists_eq_C_mul {P Q : (ZMod p)[X]} (hP : P.natDegree < p) (hQ : Q.natDegree < p) (hQ0 : Q ≠ 0)
    (h : derivative P * Q = P * derivative Q) : ∃ c, P = C c * Q := by
  classical
  by_cases hP0 : P = 0
  · exact ⟨0, by simp [hP0]⟩
  obtain ⟨P₁, Q₁, g, hc, rfl, rfl⟩ : ∃ P₁ Q₁ g, IsCoprime P₁ Q₁ ∧ P = g * P₁ ∧ Q = g * Q₁ :=
    ⟨_, _, gcd P Q, isCoprime_div_gcd_div_gcd hQ0,
      (EuclideanDomain.mul_div_cancel' (gcd_ne_zero_of_right hQ0) (gcd_dvd_left _ _)).symm,
      (EuclideanDomain.mul_div_cancel' (gcd_ne_zero_of_right hQ0) (gcd_dvd_right _ _)).symm⟩
  have hg := left_ne_zero_of_mul hQ0
  have hw : wronskian P₁ Q₁ = 0 := by
    refine mul_left_cancel₀ (pow_ne_zero 2 hg) ?_
    simp only [derivative_mul] at h
    rw [wronskian]
    linear_combination -h
  obtain ⟨h1, h2⟩ := hc.wronskian_eq_zero_iff.1 hw
  rw [natDegree_mul hg (right_ne_zero_of_mul hP0)] at hP
  rw [natDegree_mul hg (right_ne_zero_of_mul hQ0)] at hQ
  obtain ⟨a, rfl⟩ := Polynomial.natDegree_eq_zero.1 (natDegree_eq_zero (by omega) h1)
  obtain ⟨b, rfl⟩ := Polynomial.natDegree_eq_zero.1 (natDegree_eq_zero (by omega) h2)
  have hb : b ≠ 0 := fun e => hQ0 (by simp [e])
  exact ⟨a / b, by rw [mul_left_comm, ← C_mul, div_mul_cancel₀ _ hb]⟩

/-- If f a^2 / b^2 has derivative zero and small degree, f is a constant times a square. -/
theorem isConstSq_of_deriv {f a b : (ZMod p)[X]} (ha : a ≠ 0) (hb : b ≠ 0)
    (h1 : f.natDegree + 2 * a.natDegree < p) (h2 : 2 * b.natDegree < p)
    (h : derivative f * a * b + 2 * f * (derivative a * b - a * derivative b) = 0) : IsConstSq f := by
  obtain ⟨c, e⟩ := exists_eq_C_mul (P := f * a ^ 2) (Q := b ^ 2)
    (natDegree_mul_le.trans_lt (by rwa [natDegree_pow])) (by rwa [natDegree_pow]) (pow_ne_zero _ hb)
    (by simp only [sq, derivative_mul]; linear_combination a * b * h)
  exact IsConstSq.of_mul_sq ha ⟨c, b, e⟩

end HashToGroup.Proof.Stepanov
