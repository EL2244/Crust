import Mathlib

/-!
# Integers in a power of an ideal

Let `I` be an ideal of integer polynomials whose constants are the multiples of a prime `p`. Then the constants in
`I ^ m` are multiples of `p ^ m`. This takes the place of the paper's lifting of a finite field to the complex numbers.

Let `φ` raise each variable to the power `p`. Like a derivative, the map `x ↦ (φ x - x ^ p) / p` takes `I ^ (m + 1)`
into `I ^ m`, and it removes exactly one factor `p` from an integer.
-/

namespace ThresholdCircuits.LowerBounds

open MvPolynomial

variable {A ζ : Type} [CommRing A] {p : ℕ}

/-- Raising the variables to the power `p` is congruent, modulo `p`, to raising the polynomial to the power `p`. -/
theorem exists_expand_eq (hp : p.Prime) (x : MvPolynomial ζ ℤ) : ∃ y, expand p x = x ^ p + p * y := by
  have := Fact.mk hp
  obtain ⟨y, hy⟩ := (C_dvd_iff_zmod p (expand p x - x ^ p)).2 (by simp [map_expand, expand_zmod])
  exact ⟨y, by simpa using eq_add_of_sub_eq' hy⟩

/-- The map `x ↦ (φ x - x ^ p) / p` takes `I ^ (m + 1)` into `I ^ m`. -/
theorem frobenius_mem_pow (hp : p.Prime) {φ : A →+* A} (hφ : ∀ x, ∃ y, φ x = x ^ p + p * y) {I : Ideal A}
    (mem : (p : A) ∈ I) (m : ℕ) : ∀ x ∈ I ^ (m + 1), ∃ y ∈ I ^ m, φ x = x ^ p + p * y := by
  have power {J : Ideal A} {a : A} (h : a ∈ J) : a ^ p ∈ J := J.pow_mem_of_mem h p hp.pos
  induction m with
  | zero => exact fun x _ => by simpa using hφ x
  | succ m ih =>
    intro x hx
    rw [pow_succ] at hx
    induction hx using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      obtain ⟨⟨a', ha', ea⟩, b', eb⟩ := And.intro (ih a ha) (hφ b)
      refine ⟨b' * a ^ p + a' * (b ^ p + b' * p), add_mem (Ideal.mul_mem_left _ b' (power ha)) ?_,
        by rw [map_mul, ea, eb]; ring⟩
      rw [pow_succ]
      exact Ideal.mul_mem_mul ha' (add_mem (power hb) (I.mul_mem_left b' mem))
    | add x hx x' _ h h' =>
      obtain ⟨⟨y, hy, h⟩, y', hy', h'⟩ := And.intro h h'
      obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp x x'
      exact ⟨y + y' - x' * r * x, sub_mem (add_mem hy hy') (Ideal.mul_mem_left _ _ (Ideal.mul_le_inf hx).1),
        by rw [map_add, h, h', hr]; ring⟩

/-- **The constants in `I ^ m` are multiples of `p ^ m`.** -/
theorem pow_dvd_of_mem_pow (hp : p.Prime) {I : Ideal (MvPolynomial ζ ℤ)}
    (constants : ∀ c : ℤ, (c : MvPolynomial ζ ℤ) ∈ I ↔ (p : ℤ) ∣ c) (m : ℕ) :
    ∀ c : ℤ, (c : MvPolynomial ζ ℤ) ∈ I ^ m → (p : ℤ) ^ m ∣ c := by
  induction m with
  | zero => simp
  | succ m ih =>
    intro c hc
    obtain ⟨y, hy, eq⟩ := frobenius_mem_pow hp (φ := (expand p).toRingHom) (exists_expand_eq hp)
      (by simpa using (constants p).2 dvd_rfl) m _ hc
    obtain ⟨d, hd⟩ := (constants c).1 (Ideal.pow_le_self m.succ_ne_zero hc)
    have cast : (c : MvPolynomial ζ ℤ) = p * d := by rw [hd, Int.cast_mul, Int.cast_natCast]
    rw [map_intCast, ← pow_sub_mul_pow _ hp.two_le] at eq
    have : (d : MvPolynomial ζ ℤ) = y + c ^ (p - 2) * d * c := mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero)
      (by linear_combination eq + ((c : MvPolynomial ζ ℤ) ^ (p - 2) * c - 1) * cast)
    rw [hd, pow_succ']
    exact mul_dvd_mul_left _ (ih d (this ▸ add_mem hy (Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right m.le_succ hc))))

end ThresholdCircuits.LowerBounds
