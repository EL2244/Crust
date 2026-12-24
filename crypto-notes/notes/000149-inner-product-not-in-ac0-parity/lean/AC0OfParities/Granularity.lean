import AC0OfParities.Statements
import AC0OfParities.Basic

/-!
# Granularity behaves like degree (Section 2.1)

An integer combination of `w`-granular functions is `w`-granular, and granularities add under multiplication. By this measure a
parity of any length is as simple as a single variable, while the sign of inner product has granularity `m`.
-/

namespace AC0OfParities

open Finset Cube

variable {V : Type} [Fintype V] {w w' : ℕ} {F G : (V → ZMod 2) → ℝ}

/-- An integer multiple of a character has integer Fourier coefficients. -/
theorem granular_character (n : ℤ) (b : V → ZMod 2) : Granular 0 fun z => n * bitSign (b ⬝ᵥ z) := fun a => by
  classical
  refine ⟨if b + a = 0 then n else 0, ?_⟩
  simp only [coeffAt_const_mul]
  simp only [coeffAt, ← bitSign_add, ← add_dotProduct, ex_bitSign_dotProduct]
  split_ifs <;> simp

namespace Granular

theorem congr (hF : Granular w F) (eq : ∀ z, G z = F z) : Granular w G := (funext eq : G = F) ▸ hF

theorem mono (hF : Granular w F) (le : w ≤ w') : Granular w' F := fun a => by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨n, hn⟩ := hF a
  exact ⟨2 ^ d * n, by push_cast; rw [← hn]; ring⟩

theorem const (n : ℤ) : Granular w fun _ : V → ZMod 2 => n :=
  ((granular_character n 0).mono w.zero_le).congr fun z => by simp

theorem add (hF : Granular w F) (hG : Granular w G) : Granular w fun z => F z + G z := fun a =>
  let ⟨n, hn⟩ := hF a
  let ⟨k, hk⟩ := hG a
  ⟨n + k, by rw [coeffAt_add, mul_add, hn, hk, Int.cast_add]⟩

/-- The Fourier coefficients of a product are a convolution, so the denominators multiply. -/
theorem mul (hF : Granular w F) (hG : Granular w' G) : Granular (w + w') fun z => F z * G z := fun a => by
  classical
  choose n hn using hF
  choose k hk using hG
  refine ⟨∑ b, n b * k (b + a), ?_⟩
  push_cast
  rw [coeffAt_mul, mul_sum]
  exact sum_congr rfl fun b _ => by rw [← hn, ← hk]; ring

/-- Halving costs one more power of 2. -/
theorem half (hF : Granular w fun z => 2 * F z) : Granular (w + 1) F := fun a => by
  simpa only [coeffAt_const_mul, pow_succ, mul_assoc] using hF a

end Granular

/-- The sign of a parity is a character or its negative. -/
theorem granular_sign_parity {a : (V → ZMod 2) → ZMod 2} (ha : a ∈ parities V) : Granular 0 fun z => bitSign (a z) := by
  obtain ⟨b, c, eq⟩ := hasDegreeLEIn_one_iff.1 ha
  refine (granular_character (1 - 2 * c.val) b).congr fun z => ?_
  rw [eq, bitSign_add, bitSign_eq_one_sub c, mul_comm]
  simp only [dotProduct, Int.cast_sub, Int.cast_mul, Int.cast_one, Int.cast_ofNat, Int.cast_natCast]

/-- With the values 0 and 1, a parity `a = (1 - (-1) ^ a) / 2` is 1-granular. -/
theorem granular_parity {a : (V → ZMod 2) → ZMod 2} (ha : a ∈ parities V) : Granular 1 fun z => (a z).val :=
  .half <| ((Granular.const 1).add ((Granular.const (w := 0) (-1)).mul (granular_sign_parity ha))).congr fun z => by
    rw [bitSign_eq_one_sub, Int.cast_neg, Int.cast_one]
    ring

theorem IsPolynomialIn.granular {P : (V → ZMod 2) → ℤ} (hP : IsPolynomialIn (parities V) P w) : Granular w fun z => P z := by
  induction hP using HasDegreeLEIn.induction with
  | const n _ => exact .const n
  | add _ _ _ _ _ hP hQ => exact (hP.add hQ).congr fun z => Int.cast_add _ _
  | mul_coord _ _ a _ hP => exact (hP.mul (granular_parity a.2)).congr fun z => by rw [Int.cast_mul, Int.cast_natCast]

theorem polynomials_are_granular : PolynomialsAreGranular := fun _ _ _ _ hP => hP.granular

/-- Every Fourier coefficient of the sign of inner product is `±2 ^ (-m)`: the mean over `y` vanishes for all `x` but one. -/
theorem coeffAt_sign_IP (m : ℕ) (a : Fin m ⊕ Fin m → ZMod 2) :
    coeffAt (fun z => bitSign (IP m z)) a = bitSign (IP m a) / 2 ^ m := by
  have mean (x : Fin m → ZMod 2) :
      ((unif (Fin m → ZMod 2)).ex fun y => bitSign (IP m (Sum.elim x y)) * bitSign (a ⬝ᵥ Sum.elim x y)) =
        if x = a ∘ .inr then bitSign (IP m a) else 0 := by
    have regroup (y) : IP m (Sum.elim x y) + a ⬝ᵥ Sum.elim x y = a ∘ .inl ⬝ᵥ x + (x - a ∘ .inr) ⬝ᵥ y := by
      simp only [IP, dotProduct, Fintype.sum_sum_type, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => (by decide : ∀ x y b c : ZMod 2, x * y + (b * x + c * y) = b * x + (x - c) * y) _ _ _ _
    simp only [← bitSign_add, regroup]
    simp only [bitSign_add, Law.ex_const_mul, ex_bitSign_dotProduct, sub_eq_zero]
    split_ifs with h
    · rw [h, mul_one]; rfl
    · exact mul_zero _
  rw [coeffAt, unif_pi, Law.pi_sumElim, ← unif_pi]
  simp only [Law.ex_bind, Law.ex_map, mean]
  rw [Law.ex_ite, pr_unif_eq]
  simp [div_eq_inv_mul]

/-- The granularity of the sign of inner product is exactly `m`. -/
theorem granular_sign_IP_iff (m w : ℕ) : (Granular w fun z => bitSign (IP m z)) ↔ m ≤ w := by
  refine ⟨fun h => ?_, Granular.mono fun a => ⟨1 - 2 * (IP m a).val, ?_⟩⟩
  · obtain ⟨n, hn⟩ := h 0
    rw [coeffAt_sign_IP, show IP m 0 = 0 by simp [IP], bitSign_zero, mul_one_div] at hn
    have pos : 0 < n := Int.cast_pos.1 (hn ▸ by positivity : (0 : ℝ) < n)
    have le : (1 : ℝ) ≤ 2 ^ w / 2 ^ m := hn ▸ by exact_mod_cast pos
    exact (pow_le_pow_iff_right₀ one_lt_two).1 ((one_le_div (by positivity)).1 le)
  · rw [coeffAt_sign_IP, mul_div_cancel₀ _ (by positivity), bitSign_eq_one_sub]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_one, Int.cast_ofNat, Int.cast_natCast]

end AC0OfParities
