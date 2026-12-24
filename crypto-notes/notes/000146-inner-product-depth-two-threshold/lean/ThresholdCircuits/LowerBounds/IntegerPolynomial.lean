import ThresholdCircuits.LowerBounds.Cauchy

/-!
# Functions that are polynomials with integer coefficients

The certificate is handled as a function of complex matrices. This file keeps track of its denominators, and proves the
fact that removes errors: an integer polynomial that is small on the unit polydisc is zero.
-/

noncomputable section

namespace ThresholdCircuits.LowerBounds

open Finset MvPolynomial

variable {ζ σ ι : Type}

/-- The complex function `f` is a polynomial with integer coefficients. -/
def IsIntPoly (f : (ζ → ℂ) → ℂ) : Prop := ∃ p : MvPolynomial ζ ℤ, ∀ z, f z = eval₂ (Int.castRingHom ℂ) z p

namespace IsIntPoly

variable {f g : (ζ → ℂ) → ℂ}

theorem congr (h : IsIntPoly f) (eq : ∀ z, g z = f z) : IsIntPoly g := (funext eq : g = f) ▸ h

theorem intCast (c : ℤ) : IsIntPoly fun _ : ζ → ℂ => c := ⟨C c, fun z => (eval₂_C (Int.castRingHom ℂ) z c).symm⟩

theorem zero : IsIntPoly fun _ : ζ → ℂ => 0 := (intCast 0).congr (by simp)

theorem two_pow (e : ℕ) : IsIntPoly fun _ : ζ → ℂ => 2 ^ e := (intCast (2 ^ e)).congr (by simp)

theorem var (i : ζ) : IsIntPoly fun z : ζ → ℂ => z i := ⟨X i, fun z => (eval₂_X _ z i).symm⟩

theorem add : IsIntPoly f → IsIntPoly g → IsIntPoly fun z => f z + g z
  | ⟨p, hp⟩, ⟨q, hq⟩ => ⟨p + q, fun z => by rw [eval₂_add, ← hp, ← hq]⟩

theorem mul : IsIntPoly f → IsIntPoly g → IsIntPoly fun z => f z * g z
  | ⟨p, hp⟩, ⟨q, hq⟩ => ⟨p * q, fun z => by rw [eval₂_mul, ← hp, ← hq]⟩

theorem sub (hf : IsIntPoly f) (hg : IsIntPoly g) : IsIntPoly fun z => f z - g z :=
  (hf.add ((intCast (-1)).mul hg)).congr (by simp [sub_eq_add_neg])

theorem sum (s : Finset ι) {f : ι → (ζ → ℂ) → ℂ} (h : ∀ i, IsIntPoly (f i)) : IsIntPoly fun z => ∑ i ∈ s, f i z := by
  choose p hp using h
  exact ⟨∑ i ∈ s, p i, fun z => by simp only [eval₂_sum, hp]⟩

theorem ite (P : Prop) [Decidable P] (hf : IsIntPoly f) (hg : IsIntPoly g) :
    IsIntPoly fun z => if P then f z else g z := by
  split_ifs <;> assumption

/-- Along a line, the coefficients of an integer polynomial are integer polynomials in the data of the line. -/
theorem line {F : (σ → ℂ) → ℂ} (hF : IsIntPoly F) {a b : (ζ → ℂ) → σ → ℂ} (ha : ∀ i, IsIntPoly (a · i))
    (hb : ∀ i, IsIntPoly (b · i)) : ∃ q : (ζ → ℂ) → Polynomial ℂ,
      (∀ z u, (q z).eval u = F (a z + u • b z)) ∧ ∀ j, IsIntPoly fun z => (q z).coeff j := by
  obtain ⟨p, hp⟩ := hF
  choose pa ha using ha
  choose pb hb using hb
  let Q := aeval (fun i => Polynomial.C (pa i) + Polynomial.X * Polynomial.C (pb i)) p
  refine ⟨fun z => Q.map (eval₂Hom (Int.castRingHom ℂ) z), fun z u => ?_,
    fun j => ⟨Q.coeff j, fun z => Polynomial.coeff_map _ j⟩⟩
  rw [hp, Polynomial.eval_map, ← Polynomial.coe_eval₂RingHom, map_aeval]
  exact eval₂Hom_congr (RingHom.ext_int _ _) (funext fun i => by simp [ha, hb, mul_comm u]) rfl

theorem comp {F : (σ → ℂ) → ℂ} (hF : IsIntPoly F) {a : (ζ → ℂ) → σ → ℂ} (ha : ∀ i, IsIntPoly (a · i)) :
    IsIntPoly fun z => F (a z) := by
  obtain ⟨q, eq, int⟩ := hF.line ha ha
  exact (int 0).congr fun z => by simp [Polynomial.coeff_zero_eq_eval_zero, eq]

/-- If the degree along the lines is at most `D`, then a step of `2 ^ (-e)` creates only the denominator `2 ^ (e D)`. -/
theorem step {F : (σ → ℂ) → ℂ} (hF : IsIntPoly F) {a b : (ζ → ℂ) → σ → ℂ} (ha : ∀ i, IsIntPoly (a · i))
    (hb : ∀ i, IsIntPoly (b · i)) {D : ℕ} (e : ℕ)
    (degree : ∀ z, ∃ q : Polynomial ℂ, q.natDegree ≤ D ∧ ∀ u : ℂ, F (a z + u • b z) = q.eval u) :
    IsIntPoly fun z => 2 ^ (e * D) * F (a z + ((2 : ℂ) ^ e)⁻¹ • b z) := by
  obtain ⟨q, eq, int⟩ := hF.line ha hb
  refine (sum (range (D + 1)) fun j => (two_pow (e * (D - j))).mul (int j)).congr fun z => ?_
  obtain ⟨r, le, hr⟩ := degree z
  obtain rfl : q z = r := Polynomial.funext fun u => (eq z u).trans (hr u)
  rw [← eq, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le le), mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have : (2 : ℂ) ^ (e * D) = 2 ^ (e * (D - j)) * (2 ^ e) ^ j := by
    rw [← pow_mul, ← pow_add, ← mul_add, Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.1 hj))]
  rw [this, inv_pow]
  field_simp

/-- **An integer polynomial that is smaller than 1 on the unit polydisc is zero.** -/
theorem eq_zero [Fintype ζ] (h : IsIntPoly f) {B : ℝ} (hB : B < 1) (small : ∀ z, (∀ i, ‖z i‖ ≤ 1) → ‖f z‖ ≤ B)
    (z : ζ → ℂ) : f z = 0 := by
  obtain ⟨p, hp⟩ := h
  suffices p = 0 by rw [hp, this, eval₂_zero]
  refine eq_zero_iff.2 fun s => ?_
  have le := cauchy_polydisc (p := map (Int.castRingHom ℂ) p) (fun z hz => by rw [eval_map, ← hp]; exact small z hz) s
  rw [coeff_map, Int.coe_castRingHom, Complex.norm_intCast] at le
  exact Int.abs_lt_one_iff.1 (by exact_mod_cast le.trans_lt hB)

end IsIntPoly

end ThresholdCircuits.LowerBounds
