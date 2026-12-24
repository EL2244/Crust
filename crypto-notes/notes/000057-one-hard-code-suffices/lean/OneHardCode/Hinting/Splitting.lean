import OneHardCode.Hinting.Degree
import Shared.Algebra.Polynomial.Lagrange

/-!
# Splitting a polynomial into two halves (Section 13.4)

If `Φ` has degree `2a + 1`, each term of `Φ(b + b')` has degree at most `a` in `b'` or in `b`. The terms of each kind are a fixed
combination of the values of `Φ` on the line through `b` in the direction `b'`.
-/

noncomputable section
namespace OneHardCode.Hinting
open Complexity Fintype

variable {𝔽 Var : Type} [Field 𝔽] [Fintype 𝔽] {Φ : (Var → 𝔽) → 𝔽} {d : ℕ}

/-- A weighted sum of `Φ` along a line. -/
def along (ω : 𝔽 → 𝔽) (Φ : (Var → 𝔽) → 𝔽) (b b' : Var → 𝔽) : 𝔽 := ∑ θ, ω θ * Φ (b + θ • b')

/-- The factor with which the terms of degree `m` in the direction enter the weighted sum. -/
def moment (ω : 𝔽 → 𝔽) (m : ℕ) : 𝔽 := ∑ θ, ω θ * θ ^ m

theorem moment_succ (ω : 𝔽 → 𝔽) (m : ℕ) : moment (fun θ => ω θ * θ) m = moment ω (m + 1) :=
  Finset.sum_congr rfl fun _ _ => by ring

theorem along_add (ω : 𝔽 → 𝔽) (Φ Ψ : (Var → 𝔽) → 𝔽) (b b' : Var → 𝔽) :
    along ω (fun x => Φ x + Ψ x) b b' = along ω Φ b b' + along ω Ψ b b' := by
  simp only [along, mul_add, Finset.sum_add_distrib]

theorem along_step (ω : 𝔽 → 𝔽) (Φ : (Var → 𝔽) → 𝔽) (i : Var) (b b' : Var → 𝔽) :
    along ω (fun x => x i • Φ x) b b' = b i • along ω Φ b b' + b' i • along (fun θ => ω θ * θ) Φ b b' := by
  simp only [along, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem along_eq_zero (h : Poly d Φ) (b b' : Var → 𝔽) {ω : 𝔽 → 𝔽} (none : ∀ m ≤ d, moment ω m = 0) : along ω Φ b b' = 0 := by
  induction h generalizing ω with
  | const c => simpa [along, moment, ← Finset.sum_mul] using Or.inl (b := c = 0) (none 0 (Nat.zero_le _))
  | add _ _ ih ih' => rw [along_add, ih none, ih' none, add_zero]
  | step i _ ih =>
    rw [along_step, ih fun m h => none m (by omega), ih fun m h => (moment_succ ω m).trans (none _ (by omega))]
    simp

/-- If the high moments vanish, the weighted sum has a low degree in the direction. -/
theorem poly_along_right (h : Poly d Φ) (b : Var → 𝔽) {ω : 𝔽 → 𝔽} {a : ℕ} (low : ∀ m, a < m → m ≤ d → moment ω m = 0) :
    Poly a fun b' => along ω Φ b b' := by
  induction h generalizing ω a with
  | const c => exact .const (∑ θ, ω θ * c)
  | add _ _ ih ih' => exact ((ih low).add (ih' low)).congr fun _ => along_add ..
  | step i h ih =>
    refine (((ih fun m h h' => low m h (by omega)).const_smul (b i)).add ?_).congr fun _ => along_step ..
    cases a with
    | zero =>
      exact (Deg.const 0).congr fun b' => by
        rw [along_eq_zero h b b' fun m h => (moment_succ ω m).trans (low _ (by omega) (by omega)), smul_zero]
    | succ a => exact .step i (ih fun m h h' => (moment_succ ω m).trans (low _ (by omega) (by omega)))

/-- If the low moments vanish, the weighted sum has a low degree in the base point. -/
theorem poly_along_left (h : Poly d Φ) (b' : Var → 𝔽) {ω : 𝔽 → 𝔽} {a : ℕ} (high : ∀ m, m + a < d → moment ω m = 0) :
    Poly a fun b => along ω Φ b b' := by
  induction h generalizing ω a with
  | const c => exact .const (∑ θ, ω θ * c)
  | add _ _ ih ih' => exact ((ih high).add (ih' high)).congr fun _ => along_add ..
  | step i h ih =>
    refine (Deg.add ?_ ((ih fun m h => (moment_succ ω m).trans (high _ (by omega))).const_smul (b' i))).congr
      fun _ => along_step ..
    cases a with
    | zero => exact (Deg.const 0).congr fun b => by rw [along_eq_zero h b b' fun m h => high m (by omega), smul_zero]
    | succ a => exact .step i (ih fun m h => high m (by omega))

/-- A point on the line that half `s` reads. -/
def mix (s : F2) (θ : 𝔽) (b b' : Var → 𝔽) : Var → 𝔽 := if s = 0 then b + θ • b' else b' + θ • b

/-- The paper's `Φ^{b,s}(b')`. -/
def half (ω : F2 → 𝔽 → 𝔽) (Φ : (Var → 𝔽) → 𝔽) (s : F2) (b b' : Var → 𝔽) : 𝔽 := ∑ θ, ω s θ * Φ (mix s θ b b')

variable [Module F2 𝔽]

/-- The weights `ω` split the polynomials of degree `2a + 1`. A point `y` is written as `v + (y + v)`. Half `s` is given one
summand, `v + s y`, and is a polynomial of degree `a` in the other. The two halves add up to `Φ y`. -/
structure Splits (Var : Type) (a : ℕ) (ω : F2 → 𝔽 → 𝔽) : Prop where
  degree : ∀ Φ : (Var → 𝔽) → 𝔽, Poly (2 * a + 1) Φ → ∀ s b, Poly a fun b' => half ω Φ s b b'
  sum : ∀ (Φ : (Var → 𝔽) → 𝔽) (s : F2) v y, half ω Φ s (v + s • y) (y + (v + s • y)) = half ω Φ 0 v (y + v) + s • Φ y

omit [Module F2 𝔽] in
/-- By interpolation, the moments can be prescribed. -/
theorem exists_moments (M : ℕ → 𝔽) : ∃ ω : 𝔽 → 𝔽, ∀ m < card 𝔽, moment ω m = M m := by
  classical
  refine ⟨fun θ => ∑ k ∈ Finset.range (card 𝔽), M k * (Lagrange.basis Finset.univ id θ).coeff k, fun m lt => ?_⟩
  have coeff (k) := Lagrange.coeff_eq_sum_basis (s := Finset.univ) (v := id) (f := (Polynomial.X ^ m : Polynomial 𝔽))
    (fun _ _ _ _ h => h) (by simpa using lt) k
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.coeff_X_pow, id, mul_comm (_ ^ m)] at coeff
  simp only [moment, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [mul_assoc, ← Finset.mul_sum, ← coeff, lt]

/-- **Lemma 13.6.** Over a large enough field, such weights exist. -/
theorem exists_splits (Var : Type) {a : ℕ} (large : 2 * a + 1 < card 𝔽) : ∃ ω : F2 → 𝔽 → 𝔽, Splits Var a ω := by
  classical
  obtain ⟨ω, low⟩ := exists_moments (𝔽 := 𝔽) fun m => if m ≤ a then 1 else 0
  have rest (F : 𝔽 → 𝔽) : ∑ θ, (ω θ + if θ = 1 then 1 else 0) * F θ = ∑ θ, ω θ * F θ + F 1 := by
    simp [add_mul, Finset.sum_add_distrib]
  refine ⟨fun s θ => if s = 0 then ω θ else ω θ + if θ = 1 then 1 else 0, fun Φ h s b => ?_, fun Φ s v y => ?_⟩ <;>
    rcases F2.eq_zero_or_one s with rfl | rfl <;> simp only [half, mix, ite_true, one_ne_zero, ite_false]
  · exact poly_along_right h b fun m lt le => by rw [low m (by omega), ite_eq_right (by omega)]
  · refine poly_along_left h b fun m lt => (rest _).trans ?_
    rw [← moment, low m (by omega), ite_eq_left (by omega), one_pow, F2.module_add_self]
  · simp
  · simp only [rest, one_smul, show y + (v + y) = v by cancel_pairs, show v + (v + y) = y by cancel_pairs, add_comm y v]

/-- The claim `φ (Φ y) = e` is shared between the halves with a random bit `δ`, a guess at the first half that has the error `c`.
If the claim is true, exactly the half `s = c` gets a true claim. If it is false, both do or neither does. This is (13.3). -/
theorem Splits.claim_iff {a : ℕ} {ω : F2 → 𝔽 → 𝔽} (h : Splits Var a ω) (φ : 𝔽 →+ F2) (Φ : (Var → 𝔽) → 𝔽) (s c e : F2)
    (v y : Var → 𝔽) :
    φ (half ω Φ s (v + s • y) (y + (v + s • y))) = c + φ (half ω Φ 0 v (y + v)) + s * (e + 1) ↔
      c = if φ (Φ y) = e then s else 0 := by
  have bits : ∀ g β s c e : F2, g + s • β = c + g + s * (e + 1) ↔ c = if β = e then s else 0 := by decide
  rw [h.sum, map_add, ZMod.map_smul, bits]

end OneHardCode.Hinting
