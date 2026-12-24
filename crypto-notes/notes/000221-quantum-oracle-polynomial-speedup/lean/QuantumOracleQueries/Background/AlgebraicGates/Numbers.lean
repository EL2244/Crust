import Mathlib
import Shared.Complexity.PolyTime

/-!
# Numbers that can be approximated in polynomial time

We need only a weak notion: given `D` in unary, an algorithm finds the number up to an error `O(1 / D)`.
-/

noncomputable section
namespace QuantumOracleQueries
open Asymptotics Complexity Filter

/-! ## The rate of convergence -/

/-- `f D` is within `O(1 / D)` of `z`. -/
def Approaches (f : ℕ → ℂ) (z : ℂ) : Prop := (f · - z) =O[atTop] fun D => (1 / (D + 1) : ℝ)

section
variable {f g : ℕ → ℂ} {z w : ℂ}

theorem approaches_iff : Approaches f z ↔ ∃ C : ℝ, ∀ D, ‖f D - z‖ ≤ C / (D + 1) :=
  (isBigO_nat_atTop_iff fun D h => absurd h (by positivity)).trans <|
    exists_congr fun C => forall_congr' fun D => by rw [Real.norm_of_nonneg (by positivity), mul_one_div]

protected theorem Approaches.const (z : ℂ) : Approaches (fun _ => z) z := approaches_iff.2 ⟨0, by simp⟩

protected theorem Approaches.sub (hf : Approaches f z) (hg : Approaches g w) : Approaches (fun D => f D - g D) (z - w) :=
  (IsBigO.sub hf hg).congr_left fun _ => by ring

protected theorem Approaches.mul (hf : Approaches f z) (hg : Approaches g w) : Approaches (fun D => f D * g D) (z * w) :=
  have bounded := (tendsto_sub_nhds_zero_iff.1 (hf.trans_tendsto tendsto_one_div_add_atTop_nhds_zero_nat)).isBigO_one ℝ
  (((bounded.mul hg).congr_right fun _ => one_mul _).add (hf.const_mul_left w)).congr_left fun _ => by ring

protected theorem Approaches.star (h : Approaches f z) : Approaches (fun D => star (f D)) (star z) := by
  simpa only [approaches_iff, ← star_sub, norm_star] using h

protected theorem Approaches.sum {ι : Type} (s : Finset ι) {f : ι → ℕ → ℂ} {z : ι → ℂ} (h : ∀ i, Approaches (f i) (z i)) :
    Approaches (fun D => ∑ i ∈ s, f i D) (∑ i ∈ s, z i) :=
  (IsBigO.fun_sum fun i _ => h i).congr_left fun _ => Finset.sum_sub_distrib ..

end

/-! ## Exact arithmetic -/

/-- The real and imaginary parts of `w a` are rational numbers that are computed in polynomial time. -/
def ComputedExactly {α : Type} (e : α → Tree) (w : α → ℂ) : Prop :=
  ∃ x y : α → ℚ, BTime e x ∧ BTime e y ∧ ∀ a, w a = ⟨x a, y a⟩

namespace ComputedExactly
variable {α : Type} {e : α → Tree} {v w : α → ℂ}

theorem ratCast (c : ℚ) : ComputedExactly e fun _ => c :=
  ⟨fun _ => c, fun _ => 0, by polytime, by polytime, fun _ => by apply Complex.ext <;> simp⟩

protected theorem add : ComputedExactly e v → ComputedExactly e w → ComputedExactly e fun a => v a + w a
  | ⟨x, y, hx, hy, hv⟩, ⟨x', y', hx', hy', hw⟩ =>
    ⟨fun a => x a + x' a, fun a => y a + y' a, hx.addRat hx', hy.addRat hy', fun a => by apply Complex.ext <;> simp [hv, hw]⟩

protected theorem mul : ComputedExactly e v → ComputedExactly e w → ComputedExactly e fun a => v a * w a
  | ⟨x, y, hx, hy, hv⟩, ⟨x', y', hx', hy', hw⟩ =>
    ⟨fun a => x a * x' a - y a * y' a, fun a => x a * y' a + y a * x' a, (hx.mulRat hx').subRat (hy.mulRat hy'),
      (hx.mulRat hy').addRat (hy.mulRat hx'), fun a => by apply Complex.ext <;> simp [hv, hw]⟩

/-- A fixed polynomial with rational coefficients can be evaluated exactly. -/
protected theorem aeval (h : ComputedExactly e w) (p : Polynomial ℚ) : ComputedExactly e fun a => p.aeval (w a) := by
  induction p using Polynomial.induction_on with
  | C c => simpa using ratCast c
  | add p q hp hq => simpa using hp.add hq
  | monomial n c ih => simpa [pow_succ, mul_assoc] using ih.mul h

/-- Absolute values can be compared exactly, by comparing their squares. -/
theorem pdec_norm_le : ComputedExactly e v → ComputedExactly e w → PDec e fun a => ‖v a‖ ≤ ‖w a‖
  | ⟨x, y, hx, hy, hv⟩, ⟨x', y', hx', hy', hw⟩ =>
    (PDec.leRat ((hx.mulRat hx).addRat (hy.mulRat hy)) ((hx'.mulRat hx').addRat (hy'.mulRat hy'))).congr fun a => by
      rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, Complex.sq_norm, Complex.sq_norm, hv, hw,
        Complex.normSq_mk, Complex.normSq_mk]
      norm_cast

end ComputedExactly

/-! ## Approximation -/

/-- Given `D` in unary, an algorithm finds `z` up to an error `O(1 / D)` in polynomial time. -/
def PolyTimeNumber (z : ℂ) : Prop := ∃ w : ℕ → ℂ, ComputedExactly enc w ∧ Approaches w z

end QuantumOracleQueries
