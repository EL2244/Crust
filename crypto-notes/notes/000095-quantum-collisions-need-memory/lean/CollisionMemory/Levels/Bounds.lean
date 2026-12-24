import CollisionMemory.Dial.Coefficients
import Shared.LinearAlgebra.Numerical

/-!
# The two forms of the induction hypothesis (Section 2.4)

A level starts from a bound on the size of all short computations, and arrives at a bound on the coefficients of all
longer ones. Summing the series leads back from coefficients to size.
-/

noncomputable section
namespace CollisionMemory.Dial
open Matrix Shared.Quantum Finset
variable {X Y : Type} [Fintype X]

/-- Every state with `d` queries and space `S` has size at most `exp φ` at the setting `θ`. -/
def SizeBound (dial : Dial (X → Y)) (d S : ℕ) (θ : ℂ) (φ : ℝ) : Prop :=
  ∀ (F : Type) [Fintype F] (G : (X → Y) → Ket F), QueryState d (2 ^ S) G → dial.size G θ ≤ Real.exp φ

/-- Every state with `d` queries and space `S` has slope at most `A`, and `‖G_k‖ ≤ (A + E k) ^ k / k!` for all `k`. -/
structure CoeffBound (dial : Dial (X → Y)) (d S : ℕ) (A E : ℝ) : Prop where
  nonneg : 0 ≤ A
  one_le : 1 ≤ E
  le {F : Type} [Fintype F] {G : (X → Y) → Ket F} : QueryState d (2 ^ S) G →
    dial.coeffNorm G 1 ≤ A ∧ ∀ k : ℕ, dial.coeffNorm G k ≤ (A + E * k) ^ k / k.factorial

namespace CoeffBound
variable {dial : Dial (X → Y)} {d d' S : ℕ} {A A' E E' : ℝ}

theorem mono (h : dial.CoeffBound d S A E) (hd : d' ≤ d) (hA : A ≤ A') (hE : E ≤ E') : dial.CoeffBound d' S A' E' := by
  refine ⟨h.nonneg.trans hA, h.one_le.trans hE, fun state => ?_⟩
  obtain ⟨slope, coeff⟩ := h.le (state.mono hd le_rfl)
  have := h.nonneg
  have := zero_le_one.trans h.one_le
  exact ⟨slope.trans hA, fun k => (coeff k).trans (by gcongr)⟩

/-- Before the first query, the state does not move. -/
theorem zero [Finite Y] : dial.CoeffBound 0 S 0 1 := by
  refine ⟨le_rfl, le_rfl, fun {F} _ G state => ?_⟩
  obtain ⟨ψ, rfl⟩ : ∃ ψ, G = fun _ => ψ := by
    obtain ⟨C, t, V, ht, -, -, rfl⟩ := state
    obtain rfl := Nat.le_zero.1 ht
    exact ⟨V *ᵥ fun z => C.start (z.1, z.2 0), rfl⟩
  refine ⟨(dial.coeffNorm_const ψ one_ne_zero).le, fun k => ?_⟩
  by_cases zero : k = 0
  · simp [zero, dial.coeffNorm_zero state.isState]
  · rw [dial.coeffNorm_const ψ zero]; positivity

/-- Adding up `K` segments of `t` queries, of which the `v`-th adds `a + c v²` to the slope. -/
theorem iterate [Finite Y] {t K : ℕ} {a c e : ℝ} (hc : 0 ≤ c)
    (step : ∀ v < K, ∀ A E, dial.CoeffBound (v * t) S A E → dial.CoeffBound (v * t + t) S (A + (a + c * (v + 1) ^ 2)) (E + e)) :
    dial.CoeffBound (K * t) S (K * (a + c * (K + 1) ^ 2 / 3)) (1 + K * e) := by
  induction K with
  | zero => simpa using zero
  | succ K ih =>
    refine (step K K.lt_succ_self _ _ (ih fun v hv => step v (Nat.lt_succ_of_lt hv))).mono (Nat.succ_mul K t).le ?_ ?_
    · push_cast; linarith [mul_nonneg hc (K.cast_nonneg : (0 : ℝ) ≤ K)]
    · push_cast; linarith

/-- **From coefficients back to size.** The disk has a radius of about `1 / E`. -/
theorem sizeBound (h : dial.CoeffBound d S A E) {x : ℝ} (hx : 0 < x) {θ : ℂ} (inside : ‖θ‖ * Real.exp (x * E) ≤ 0.999 * x) :
    dial.SizeBound d S θ (x * A + 8) := by
  refine fun F _ G state => dial.size_le_of_coeffNorm fun n => ?_
  have := h.nonneg
  have := zero_le_one.trans h.one_le
  have term (k : ℕ) : dial.coeffNorm G k * ‖θ‖ ^ k ≤ Real.exp (x * A) * 0.999 ^ k := by
    refine le_of_mul_le_mul_right ?_ (pow_pos hx k)
    calc _ ≤ (A + E * k) ^ k / k.factorial * ‖θ‖ ^ k * x ^ k := by gcongr; exact (h.le state).2 k
      _ = (x * (A + E * k)) ^ k / k.factorial * ‖θ‖ ^ k := by rw [mul_pow]; ring
      _ ≤ Real.exp (x * (A + E * k)) * ‖θ‖ ^ k :=
          mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp _ (by positivity) k) (by positivity)
      _ = Real.exp (x * A) * (‖θ‖ * Real.exp (x * E)) ^ k := by
          rw [show x * (A + E * k) = x * A + k * (x * E) by ring, Real.exp_add, Real.exp_nat_mul, mul_pow]; ring
      _ ≤ Real.exp (x * A) * (0.999 * x) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) inside k) (Real.exp_pos _).le
      _ = _ := by rw [mul_pow, mul_assoc]
  have geometric : ∑ k ∈ Ico 0 n, (0.999 : ℝ) ^ k ≤ Real.exp 8 :=
    (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)).trans (by numerical)
  refine (sum_le_sum fun k _ => term k).trans ?_
  rw [← Finset.mul_sum, range_eq_Ico, Real.exp_add]
  exact mul_le_mul_of_nonneg_left geometric (Real.exp_pos _).le

end CoeffBound
end CollisionMemory.Dial
