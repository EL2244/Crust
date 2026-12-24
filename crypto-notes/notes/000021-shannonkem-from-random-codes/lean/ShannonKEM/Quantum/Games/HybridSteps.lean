import ShannonKEM.Quantum.Games.Hybrids
import ShannonKEM.Quantum.Solver.Bounds
/-!
# What the security proof needs from the hardness of decoding

That the key steps and the slot steps go unnoticed. `Evaluation/Assumption.lean` proves this.
-/
noncomputable section
namespace ShannonKEM.KEM
open Params
variable {L : QuantumLevel} {S : ℕ} {r : Resources}

theorem sqrt_ex_le_mul {α : Type} (μ : Law α) {p q : α → ℝ} {c d : ℝ} (hp : ∀ a, 0 ≤ p a)
    (hq : ∀ a, 0 ≤ q a) (c0 : 0 ≤ c) (d0 : 0 ≤ d) (h : ∀ a, √(p a) ≤ c * √(q a) + d) :
    √(μ.ex p) ≤ c * √(μ.ex q) + d := by
  have scale (y : ℝ) : √(c ^ 2 * y) = c * √y := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq c0]
  have roots := Near.sqrt_ex_le μ (q := fun a => c ^ 2 * q a) hp (fun a => mul_nonneg (sq_nonneg _) (hq a))
    (fun _ => sq_nonneg d) fun a => by rw [scale, Real.sqrt_sq d0]; exact h a
  rwa [Law.ex_const_mul, Law.ex_const, scale, Real.sqrt_sq d0] at roots

theorem Alike.ex {α : Type} (μ : Law α) {p q : α → ℝ} {d : ℝ} (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (d0 : 0 ≤ d) (h : ∀ a, Alike d (p a) (q a)) : Alike d (μ.ex p) (μ.ex q) := by
  have down := sqrt_ex_le_mul μ hq hp zero_le_one d0
  have up := sqrt_ex_le_mul μ hp hq zero_le_one (mul_nonneg zero_le_two d0)
  simp only [one_mul] at down up
  exact ⟨(μ.abs_ex_sub_le fun a => (h a).abs_le).trans_eq (Law.ex_const _ _),
    down fun a => (h a).sqrt_uniform_le, up fun a => (h a).sqrt_real_le⟩

/-- If each of `n` square roots moves by `d`, the square root of the sum moves by at most `√n d`. -/
theorem sum_le_of_sqrt_le {α : Type} [Fintype α] {p q : α → ℝ} {a b d : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (h : ∀ i, √(p i) ≤ √(q i) + d) (ha : 0 < a) (hb : 0 < b) (total : ∑ i, q i ≤ a ^ 2)
    (count : Fintype.card α * d ^ 2 ≤ b ^ 2) : ∑ i, p i ≤ (a + b) ^ 2 :=
  calc _ ≤ ∑ i, ((a + b) / a * q i + (a + b) / b * d ^ 2) := Finset.sum_le_sum fun i _ =>
        calc p i = √(p i) ^ 2 := (Real.sq_sqrt (hp i)).symm
          _ ≤ (√(q i) + d) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h i) 2
          _ ≤ (√(q i) + d) ^ 2 + (b * √(q i) - a * d) ^ 2 / (a * b) :=
            le_add_of_nonneg_right (by positivity)
          _ = (a + b) / a * √(q i) ^ 2 + (a + b) / b * d ^ 2 := by field_simp; ring
          _ = _ := by rw [Real.sq_sqrt (hq i)]
    _ = (a + b) / a * ∑ i, q i + (a + b) / b * (Fintype.card α * d ^ 2) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
    _ ≤ (a + b) / a * a ^ 2 + (a + b) / b * b ^ 2 := by gcongr
    _ = _ := by field_simp

theorem play_between {f : L.Observer S} (hf : IsProgramWithin r f) (X focus real st) :
    0 ≤ play X f focus real st ∧ play X f focus real st ≤ 1 := by
  obtain ⟨E, -, same⟩ := hf
  simp only [play, same]
  exact ⟨Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => E.accepts_nonneg _ _,
    Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ => E.accepts_le_one _ _⟩

/-- No observer with the resources `r` notices the key steps by more than `dA`, or the slot steps by
more than `dB`. -/
structure HybridSteps (X : L.params.Implementation) (S : ℕ) (r : Resources) (dA dB : ℝ) : Prop where
  key {f : L.Observer S} (hf : IsProgramWithin r f) (focus real) :
    |simulatedGame (play X f focus real) - uniformKeyGame (play X f focus real)| ≤ dA ∧
      √(simulatedGame (play X f focus real)) ≤ 1006 / 1000 * √(uniformKeyGame (play X f focus real)) + 2 * dA
  slots {f : L.Observer S} (hf : IsProgramWithin r f) (focus real n seed ζ x) :
    Alike dB (plantedAt seed ζ x n (play X f focus real)) (uniformKeyAt seed ζ x (play X f focus real))

/-- The seed of the matrix, ζ, and the salts and messages: the constants of a solver. -/
def Params.constants (P : Params) (S : ℕ) : Law (Seed × Seed × (Fin S → P.Point)) :=
  (unif _).bind fun seed => (unif _).bind fun ζ => (unif _).map fun x => (seed, ζ, x)

/-- Closes the goal that a mean of values of `play` is nonnegative. -/
macro "mean_nonneg " hf:term : tactic => `(tactic| (
  repeat (first
    | with_reducible exact (play_between $hf _ _ _ _).1
    | refine Law.ex_nonneg _ _ fun _ => ?_)))

theorem HybridSteps.planting {X : L.params.Implementation} {dA dB : ℝ} (h : HybridSteps X S r dA dB)
    {f : L.Observer S} (hf : IsProgramWithin r f) (focus real n) :
    Alike dB (plantedGame n (play X f focus real)) (uniformKeyGame (play X f focus real)) :=
  Alike.ex (constants L.params S) (q := fun c => uniformKeyAt c.1 c.2.1 c.2.2 (play X f focus real))
    (p := fun c => plantedAt c.1 c.2.1 c.2.2 n (play X f focus real))
    (fun _ => by mean_nonneg hf) (fun _ => by mean_nonneg hf)
    ((abs_nonneg _).trans (h.slots hf focus real n 0 0 0).abs_le) fun _ => h.slots hf ..

end ShannonKEM.KEM
