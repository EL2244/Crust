import TriangleKeys.Definitions.Algorithms
import Shared.Cryptography.Asymptotics
import Shared.LinearAlgebra.GrowthTactic

/-! # Rules for `Õ` -/

namespace TriangleKeys
open Filter Shared

namespace SoftO
variable {a b : ℝ} {S T : ℕ → ℝ} {N : ℕ → ℕ}

private theorem large (C : ℝ) : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ n ∧ C ≤ Real.log n := by growth

theorem of_eventually_le (h : SoftO a T) (le : ∀ᶠ n in atTop, S n ≤ T n) : SoftO a S :=
  h.imp fun _ h => (le.and h).mono fun _ h => h.1.trans h.2

theorem of_le (h : SoftO a T) (le : ∀ n, S n ≤ T n) : SoftO a S := h.of_eventually_le (.of_forall le)

theorem mono (h : SoftO a T) (le : a ≤ b) : SoftO b T := h.imp fun c h => by
  filter_upwards [h, large 0] with n h large
  exact h.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le large.1 le) (pow_nonneg large.2 c))

theorem power (a : ℝ) : SoftO a (· ^ a) := ⟨0, by simp⟩

theorem const (C : ℝ) : SoftO 0 fun _ => C := ⟨1, (large C).mono fun _ h => by simpa using h.2⟩

theorem add (hS : SoftO a S) (hT : SoftO a T) : SoftO a fun n => S n + T n := by
  obtain ⟨c, hS⟩ := hS
  obtain ⟨d, hT⟩ := hT
  refine ⟨c + d + 1, ?_⟩
  filter_upwards [hS, hT, large 2] with n hS hT ⟨_, two⟩
  have one : 1 ≤ Real.log n := by linarith
  have first := pow_le_pow_right₀ one (Nat.le_add_right c d)
  have second := pow_le_pow_right₀ one (Nat.le_add_left d c)
  have twice := mul_le_mul_of_nonneg_left two (pow_nonneg (zero_le_one.trans one) (c + d))
  refine (add_le_add hS hT).trans ?_
  rw [← mul_add, pow_succ]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem mul (hS : SoftO a S) (hT : SoftO b T) (nonneg : ∀ n, 0 ≤ S n) : SoftO (a + b) fun n => S n * T n := by
  obtain ⟨c, hS⟩ := hS
  obtain ⟨d, hT⟩ := hT
  refine ⟨c + d, ?_⟩
  filter_upwards [hS, hT, large 0] with n hS hT ⟨one, log⟩
  refine (mul_le_mul_of_nonneg_left hT (nonneg n)).trans ((mul_le_mul_of_nonneg_right hS (by positivity)).trans_eq ?_)
  rw [Real.rpow_add (by linarith)]
  ring

theorem rpow (h : SoftO a T) (nonneg : ∀ n, 0 ≤ T n) (hb : 0 ≤ b) : SoftO (a * b) fun n => T n ^ b := by
  obtain ⟨c, h⟩ := h
  refine ⟨c * ⌈b⌉₊, ?_⟩
  filter_upwards [h, large 1] with n h ⟨one, log⟩
  refine (Real.rpow_le_rpow (nonneg n) h hb).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_mul n.cast_nonneg, pow_mul, ← Real.rpow_natCast _ ⌈b⌉₊]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ log) (Nat.le_ceil b)) (by positivity)

/-- A larger exponent absorbs the logarithms. -/
theorem eventually_le (h : SoftO a T) (lt : a < b) : ∀ᶠ n : ℕ in atTop, T n ≤ (n : ℝ) ^ b := by
  obtain ⟨c, h⟩ := h
  have absorbed : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ a * Real.log n ^ c ≤ (n : ℝ) ^ b := by clear h; growth
  exact (h.and absorbed).mono fun _ h => h.1.trans h.2

theorem polyBounded (h : SoftO a (N ·)) : PolyBounded N := by
  obtain ⟨c, lt⟩ := exists_nat_gt a
  refine polyBounded_iff_eventually.2 ⟨c, (h.eventually_le lt).mono fun n le => ?_⟩
  rw [Real.rpow_natCast] at le
  exact_mod_cast le

theorem of_polylog (h : PolylogBounded N) : SoftO 0 (N ·) := by
  obtain ⟨c, le⟩ := polylogBounded_iff_le_pow.1 h
  have base : SoftO 0 fun n => (Nat.log 2 n + 2 : ℝ) := ⟨2, by simp only [Real.rpow_zero, one_mul]; growth⟩
  refine ((base.rpow (fun _ => by positivity) c.cast_nonneg).mono (zero_mul _).le).of_le fun n => ?_
  rw [Real.rpow_natCast]
  exact_mod_cast le n

/-- A cost `Õ(s ^ b)` at the size `s = Õ(n ^ a)`. -/
theorem comp (hT : SoftO b T) (hN : SoftO a (N ·)) (grows : Tendsto N atTop atTop) (hb : 0 ≤ b) :
    SoftO (a * b) fun n => T (N n) := by
  obtain ⟨c, hT⟩ := hT
  have logs := of_polylog ((PolylogBounded.clog hN.polyBounded.quasiPolyBounded 2).pow c)
  refine (((hN.rpow (fun _ => Nat.cast_nonneg _) hb).mul logs fun _ => by positivity).mono (add_zero _).le).of_eventually_le ?_
  filter_upwards [grows.eventually hT, grows.eventually (large 0)] with n le ⟨one, log⟩
  rw [Nat.cast_pow]
  exact le.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ log ((Real.log_le_logb_two one).trans (Real.logb_le_clog_two _)) c) (by positivity))

end SoftO

/-- `N n` is at least a fixed power of `n`. -/
def Large (N : ℕ → ℕ) : Prop := ∃ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ δ ≤ N n

theorem Large.tendsto {N : ℕ → ℕ} (h : Large N) : Tendsto N atTop atTop :=
  let ⟨_, pos, large⟩ := h
  tendsto_natCast_atTop_iff.1 (tendsto_atTop_mono' _ large ((tendsto_rpow_atTop pos).comp tendsto_natCast_atTop_atTop))

/-- What is negligible in `N n` is negligible in `n`. -/
theorem Large.negligible {N : ℕ → ℕ} {ε : ℕ → ℝ} (h : Large N) (small : Negligible ε) : Negligible fun n => ε (N n) := by
  obtain ⟨δ, pos, large⟩ := h
  obtain ⟨c, enough⟩ := exists_nat_ge (1 / δ)
  refine small.comp (c := c) ?_
  filter_upwards [large, eventually_ge_atTop 1] with n large one
  have : (n : ℝ) ≤ (N n : ℝ) ^ c := calc
    (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (n : ℝ) ^ (δ * c) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast one) ((div_le_iff₀' pos).1 enough)
    _ = ((n : ℝ) ^ δ) ^ c := by rw [Real.rpow_mul n.cast_nonneg, Real.rpow_natCast]
    _ ≤ (N n : ℝ) ^ c := pow_le_pow_left₀ (by positivity) large c
  exact_mod_cast this

end TriangleKeys
