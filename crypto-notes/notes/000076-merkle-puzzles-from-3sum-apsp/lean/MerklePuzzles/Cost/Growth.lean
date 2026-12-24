import Shared.LinearAlgebra.GrowthTactic

/-!
# Exponents

Every cost in the paper has the form `n ^ (a + o(1))`, where the scale `n` is `N` or `2 ^ N`. This file has the
arithmetic of such bounds. The exponent of a compound expression is found by instance search.
-/

noncomputable section
namespace MerklePuzzles
open Filter

/-- The quantity `n` in whose powers costs are measured, as a function of the length `N`. -/
class Scale where
  scale : ℕ → ℕ
  le_scale : ∀ N, N ≤ scale N

export Scale (scale le_scale)

abbrev Scale.polynomial : Scale := ⟨id, fun _ => le_rfl⟩
abbrev Scale.exponential : Scale := ⟨(2 ^ ·), fun _ => Nat.lt_two_pow_self.le⟩

variable [Scale] {f g : ℕ → ℕ} {a b : ℝ}

theorem tendsto_scale : Tendsto scale atTop atTop := tendsto_atTop_mono le_scale tendsto_id

theorem eventually_le_scale (C : ℕ) : ∀ᶠ N in atTop, C ≤ scale N := tendsto_scale.eventually_ge_atTop C

theorem eventually_one_le_scale : ∀ᶠ N in atTop, (1 : ℝ) ≤ scale N :=
  (eventually_le_scale 1).mono fun _ h => by exact_mod_cast h

theorem eventually_le_rpow (C : ℝ) (h : 0 < b) : ∀ᶠ N in atTop, C ≤ (scale N : ℝ) ^ b :=
  ((tendsto_rpow_atTop h).comp (tendsto_natCast_atTop_atTop.comp tendsto_scale)).eventually_ge_atTop C

/-- A larger exponent absorbs any constant. -/
theorem eventually_mul_rpow_le (C : ℝ) (h : a < b) : ∀ᶠ N in atTop, C * (scale N : ℝ) ^ a ≤ (scale N : ℝ) ^ b := by
  filter_upwards [eventually_le_rpow C (sub_pos.2 h), eventually_one_le_scale] with N hC one
  calc C * (scale N : ℝ) ^ a ≤ (scale N : ℝ) ^ (b - a) * (scale N : ℝ) ^ a := by gcongr
    _ = _ := by rw [← Real.rpow_add (by linarith), sub_add_cancel]

/-- `f ≤ n ^ (a + o(1))`. -/
class Grows (f : ℕ → ℕ) (a : outParam ℝ) : Prop where
  nonneg : 0 ≤ a
  le : ∀ b > a, ∀ᶠ N in atTop, (f N : ℝ) ≤ (scale N : ℝ) ^ b

/-- `f ≤ n ^ O(1)`: a number up to `f` fits in a word. -/
def Poly (f : ℕ → ℕ) : Prop := ∃ a, Grows f a

/-- Proves a linear inequality between exponents. -/
macro "exponents" : tactic => `(tactic| first
  | assumption
  | linarith
  | (push_cast; linarith)
  | grind
  | (push_cast; grind))

namespace Grows

theorem mono (h : Grows f a) (le : a ≤ b := by exponents) : Grows f b :=
  ⟨h.nonneg.trans le, fun c hc => h.le c (le.trans_lt hc)⟩

/-- The exponent that instance search finds is at most `b`. -/
theorem infer [h : Grows f a] (le : a ≤ b := by exponents) : Grows f b := h.mono le

theorem of_eventually_le (h : Grows g a) (le : ∀ᶠ N in atTop, f N ≤ g N) : Grows f a :=
  ⟨h.nonneg, fun b hb => by filter_upwards [h.le b hb, le] with N h le using (Nat.cast_le.2 le).trans h⟩

theorem of_le (h : Grows g a) (le : ∀ N, f N ≤ g N) : Grows f a := h.of_eventually_le (.of_forall le)

instance const (c : ℕ) : Grows (fun _ => c) 0 := ⟨le_rfl, fun _ => eventually_le_rpow c⟩

/-- The same for a numeral, in the form that instance search meets while the numeral is still being elaborated. -/
instance numeral (c : ℕ) : Grows (fun _ => OfNat.ofNat c) 0 := const c

protected instance scale : Grows scale 1 := ⟨zero_le_one, fun b hb => by
  filter_upwards [eventually_one_le_scale] with N one
  simpa using Real.rpow_le_rpow_of_exponent_le one hb.le⟩

theorem length : Grows (fun N => N) 1 := Grows.scale.of_le le_scale

instance mul [hf : Grows f a] [hg : Grows g b] : Grows (fun N => f N * g N) (a + b) := by
  refine ⟨add_nonneg hf.nonneg hg.nonneg, fun c hc => ?_⟩
  filter_upwards [hf.le ((c + a - b) / 2) (by linarith), hg.le ((c - a + b) / 2) (by linarith),
    eventually_one_le_scale] with N hf hg one
  rw [Nat.cast_mul, show c = (c + a - b) / 2 + (c - a + b) / 2 by ring, Real.rpow_add (by linarith)]
  gcongr

instance add [hf : Grows f a] [hg : Grows g b] : Grows (fun N => f N + g N) (max a b) := by
  refine ⟨le_max_of_le_left hf.nonneg, fun c hc => ?_⟩
  obtain ⟨d, hd, hdc⟩ := exists_between hc
  filter_upwards [hf.le d ((le_max_left ..).trans_lt hd), hg.le d ((le_max_right ..).trans_lt hd),
    eventually_mul_rpow_le 2 hdc] with N hf hg h
  push_cast; linarith

instance sub [hf : Grows f a] : Grows (fun N => f N - g N) a := hf.of_le fun _ => Nat.sub_le ..

instance pow [hf : Grows f a] (k : ℕ) : Grows (fun N => f N ^ k) (k * a) := by
  induction k with
  | zero => simpa using const 1
  | succ k ih => exact (mul (hf := ih) (hg := hf)).mono (by push_cast; linarith)

theorem poly (h : Grows f a) : Poly f := ⟨a, h⟩

end Grows

/-- A polynomially bounded function is below a fixed power of `n + 2` at all lengths. -/
theorem Poly.exists_lt_pow (h : Poly f) : ∃ c : ℕ, ∀ N, f N < (scale N + 2) ^ c := by
  obtain ⟨a, h⟩ := h
  obtain ⟨c, hc⟩ := exists_nat_gt a
  obtain ⟨N₀, large⟩ := eventually_atTop.1 (h.le c hc)
  refine ⟨c + 1 + ∑ N ∈ Finset.range N₀, f N, fun N => ?_⟩
  rcases le_or_gt N₀ N with hN | hN
  · have := large N hN
    rw [Real.rpow_natCast] at this
    calc f N ≤ scale N ^ c := by exact_mod_cast this
      _ ≤ (scale N + 2) ^ c := Nat.pow_le_pow_left (by omega) _
      _ < _ := Nat.pow_lt_pow_right (by omega) (by omega)
  · have := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hN)
    exact lt_of_le_of_lt (by omega) (Nat.lt_pow_self (by omega))

/-- The number of bits of `n`. -/
def logScale (N : ℕ) : ℕ := Nat.log 2 (scale N) + 1

theorem scale_lt_two_pow (N : ℕ) : scale N < 2 ^ logScale N := Nat.lt_pow_succ_log_self one_lt_two _

theorem eventually_le_logScale (C : ℕ) : ∀ᶠ N in atTop, C ≤ logScale N :=
  (eventually_le_scale (2 ^ C)).mono fun N large =>
    ((Nat.pow_lt_pow_iff_right one_lt_two).1 (large.trans_lt (scale_lt_two_pow N))).le

instance Grows.logScale : Grows logScale 0 := ⟨le_rfl, fun b (hb : 0 < b) =>
  tendsto_scale.eventually (p := fun n => ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ b) (by push_cast; growth)⟩

/-! ## Negligible quantities -/

/-- `ε` is eventually below every negative power of `n`. Unlike Mathlib's `SuperpolynomialDecay`, this is only an upper
bound, so that it passes to smaller quantities whatever their sign. -/
def Negligible (ε : ℕ → ℝ) : Prop := ∀ c : ℝ, ∀ᶠ N in atTop, ε N ≤ (scale N : ℝ) ^ (-c)

namespace Negligible
variable {ε δ : ℕ → ℝ}

theorem of_eventually_le (h : Negligible δ) (le : ∀ᶠ N in atTop, ε N ≤ δ N) : Negligible ε := fun c => by
  filter_upwards [h c, le] with N h le using le.trans h

theorem of_le (h : Negligible δ) (le : ∀ N, ε N ≤ δ N) : Negligible ε := h.of_eventually_le (.of_forall le)

theorem zero : Negligible fun _ => 0 := fun _ => .of_forall fun _ => by positivity

theorem add (hε : Negligible ε) (hδ : Negligible δ) : Negligible fun N => ε N + δ N := fun c => by
  filter_upwards [hε (c + 1), hδ (c + 1), eventually_mul_rpow_le 2 (show -(c + 1) < -c by linarith)] with N hε hδ h
  linarith

/-- A union bound over polynomially many events. -/
theorem mul (h : Negligible ε) (hf : Poly f) : Negligible fun N => f N * ε N := fun c => by
  obtain ⟨a, hf⟩ := hf
  filter_upwards [h (c + (a + 1)), hf.le (a + 1) (by linarith), eventually_one_le_scale] with N h hf one
  calc f N * ε N ≤ f N * (scale N : ℝ) ^ (-(c + (a + 1))) := by gcongr
    _ ≤ (scale N : ℝ) ^ (a + 1) * (scale N : ℝ) ^ (-(c + (a + 1))) := by gcongr
    _ = _ := by rw [← Real.rpow_add (by linarith)]; congr 1; ring

theorem eventually_le (h : Negligible ε) {p : ℝ} (hp : 0 < p) : ∀ᶠ N in atTop, ε N ≤ p := by
  filter_upwards [h 1, eventually_mul_rpow_le p⁻¹ (show (-1 : ℝ) < 0 by norm_num)] with N h small
  rw [Real.rpow_zero, inv_mul_le_iff₀ hp, mul_one] at small
  exact h.trans small

end Negligible

/-- The number `λ` of repetitions. It is `n ^ o(1)`, and makes a constant probability of failure negligible. -/
def repetitions (N : ℕ) : ℕ := logScale N * logScale N

theorem repetitions_pos (N : ℕ) : 0 < repetitions N := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)

instance (N : ℕ) : NeZero (repetitions N) := ⟨(repetitions_pos N).ne'⟩

theorem eventually_le_repetitions (C : ℕ) : ∀ᶠ N in atTop, C ≤ repetitions N :=
  (eventually_le_logScale C).mono fun _ le => le.trans (Nat.le_mul_self _)

theorem Negligible.pow_repetitions {p : ℝ} (pos : 0 < p) (lt : p < 1) : Negligible fun N => p ^ repetitions N := by
  intro c
  obtain ⟨k, hk⟩ := exists_nat_gt c
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < (2 ^ k)⁻¹ by positivity) lt
  filter_upwards [eventually_le_logScale m, eventually_one_le_scale] with N le one
  have bits : (scale N : ℝ) ≤ 2 ^ logScale N := by exact_mod_cast (scale_lt_two_pow N).le
  calc p ^ repetitions N = (p ^ logScale N) ^ logScale N := pow_mul ..
    _ ≤ ((2 ^ k)⁻¹) ^ logScale N :=
      pow_le_pow_left₀ (by positivity) ((pow_le_pow_of_le_one pos.le lt.le le).trans hm.le) _
    _ = ((2 ^ logScale N) ^ k)⁻¹ := by rw [inv_pow, ← pow_mul, ← pow_mul, mul_comm]
    _ ≤ ((scale N : ℝ) ^ k)⁻¹ := by gcongr
    _ = (scale N : ℝ) ^ (-k : ℝ) := by rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one (by linarith)

end MerklePuzzles
