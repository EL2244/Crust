import CircularFlows.Boundaries
import CircularFlows.Graphs.Orientations
import Shared.Algebra.Graphs.Flows

/-! # Rounding a current (Lemmas 4.1 and 4.2)

The paper rounds by pushing current around cycles. Here the rounding lemma comes from the theorem of Gale and Hoffman over the
integers. It also gives the two classical equivalences that the introduction quotes. -/

namespace CircularFlows
open CircularFlows Finset

namespace Multigraph
variable {V E : Type} [Fintype V] [Fintype E] (G : Multigraph V E) {h : E → ℝ} {r : ℝ}

/-- **Lemma 4.1.** A current with an integral boundary can be rounded without changing the boundary. -/
theorem exists_rounding (integral : ∀ v, G.boundary h v ≡ 0 [PMOD 1]) :
    ∃ h' : E → ℤ, (∀ e, ⌊h e⌋ ≤ h' e ∧ h' e ≤ ⌈h e⌉) ∧ ∀ v, (G.boundary h' v : ℤ) = G.boundary h v := by
  classical
  choose z hz using fun v => modEq_zero_iff.1 (integral v)
  have sum : ∑ v, (z v : ℝ) = 0 := by simp [← hz]
  have cuts (S : Finset V) : ∑ v ∈ S, z v ≤
      Flow.capacity G.tail G.head (fun e => ⌈h e⌉) S - Flow.capacity G.head G.tail (fun e => ⌊h e⌋) S := by
    rw [← Int.cast_le (R := ℝ), Flow.capacity, Flow.capacity]
    push_cast
    simp only [← hz, sum_boundary, sum_filter, ← sum_sub_distrib]
    refine sum_le_sum fun e _ => ?_
    by_cases ht : G.tail e ∈ S <;> by_cases hh : G.head e ∈ S <;> simp [ht, hh, Int.le_ceil, Int.floor_le]
  obtain ⟨h', near, same⟩ :=
    Flow.exists_feasible G.tail G.head (fun e => Int.floor_le_ceil (h e)) (by exact_mod_cast sum) cuts
  exact ⟨h', near, fun v => by rw [hz, ← same]; rfl⟩

/-- A current with values between `n` and `n + 1` is rounded to these two values. -/
theorem exists_two_valued (n : ℤ) (within : ∀ e, n ≤ h e ∧ h e ≤ n + 1) (integral : ∀ v, G.boundary h v ≡ 0 [PMOD 1]) :
    ∃ h' : E → ℤ, (∀ e, h' e = n ∨ h' e = n + 1) ∧ ∀ v, (G.boundary h' v : ℤ) = G.boundary h v := by
  obtain ⟨h', near, same⟩ := G.exists_rounding integral
  refine ⟨h', fun e => ?_, same⟩
  have : n ≤ ⌊h e⌋ := Int.le_floor.2 (within e).1
  have : ⌈h e⌉ ≤ n + 1 := Int.ceil_le.2 (by exact_mod_cast (within e).2)
  have := near e
  omega

/-- **Lemma 4.2.** A circular `r`-flow amounts to a current with values in [1/r, 1 - 1/r] and an integral boundary. -/
theorem hasCircularFlow_iff (two : 2 ≤ r) :
    G.HasCircularFlow r ↔ ∃ h : E → ℝ, (∀ e, 1 / r ≤ h e ∧ h e ≤ 1 - 1 / r) ∧ ∀ v, G.boundary h v ≡ 0 [PMOD 1] := by
  have pos : 0 < r := by linarith
  have inv : 0 < 1 / r := by positivity
  have cancel : r * (1 / r) = 1 := mul_one_div_cancel pos.ne'
  constructor
  · -- Take the fractional parts of `f / r`.
    rintro ⟨-, f, flow, bounds⟩
    let n (e : E) : ℤ := if 0 ≤ f e then 0 else 1
    refine ⟨fun e => 1 / r * f e + n e, fun e => ?_, fun v => modEq_zero_iff.2 ⟨G.boundary n v, ?_⟩⟩
    · have lower := mul_le_mul_of_nonneg_left (bounds e).1 inv.le
      have upper := mul_le_mul_of_nonneg_left (bounds e).2 inv.le
      by_cases sign : 0 ≤ f e <;> simp only [n, sign, ite_true, ite_false, Int.cast_zero, Int.cast_one]
      · rw [abs_of_nonneg sign] at lower upper; constructor <;> linarith
      · rw [abs_of_neg (not_le.1 sign)] at lower upper; constructor <;> linarith
    · rw [boundary_add, boundary_const_mul, flow, boundary_intCast, mul_zero, zero_add]
  · -- The difference between `h` and its rounding is a flow.
    rintro ⟨h, within, integral⟩
    obtain ⟨h', values, same⟩ := G.exists_two_valued (h := h) 0
      (fun e => by push_cast; constructor <;> linarith [(within e).1, (within e).2]) integral
    refine ⟨two, fun e => r * (h e - h' e), fun v => ?_, fun e => ?_⟩
    · rw [boundary_const_mul, boundary_sub, boundary_intCast, same, sub_self, mul_zero]
    · have lower := mul_le_mul_of_nonneg_left (within e).1 pos.le
      have upper := mul_le_mul_of_nonneg_left (within e).2 pos.le
      obtain value | value := values e <;> simp only [value] <;> push_cast
      · rw [abs_of_nonneg (by linarith)]; constructor <;> linarith
      · rw [abs_of_nonpos (by linarith)]; constructor <;> linarith

end Multigraph

theorem nowhere_zero_iff_circular : NowhereZeroIffCircular := by
  intro V E _ _ G r two
  constructor
  · rintro ⟨f, flow, bounds⟩
    refine ⟨by exact_mod_cast two, fun e => f e, fun v => by rw [G.boundary_intCast, flow, Int.cast_zero], fun e => ?_⟩
    simp only [le_sub_iff_add_le]
    exact ⟨by exact_mod_cast Int.one_le_abs (bounds e).1, by exact_mod_cast Int.add_one_le_of_lt (bounds e).2⟩
  · rintro ⟨-, f, flow, bounds⟩
    obtain ⟨f', near, same⟩ := G.exists_rounding (h := f) fun v => by rw [flow]
    refine ⟨f', fun v => by exact_mod_cast (same v).trans (flow v), fun e => ?_⟩
    obtain ⟨lower, upper⟩ := abs_le.1 (bounds e).2
    have : -(r - 1 : ℤ) ≤ ⌊f e⌋ := Int.le_floor.2 (by simpa using lower)
    have : ⌈f e⌉ ≤ r - 1 := Int.ceil_le.2 (by simpa using upper)
    have : 1 ≤ ⌊f e⌋ ∨ ⌈f e⌉ ≤ -1 := (le_abs.1 (bounds e).1).imp (fun h => Int.le_floor.2 (by simpa using h))
      fun h => Int.ceil_le.2 (by push_cast; linarith)
    have := near e
    rw [abs_lt]
    omega

theorem orientation_iff_circular : OrientationIffCircular := by
  intro V E _ _ G k one
  have k_pos : (0 : ℝ) < k := by exact_mod_cast one
  have pos : (0 : ℝ) < 2 * k + 1 := by linarith
  -- For `m = 2k + 1`, the interval of Lemma 4.2 runs from `k / m` to `(k + 1) / m`.
  obtain ⟨a, ha, scaled⟩ : ∃ a : ℝ, 1 / (2 + 1 / k : ℝ) = a ∧ (2 * k + 1) * a = k := ⟨_, rfl, by field_simp⟩
  have half : a ≤ 1 / 2 := le_of_mul_le_mul_left (by linarith) pos
  rw [G.hasModuloOrientation_iff, G.hasCircularFlow_iff (le_add_of_nonneg_right (by positivity)), ha]
  constructor
  · rintro ⟨σ, unit, dvd⟩
    let n (e : E) : ℤ := if σ e = 1 then 0 else 1
    refine ⟨fun e => a * σ e + n e, fun e => ?_, fun v => ?_⟩
    · obtain value | value := unit e <;> simp [n, value] <;> (try constructor) <;> linarith
    · obtain ⟨j, hj⟩ := dvd v
      refine modEq_zero_iff.2 ⟨k * j + G.boundary n v, ?_⟩
      rw [G.boundary_add, G.boundary_const_mul, G.boundary_intCast, G.boundary_intCast, hj]
      push_cast
      linear_combination j * scaled
  · rintro ⟨h, within, integral⟩
    choose z hz using fun v => modEq_zero_iff.1 (integral v)
    have multiple (v) : G.boundary (fun e => (2 * k + 1) * h e) v = ((2 * k + 1) * z v : ℤ) := by
      rw [G.boundary_const_mul, hz]; push_cast; rfl
    obtain ⟨h', values, same⟩ := G.exists_two_valued (h := fun e => (2 * k + 1) * h e) k (fun e => by
      push_cast
      exact ⟨by linarith [mul_le_mul_of_nonneg_left (within e).1 pos.le],
        by linarith [mul_le_mul_of_nonneg_left (within e).2 pos.le]⟩) fun v => modEq_zero_iff.2 ⟨_, multiple v⟩
    refine ⟨fun e => 2 * h' e - (2 * k + 1) * 1, fun e => by have := values e; beta_reduce; omega, fun v => ?_⟩
    rw [G.boundary_sub, G.boundary_const_mul, G.boundary_const_mul, Int.cast_injective ((same v).trans (multiple v))]
    exact ⟨2 * z v - G.boundary (fun _ => 1) v, by push_cast; ring⟩

end CircularFlows
