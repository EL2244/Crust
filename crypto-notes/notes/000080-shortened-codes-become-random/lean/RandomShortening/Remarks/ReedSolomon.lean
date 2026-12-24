import Shared.Algebra.Codes.ReedSolomon
import Shared.Algebra.Polynomial.Lagrange
import RandomShortening.Remarks.Limits

/-!
# Reed–Solomon codes keep their structure

A polynomial vanishes on the pool exactly if it is a multiple of the product of `X - a` over the pool. So a minor is
a generalized Reed–Solomon code, and there are too few of those for it to be random.
-/

namespace RandomShortening

open Finset Lagrange LinearCode Matrix Polynomial

variable {F : Type} [Field F] {k₀ n b : ℕ}

/-- Shortening a Reed–Solomon code at `S` leaves a smaller one, with each position multiplied by a constant. -/
theorem vanishingOn_reedSolomon (S : Finset F) :
    (reedSolomon (id : F → F) k₀).vanishingOn S =
      (reedSolomon id (k₀ - #S)).map (LinearMap.mulLeft F fun x => ∏ a ∈ S, (x - a)) := by
  have degree (r : F[X]) : (nodal S id * r).degree < k₀ ↔ r.degree < (k₀ - #S : ℕ) := by
    rcases eq_or_ne r 0 with rfl | ne
    · simp
    rw [← natDegree_lt_iff_degree_lt ne, ← natDegree_lt_iff_degree_lt (mul_ne_zero nodal_ne_zero ne),
      natDegree_mul nodal_ne_zero ne, natDegree_nodal]
    omega
  apply le_antisymm
  · rintro c ⟨mem, zero⟩
    obtain ⟨f, small, rfl⟩ := mem_reedSolomon.1 mem
    obtain ⟨r, rfl⟩ := nodal_dvd (s := S) (v := id) (fun _ _ _ _ => id) zero
    exact ⟨_, mem_reedSolomon.2 ⟨r, (degree r).1 small, rfl⟩, by ext; simp [eval_nodal]⟩
  · rintro _ ⟨c, mem, rfl⟩
    obtain ⟨r, small, rfl⟩ := mem_reedSolomon.1 mem
    exact ⟨mem_reedSolomon.2 ⟨_, (degree r).2 small, by ext; simp [eval_nodal]⟩,
      fun x hx => mul_eq_zero_of_left (prod_eq_zero hx (sub_self x)) _⟩

/-- The generalized Reed–Solomon code with the points `J` and the multipliers `v`, for polynomials of degree below `d`. -/
def generalizedReedSolomon (J v : Fin n → F) (d : ℕ) : LinearCode F (Fin n) :=
  (reedSolomon J d).map (LinearMap.mulLeft F v)

theorem minor_reedSolomon [DecidableEq F] (J : Fin n → F) (pool : Fin b → F) :
    minor (reedSolomon id k₀) J pool =
      generalizedReedSolomon J (fun j => ∏ a ∈ univ.image pool, (J j - a)) (k₀ - #(univ.image pool)) := by
  rw [minor, show Set.range pool = ↑(univ.image pool) by simp, vanishingOn_reedSolomon, generalizedReedSolomon,
    show reedSolomon J _ = _ from (restrict_reedSolomon (α := id) J).symm]
  simp only [LinearCode.restrict, ← Submodule.map_comp]
  rfl

theorem generalizedReedSolomon_eq_code (J v : Fin n → F) (d : ℕ) :
    generalizedReedSolomon J v d = code (Matrix.of fun j (r : Fin d) => v j * J j ^ (r : ℕ)) := by
  rw [generalizedReedSolomon, reedSolomon, ofGenerator, Submodule.map_span, ← Set.range_comp, code, range_mulVecLin]
  rfl

/-- On `n` points, polynomials of degree `n` or more give nothing new. -/
theorem reedSolomon_min (J : Fin n → F) (d : ℕ) : reedSolomon J (min d n) = reedSolomon J d := by
  rcases le_total d n with le | le
  · rw [min_eq_left le]
  rw [min_eq_right le]
  refine le_antisymm (reedSolomon_mono le) fun c mem => ?_
  obtain ⟨f, -, rfl⟩ := mem_reedSolomon.1 mem
  exact mem_reedSolomon.2 ⟨f %ₘ nodal univ J, by simpa using degree_modByMonic_lt f (nodal_monic (s := univ) (v := J)),
    by simp [modByMonic_eq_sub_mul_div, eval_nodal_at_node]⟩

theorem reedSolomonForever : ReedSolomonForever := by
  refine fun F _ _ _ k₀ => ⟨fun c mem ne => ?_, fun n b J pool => ?_⟩
  · have zeros : (#{x | c x = 0} : ℝ) + 1 ≤ k₀ := by
      exact_mod_cast not_le.1 fun many =>
        ne (eq_zero_of_mem_reedSolomon Function.injective_id mem (T := {x | c x = 0}) many (by simp))
    have nonneg := (#{x | c x = 0}).cast_nonneg (α := ℝ)
    rw [pr_unif, ← sub_div, abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (Nat.cast_nonneg _)
  · exact ⟨_, fun j => by simp [prod_eq_zero_iff, sub_eq_zero, eq_comm (a := J j)],
      (minor_reedSolomon J pool).trans (generalizedReedSolomon_eq_code ..)⟩

/-- A minor is determined by `n` multipliers and a degree. -/
theorem reedSolomonNeverRandom : ReedSolomonNeverRandom := by
  classical
  intro F _ _ k₀ n k b J forbidden
  have belongs (pool : Fin b → F) :
      ∃ t : Fin (n + 1) × (Fin n → F), minor (reedSolomon id k₀) J pool = generalizedReedSolomon J t.2 t.1 := by
    rw [minor_reedSolomon, generalizedReedSolomon, ← reedSolomon_min]
    exact ⟨(⟨min _ n, Nat.lt_succ_of_le (min_le_right ..)⟩, _), rfl⟩
  simpa using le_statDist_randomMinor _ belongs forbidden k

end RandomShortening
