import LatticeGap.Problems.Best
import Shared.Algebra.Primes.Bertrand
/-!
# The unique shortest vector problem (Corollary 11.5(ii))

This is the reduction of Lyubashevsky and Micciancio. Let `p ≥ γ` be a prime. Some coordinate of the shortest vector `u`
is not divisible by `p`. Multiplying the corresponding basis vector by `p` gives a sublattice that contains no short
multiple of `u`, and so has no short vector at all. A known multiple of that basis vector lies in the coset of `u`, and
decoding it reveals `u`. We try every choice of the number `p`, the coordinate and the multiple.
-/
noncomputable section
namespace LatticeGap
open Complexity Cryptography Filter Matrix

namespace IntBasis
variable (B : IntBasis)

/-- The only multiples of a shortest vector in the lattice are its integer multiples. -/
theorem exists_int_of_shortest {y z : Fin B.rank → ℤ} {c : ℝ} (hz : z ≠ 0)
    (shortest : ‖toReal (B.point z)‖ = minDist B.lattice) (h : ∀ i, y i = c * z i) : ∃ k : ℤ, c = k := by
  have pos := norm_pos_iff.2 (mt B.point_eq_zero.1 hz)
  have length : ‖toReal (B.point fun i => y i - ⌊c⌋ * z i)‖ = Int.fract c * ‖toReal (B.point z)‖ := by
    rw [B.point_eq_smul (z := z) (c := Int.fract c) fun i => by push_cast [h, Int.fract]; ring, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg c)]
  have zero : (fun i => y i - ⌊c⌋ * z i) = 0 := by_contra fun ne => (B.minDist_le_point ne).not_gt <| by
    rw [length, ← shortest]
    exact mul_lt_of_lt_one_left pos (Int.fract_lt_one c)
  rw [B.point_eq_zero.2 zero, norm_zero] at length
  exact ⟨⌊c⌋, sub_eq_zero.1 ((mul_eq_zero.1 length.symm).resolve_right pos.ne')⟩

/-- The basis with its vector number `i` multiplied by `m + 1`. -/
abbrev stretch (i m : ℕ) : IntBasis where
  rank := B.rank
  dim := B.dim
  vector k j := ⟨(if k.val = i then m + 1 else 1 : ℤ) * (B.vector k j).val⟩
  independent := Fintype.linearIndependent_iff.2 fun g h k => by
    have := Fintype.linearIndependent_iff.1 B.independent (fun k => g k * ((if k.val = i then m + 1 else 1 : ℤ) : ℝ))
      (PiLp.ext fun j => by
        simpa only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, toReal_apply, smul_eq_mul, Int.cast_mul,
          mul_assoc] using congr($h j)) k
    exact (mul_eq_zero.1 this).resolve_right (Int.cast_ne_zero.2 (by omega))

theorem point_stretch (i : Fin B.rank) (m : ℕ) (z : Fin B.rank → ℤ) :
    (B.stretch i m).point z = B.point fun k => z k * if k = i then (m + 1 : ℤ) else 1 :=
  funext fun j => by simp only [point, mul_assoc, Fin.ext_iff]

/-- The target `r` times the basis vector number `i`, for the stretched basis. -/
abbrev stretchedTarget (i m r : ℕ) : Target :=
  ⟨B.stretch i m, fun j => ⟨(B.point (fun k => if k.val = i then r else 0) j).val⟩⟩

/-- That target minus the point `y`. -/
def difference (i r : ℕ) (y : Fin B.dim → Binary ℤ) (j : Fin B.dim) : Binary ℤ :=
  ⟨(B.point (fun k => if k.val = i then r else 0) j).val - (y j).val⟩

theorem dist_stretchedTarget (i m r : ℕ) (y : Fin B.dim → Binary ℤ) :
    dist (B.stretchedTarget i m r).position (toReal y) = ‖toReal (B.difference i r y)‖ :=
  (dist_eq_norm _ _).trans (congrArg norm (PiLp.ext fun j => by simp [Target.position, difference]))

theorem difference_point (i : Fin B.rank) (r : ℕ) (z : Fin B.rank → ℤ) :
    B.difference i r (B.point z) = B.point fun k => (if k = i then (r : ℤ) else 0) - z k :=
  funext fun j => by simp only [difference, point, sub_mul, Finset.sum_sub_distrib, Fin.ext_iff]

variable {B} {z : Fin B.rank → ℤ} {i : Fin B.rank} {m : ℕ} {γ : ℝ}

/-- The stretched lattice has no short vectors. -/
theorem le_minDist_stretch (shortest : ‖toReal (B.point z)‖ = minDist B.lattice)
    (unique : ∀ v ∈ B.lattice, v ∉ ℝ ∙ toReal (B.point z) → γ * ‖toReal (B.point z)‖ < ‖v‖)
    (prime : (m + 1).Prime) (large : γ ≤ m + 1) (hi : ¬(m + 1 : ℤ) ∣ z i) :
    γ * ‖toReal (B.point z)‖ ≤ minDist (B.stretch i m).lattice := by
  obtain ⟨y, hy, length⟩ := (B.stretch i m).exists_shortest i.pos
  have nonzero := mt (B.stretch i m).point_eq_zero.1 hy
  rw [← length]
  rw [point_stretch] at nonzero ⊢
  by_contra! short
  obtain ⟨c, parallel⟩ := Submodule.mem_span_singleton.1 (by_contra fun h => (unique _ (B.point_mem _) h).not_gt short)
  symm at parallel
  have multiple := B.eq_mul_of_point_eq_smul parallel
  obtain ⟨k, rfl⟩ := B.exists_int_of_shortest (fun h => hi (by simp [h])) shortest multiple
  have product : k * z i = (m + 1) * y i := by
    simpa [mul_comm] using Int.cast_injective (α := ℝ) ((Int.cast_mul _ _).trans (multiple i).symm)
  have divides : m + 1 ∣ k.natAbs * (z i).natAbs := Int.natAbs_mul .. ▸ Int.natCast_dvd.1 ⟨_, product⟩
  have le := Nat.le_of_dvd (Int.natAbs_pos.2 fun h : k = 0 => nonzero (by rw [parallel, h, Int.cast_zero, zero_smul]))
    ((prime.dvd_mul.1 divides).resolve_right fun h => hi (Int.natCast_dvd.2 h))
  rw [parallel, norm_smul, Real.norm_eq_abs, ← Int.cast_abs, ← Nat.cast_natAbs] at short
  exact short.not_ge (mul_le_mul_of_nonneg_right (large.trans (mod_cast le)) (norm_nonneg _))

/-- The right target is as far from the stretched lattice as the shortest vector is long, and its closest point gives a
shortest vector. -/
theorem stretchedTarget_spec (shortest : ‖toReal (B.point z)‖ = minDist B.lattice) {r : ℕ}
    (hr : (r : ℤ) = z i % (m + 1)) (hi : ¬(m + 1 : ℤ) ∣ z i) :
    (B.stretchedTarget i m r).IsWithin (minDist B.lattice) ∧
      ∀ y, (B.stretchedTarget i m r).IsClosest y → IsShortest B.lattice (toReal (B.difference i r y)) := by
  let y₀ (k : Fin B.rank) : ℤ := if k = i then -(z i / (m + 1)) else -z k
  have near : dist (B.stretchedTarget i m r).position (toReal ((B.stretch i m).point y₀)) = minDist B.lattice := by
    rw [dist_stretchedTarget, point_stretch, difference_point, ← shortest]
    congr 3
    ext k
    by_cases h : k = i <;> simp [y₀, h, hr, Int.emod_def, mul_comm]
  refine ⟨⟨_, (B.stretch i m).point_mem y₀, near.le⟩, fun y ⟨mem, closest⟩ => ?_⟩
  have short := (closest _ ((B.stretch i m).point_mem y₀)).trans_eq near
  obtain ⟨w, rfl⟩ : ∃ w, y = (B.stretch i m).point w := ⟨_, (toReal_mem_lattice _).1 mem⟩
  rw [dist_stretchedTarget] at short
  rw [point_stretch, difference_point] at short ⊢
  have nonzero : (fun k => (if k = i then (r : ℤ) else 0) - w k * if k = i then (m + 1 : ℤ) else 1) ≠ 0 := fun h => by
    have := congrFun h i
    simp only [ite_true, Pi.zero_apply, hr, Int.emod_def] at this
    exact hi ⟨z i / (m + 1) + w i, by linarith⟩
  exact ⟨B.point_mem _, mt B.point_eq_zero.1 nonzero, short.antisymm (B.minDist_le_point nonzero)⟩

/-- A shortest vector is a nonzero lattice vector with the least sum of squares. -/
theorem isShortest_toReal (B : IntBasis) (u : Fin B.dim → Binary ℤ) : IsShortest B.lattice (toReal u) ↔
    (toReal u ∈ B.lattice ∧ ∃ j, (u j).val ≠ 0) ∧ ∀ v, toReal v ∈ B.lattice ∧ (∃ j, (v j).val ≠ 0) →
      ∑ j, ((u j).val : ℚ) ^ 2 ≤ ∑ j, ((v j).val : ℚ) ^ 2 := by
  have nonzero (v : Fin B.dim → Binary ℤ) : (∃ j, (v j).val ≠ 0) ↔ toReal v ≠ 0 := by simp [PiLp.ext_iff]
  have le (v : Fin B.dim → Binary ℤ) :
      ∑ j, ((u j).val : ℚ) ^ 2 ≤ ∑ j, ((v j).val : ℚ) ^ 2 ↔ ‖toReal u‖ ≤ ‖toReal v‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_toReal_sq, norm_toReal_sq, ← Rat.cast_le (K := ℝ)]
    push_cast
    rfl
  simp only [nonzero, le, isShortest_iff]
  refine ⟨fun ⟨mem, ne, h⟩ => ⟨⟨mem, ne⟩, fun v hv => h _ hv.1 hv.2⟩,
    fun ⟨⟨mem, ne⟩, h⟩ => ⟨mem, ne, fun v hv ne => ?_⟩⟩
  obtain ⟨z, rfl⟩ := mem_lattice.1 hv
  exact h _ ⟨hv, ne⟩

end IntBasis

@[ptime] theorem ptime_stretchedTarget {α : Type} {e : α → Tree} {B : α → IntBasis} {i m r : α → ℕ} (hB : PTime e B)
    (hi : PTime e i) (hm : PTime e m) (hr : PTime e r) : PTime e fun a => (B a).stretchedTarget (i a) (m a) (r a) := by
  simp only [IntBasis.stretchedTarget, IntBasis.stretch, IntBasis.point]
  polytime

/-- The choices to be tried: a coordinate, the number `p - 1`, and a multiple. -/
abbrev Guess (n : ℕ) := Fin (n + 1) × Fin (8 * n + 1) × Fin (8 * n + 1)

/-- **Corollary 11.5(ii).** Decoding solves the unique shortest vector problem, with the gap as its factor. -/
theorem DecodingIsEasy.uniqueSVP (easy : DecodingIsEasy widerGap) : UniqueSVPIsEasy widerGap := by
  obtain ⟨A, hA, often⟩ := easy
  have calls := hA.call (e := ext enc fun p : ℕ × IntBasis => Guess p.1)
    (n := fun p => (p.1.1, p.1.2.stretchedTarget p.2.1 p.2.2.1 p.2.2.2))
    (.pair (by ptime) (ptime_stretchedTarget (by ptime) (by ptime) (by ptime) (by ptime)))
  obtain ⟨best, hbest, fails⟩ := exists_psample_best (e := enc) (Y := fun p : ℕ × IntBasis => Fin p.2.dim → Binary ℤ)
    (attempt := fun p (g : Guess p.1) => (A (p.1, p.2.stretchedTarget g.1 g.2.1 g.2.2)).map (p.2.difference g.1 g.2.2))
    _ (fun p => p.2.isShortest_toReal) (by ptime)
    (PSample.map (X := fun p : Σ p : ℕ × IntBasis, Guess p.1 => Fin p.1.2.dim → Binary ℤ) calls
      (by unfold IntBasis.difference IntBasis.point; polytime))
    ((pdec_mem_lattice (B := fun p : Σ p : ℕ × IntBasis, Fin p.2.dim → Binary ℤ => p.1.2) (by ptime) .var).and
      (by polytime)) (by polytime)
  refine ⟨best, samplable_iff.2 hbest, (often.and_eventually (eventually_ge_atTop 1)).mono ?_⟩
  rintro n ⟨solves, hn⟩ B ⟨rank, u, ⟨mem, ne, shortest⟩, unique⟩
  obtain ⟨z, rfl⟩ := IntBasis.mem_lattice.1 mem
  have pos := two_pos.trans_le (two_le_widerGap hn)
  obtain ⟨p, prime, large, small⟩ := Nat.exists_prime_lt_and_le_two_mul (4 * n) (by omega)
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  -- The prime does not divide every coordinate, or else `u / p` would be a lattice vector.
  obtain ⟨i, hi⟩ : ∃ i, ¬(m + 1 : ℤ) ∣ z i := not_forall.1 fun all => by
    choose y hy using all
    obtain ⟨k, hk⟩ := B.exists_int_of_shortest (y := y) (c := 1 / (m + 1)) (mt B.point_eq_zero.2 ne) shortest
      fun i => by rw [hy]; push_cast; field_simp
    have : (1 : ℤ) = k * (m + 1) := mod_cast (div_eq_iff (by positivity)).1 hk
    exact absurd (Int.le_of_dvd one_pos (Dvd.intro_left k this.symm)) (by omega)
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg (z i) (by omega : (m + 1 : ℤ) ≠ 0))
  have residue := Int.emod_lt_of_pos (z i) (by omega : (0 : ℤ) < m + 1)
  obtain ⟨⟨y, hy, near⟩, reveals⟩ := IntBasis.stretchedTarget_spec shortest hr.symm hi
  have sparse := IntBasis.le_minDist_stretch shortest unique prime ((widerGap_le hn).trans (mod_cast large.le)) hi
  calc 2 / 3 ≤ _ := solves (B.stretchedTarget i m r)
        ⟨rank, y, hy, near.trans ((le_div_iff₀' pos).2 (shortest ▸ sparse))⟩
    _ ≤ _ := Law.pr_mono _ reveals
    _ ≤ _ := pr_le_of_le_prod (fails (n, B)) ((⟨i, by omega⟩, ⟨m, by omega⟩, ⟨r, by omega⟩) : Guess n)

end LatticeGap
