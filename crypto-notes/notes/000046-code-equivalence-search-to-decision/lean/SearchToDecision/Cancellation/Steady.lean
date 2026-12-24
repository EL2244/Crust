import SearchToDecision.Cancellation.Shear

/-!
# An eigenfunction varies near most of its mass

Let `G` be an eigenfunction of the walk with eigenvalue `1/p ≤ 1/2`, and call a point *steady* if `G` is nearly constant on its
neighbors. That constant is then the value at the point divided by `p`, so two neighbors can hardly both be steady. Since the
walk is positive semidefinite, a set that it nearly always leaves carries little of the mass of `G`. This is the first half of
the claim in the proof of Lemma 11.9.
-/

noncomputable section
namespace SearchToDecision.Cancellation
open Matrix
open Fintype (card)

variable {F ρ ι : Type} [Field F] [Fintype F] [Fintype ρ] [Fintype ι] (L : Matrix ρ ι F →+ Matrix ρ ι F)

/-- The mean of `G` after a step `L (d v)`. The map `L` will project `d` and `v` to subspaces. -/
def walk (G : Matrix ρ ι F → ℝ) (Y : Matrix ρ ι F) : ℝ := 𝔼 s : Step F ρ ι, G (Y + L (rankOne s))

/-- The walk is reversible. -/
theorem walk_symm (φ : Matrix ρ ι F → Matrix ρ ι F → ℝ) : 𝔼 Y, walk L (φ Y) Y = 𝔼 Y, walk L (φ · Y) Y := by
  simp only [walk]
  rw [Law.ex_comm, Law.ex_comm (unif (Matrix ρ ι F)), ← mean_of_leftInverse (fun s : Step F ρ ι => (-s.1, s.2))
    (fun s => (-s.1, s.2)) (by simp)]
  refine Law.ex_congr _ fun s => ?_
  have back : rankOne (-s.1, s.2) = -rankOne s := neg_vecMulVec _ _
  rw [← mean_add_right (L (rankOne s))]
  simp only [back, map_neg, add_neg_cancel_right]

theorem mean_mul_walk (g G : Matrix ρ ι F → ℝ) : 𝔼 Y, g Y * walk L G Y = 𝔼 Y, walk L g Y * G Y := by
  simpa only [walk, Law.ex_const_mul, Law.ex_mul_const] using walk_symm L fun Y Z => g Y * G Z

/-- The walk is the mean, over `d`, of the orthogonal projections that average over `v`. -/
theorem mean_sq_walk_le (g : Matrix ρ ι F → ℝ) : 𝔼 Y, walk L g Y ^ 2 ≤ 𝔼 Y, g Y * walk L g Y :=
  calc 𝔼 Y, walk L g Y ^ 2 ≤ 𝔼 Y, 𝔼 d : ρ → F, (𝔼 v : ι → F, g (Y + L (rankOne (d, v)))) ^ 2 :=
        Law.ex_mono _ fun Y => by rw [walk, ex_unif_pair]; exact Law.ex_sq_le _ _
    _ = 𝔼 d : ρ → F, 𝔼 v : ι → F, 𝔼 Y, g Y * g (Y + L (rankOne (d, v))) :=
        (Law.ex_comm ..).trans (Law.ex_congr _ fun d => mean_sq_shift _ (by simp [rankOne, vecMulVec_add]) g)
    _ = 𝔼 Y, g Y * walk L g Y := by simp only [walk, ex_unif_pair, Law.ex_comm _ (unif (Matrix ρ ι F)), Law.ex_const_mul]

variable {L} {G : Matrix ρ ι F → ℝ}

/-- An eigenfunction with eigenvalue 1 is unchanged by every step, and so by every sum of steps. -/
theorem add_eq_of_walk_eq (eigen : ∀ Y, walk L G Y = G Y) (Y R : Matrix ρ ι F) : G (Y + L R) = G Y := by
  classical
  have energy : 𝔼 Y, walk L (fun Z => (G Z - G Y) ^ 2) Y = 0 := by
    have expand (Y) : walk L (fun Z => (G Z - G Y) ^ 2) Y = walk L (fun Z => G Z ^ 2) Y - G Y ^ 2 := by
      rw [← eigen Y]
      exact Law.variance_eq _ _
    rw [Law.ex_congr _ expand, Law.ex_sub, walk_symm L fun _ Z => G Z ^ 2]
    simp [walk]
  have step (s : Step F ρ ι) (Y) : G (Y + L (rankOne s)) = G Y := by
    have atY := (Law.ex_eq_zero_iff _ fun Y => Law.ex_nonneg _ _ fun _ => sq_nonneg _).1 energy Y (mem_support_unif Y)
    simpa [sub_eq_zero] using (Law.ex_eq_zero_iff _ fun _ => sq_nonneg _).1 atY s (mem_support_unif s)
  induction R using Matrix.induction_on' generalizing Y with
  | h_zero => simp
  | h_add R R' h h' => rw [map_add, ← add_assoc, h', h]
  | h_std_basis r c x =>
    rw [← step (x • Pi.single r 1, Pi.single c 1) Y, rankOne, smul_vecMulVec, ← single_eq_single_vecMulVec_single]
    simp

variable (L G) in
/-- The variance of `G` on the neighbors of `Y`. -/
def localVariance (Y : Matrix ρ ι F) : ℝ := Var fun s : Step F ρ ι => G (Y + L (rankOne s))

/-- The steady points carry little of the mass of an eigenfunction. -/
theorem mean_steady_le {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 ≤ ε) (eigen : ∀ Y, p * walk L G Y = G Y) :
    𝔼 Y, (if localVariance L G Y ≤ ε * G Y ^ 2 then G Y else 0) ^ 2 ≤ 4 * ε * p ^ 2 * 𝔼 Y, G Y ^ 2 := by
  let steady (Y) := localVariance L G Y ≤ ε * G Y ^ 2
  let g (Y) := if steady Y then G Y else 0
  let deviation (Y Z) := if steady Y then (G Z - walk L G Y) ^ 2 else 0
  -- Of two steady neighbors, each would be about `p` times the other. So the walk nearly always leaves the steady points.
  have pointwise (Y Z) : g Y * g Z ≤ 2 * deviation Y Z + 2 * deviation Z Y := by
    by_cases hY : steady Y <;> by_cases hZ : steady Z <;> simp only [g, deviation, hY, hZ, ite_true, ite_false, mul_zero, zero_mul]
    · rw [← eigen Y, ← eigen Z]
      generalize walk L G Y = a, walk L G Z = b
      have : 0 ≤ (3 * p - 2) * (p - 2) * (a + b) ^ 2 := by bound
      linarith [sq_nonneg ((p + 1) * (a - b)), sq_nonneg (p * (a - b))]
    all_goals positivity
  have small : 𝔼 Y, walk L (deviation Y) Y ≤ ε * 𝔼 Y, g Y ^ 2 := by
    rw [← Law.ex_const_mul]
    refine Law.ex_mono _ fun Y => ?_
    by_cases hY : steady Y
    · simp only [g, deviation, hY, ite_true]
      exact hY
    · simp [g, deviation, hY, walk]
  have leaves : 𝔼 Y, g Y * walk L g Y ≤ 4 * ε * 𝔼 Y, g Y ^ 2 := by
    have : 𝔼 Y, g Y * walk L g Y ≤ 2 * (𝔼 Y, walk L (deviation Y) Y) + 2 * 𝔼 Y, walk L (deviation · Y) Y := by
      simp only [walk, ← Law.ex_const_mul, ← Law.ex_add]
      exact Law.ex_mono _ fun Y => Law.ex_mono _ fun s => pointwise _ _
    linarith [walk_symm L deviation]
  -- Their mass is `p` times the correlation of `G` with `walk L g`, which is small by Cauchy–Schwarz.
  have mass : 𝔼 Y, g Y ^ 2 = p * 𝔼 Y, walk L g Y * G Y := by
    rw [← mean_mul_walk, ← Law.ex_const_mul]
    refine Law.ex_congr _ fun Y => ?_
    rw [mul_left_comm, eigen]
    by_cases hY : steady Y <;> simp [g, hY, sq]
  have total : 0 ≤ 𝔼 Y, G Y ^ 2 := Law.ex_nonneg _ _ fun _ => sq_nonneg _
  have square : (𝔼 Y, g Y ^ 2) * (𝔼 Y, g Y ^ 2) ≤ (4 * ε * p ^ 2 * 𝔼 Y, G Y ^ 2) * 𝔼 Y, g Y ^ 2 := calc
    _ = p ^ 2 * (𝔼 Y, walk L g Y * G Y) ^ 2 := by rw [mass]; ring
    _ ≤ p ^ 2 * ((4 * ε * 𝔼 Y, g Y ^ 2) * 𝔼 Y, G Y ^ 2) := by grw [Law.ex_mul_sq_le, mean_sq_walk_le, leaves]
    _ = _ := by ring
  rcases le_or_gt (𝔼 Y, g Y ^ 2) 0 with zero | pos
  · exact zero.trans (by positivity)
  · exact le_of_mul_le_mul_right square pos

end SearchToDecision.Cancellation
