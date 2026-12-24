import FunctionInversion.Verifier.Rounds
import FunctionInversion.Trees.Information

/-!
# The round's segment looks uniform

Lemma 8.1. The chain rule takes the small amount that is known about the function and divides it among the histories of
the extra locations. Their number is random, so the next history gets only an average share, which is divided again
among the segments of its run.
-/

noncomputable section
namespace FunctionInversion
open Finset

/-- The average increment of a sequence. -/
theorem ex_increment (N : ℕ) [NeZero N] (a : ℕ → ℝ) : 𝐄 i : Fin N, (a (i + 1) - a i) = (a N - a 0) / N := by
  rw [ex_unif, Fin.sum_univ_eq_sum_range (fun i => a (i + 1) - a i), sum_range_sub, Fintype.card_fin]

variable [Parameters]

/-- If a sequence has done all its growing half way, then its average increment is at most `1 / I` of its average
growth. This is why the runs are padded. -/
theorem ex_increment_le {a : ℕ → ℝ} (grows : ∀ i, a 0 ≤ a i) (stops : ∀ i, a (I + i) = a I) :
    𝐄 i : Fin (2 * I), (a (i + 1) - a i) ≤ (𝐄 i : Fin (2 * I), a i - a 0) / I := by
  have halves : I * a 0 + I * a I ≤ ∑ i ∈ range (2 * I), a i := by
    have early : I * a 0 ≤ ∑ i ∈ range I, a i := by simpa using sum_le_sum fun i (_ : i ∈ range I) => grows i
    simpa [two_mul, sum_range_add, stops] using early
  rw [ex_increment, ex_unif, Fin.sum_univ_eq_sum_range a, Fintype.card_fin, show a (2 * I) = a I by rw [two_mul, stops]]
  calc (a I - a 0) / (2 * I : ℕ) = ((I * a 0 + I * a I) / (2 * I : ℕ) - a 0) / I := by push_cast; field_simp; ring
    _ ≤ _ := by gcongr

variable [Setting] {m : ℕ} {μ : Law ((U → Y) × List Round)} {ν : Law (List Round)} {d : ℝ}

/-- The statistical distance between the round's transcript and the transcript on a uniform extension, each taken
together with the earlier rounds and the configuration. -/
def segmentBias (μ : Law ((U → Y) × List Round)) (e : Fin (m + 1) → Location) : ℝ :=
  statDist (forget (knownWithSegment · e) μ) (forget (known · e) μ)

/-- A random segment gets at most `1 / I` of the information that a random history adds. -/
theorem segment_share (close : KLAtMost μ ((unif (U → Y)).prod ν) d) (extra : Fin m → Location) :
    𝐄 e₀ : Location, 2 * segmentBias μ (Fin.cons e₀ extra) ^ 2 ≤
      (𝐄 e₀ : Location, information μ ν (known · (Fin.cons e₀ extra)) - information μ ν (known · extra)) / I := by
  -- What is known after `i` segments of the run of `y`.
  let S (y : Y) (i : ℕ) (Z : List Round) (f : U → Y) := known Z extra f ∪ (tree y).first (i * t) f
  have chain (y : Y) {i j : ℕ} (le : i ≤ j) := chain_rule (S := S y i) (S' := S y j) close
    (fun Z => (known_adaptive Z extra).union (Tree.adaptive _ _))
    fun Z f => union_subset_union_right (Tree.first_mono _ (Nat.mul_le_mul_right t le) f)
  have before (e₀ : Location) : (known · (Fin.cons e₀ extra)) = S e₀.1 e₀.2 := by funext Z f; exact known_cons _ _
  have after (e₀ : Location) : (knownWithSegment · (Fin.cons e₀ extra)) = S e₀.1 (e₀.2 + 1) := by
    funext Z f; simp only [knownWithSegment_cons, throughSegment, S, Nat.succ_mul]
  have start (y : Y) : S y 0 = (known · extra) := by simp [S]
  have stops (y : Y) (i : ℕ) : S y (I + i) = S y I := by
    funext Z f
    simp only [S, add_mul, I_mul_t]
    rw [Subset.antisymm (Setting.depth y _ f) ((tree y).first_mono (Nat.le_add_right L (i * t)) f)]
  have each (y : Y) : 𝐄 i : Fin (2 * I), 2 * statDist (forget (S y (i + 1)) μ) (forget (S y i) μ) ^ 2 ≤
      (𝐄 i : Fin (2 * I), information μ ν (S y i) - information μ ν (S y 0)) / I :=
    (Law.ex_mono _ fun i : Fin (2 * I) => chain y (Nat.le_succ i)).trans <|
      ex_increment_le (a := fun i => information μ ν (S y i))
        (fun i => sub_nonneg.1 (le_trans (by positivity) (chain y i.zero_le))) fun i => congrArg _ (stops y i)
  simpa only [segmentBias, before, after, start, ex_unif_pair, Law.ex_div_const, Law.ex_sub, Law.ex_const]
    using (unif Y).ex_mono each

/-- **Lemma 8.1.** With a random number of extra locations, the round's transcript is within `1 / P ^ 7` of the
transcript on a uniform extension. -/
theorem segment_looks_uniform (close : KLAtMost μ ((unif (U → Y)).prod ν) ((P : ℝ) ^ 8 * m₀)) :
    𝐄 j : Fin m₀, 𝐄 e : Fin (m₀ + j + 1) → Location, segmentBias μ e ≤ 1 / (P : ℝ) ^ 7 := by
  -- The information in the earlier rounds and `m` random histories.
  let Φ (m : ℕ) := 𝐄 extra : Fin m → Location, information μ ν (known · extra)
  have bounded {m : ℕ} (extra : Fin m → Location) := forget_klAtMost close (known_adaptive · extra)
  have total : Φ (m₀ + m₀) - Φ m₀ ≤ (P : ℝ) ^ 8 * m₀ :=
    (sub_le_self _ (Law.ex_nonneg _ _ fun extra => klDiv_nonneg (bounded extra).1)).trans
      (Law.ex_le_const _ fun extra => (bounded extra).2)
  have step (m : ℕ) : (𝐄 e : Fin (m + 1) → Location, segmentBias μ e) ^ 2 ≤ (Φ (m + 1) - Φ m) / I := by
    refine (Law.ex_sq_le _ _).trans ((Law.ex_mono _ fun e => le_mul_of_one_le_left (sq_nonneg _) one_le_two).trans ?_)
    simpa only [Φ, ex_locations_cons, Law.ex_div_const, Law.ex_sub] using
      (unif (Fin m → Location)).ex_mono (segment_share close)
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ((Law.ex_sq_le _ _).trans ?_)
  calc _ ≤ 𝐄 j : Fin m₀, (Φ (m₀ + (j + 1)) - Φ (m₀ + j)) / I := Law.ex_mono _ fun j => step _
    _ = (Φ (m₀ + m₀) - Φ m₀) / m₀ / I := by rw [Law.ex_div_const, ex_increment m₀ fun j => Φ (m₀ + j)]; rfl
    _ ≤ (P : ℝ) ^ 8 * m₀ / m₀ / I := by gcongr
    _ = (1 / (P : ℝ) ^ 7) ^ 2 := by rw [cast_I]; field_simp

end FunctionInversion
