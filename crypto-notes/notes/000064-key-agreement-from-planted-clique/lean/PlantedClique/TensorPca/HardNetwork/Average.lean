import PlantedClique.TensorPca.HardNetwork.Terms

/-!
# The average over all networks (Step 3 of Lemma 14.10)

The secret contributes equally to the partial contractions of all `R` networks, and the noise does not. So in their
average the signal stays, and the noise falls by a factor `√R`.
-/

noncomputable section

namespace PlantedClique.Pca.HardNetwork

open CliqueToHypergraph Finset Matrix

variable {h m : ℕ} {s τ : ℝ} {v : Fin m → ℝ}

/-- The average of the partial contractions of all networks, with the signs `y u` on the node `u`. -/
def average (y : Node h → Triple m → Bool) (x : Fin m) : ℝ :=
  (unif (OpenNetwork h)).ex fun H => H.contract (fun u c => sgn (y u c)) x

/-- The part of the average in which the nodes of `S` take the noise. -/
def averageTerm (μ : Triple m → ℝ) (S : Node h → Bool) (y : Node h → Triple m → Bool) (x : Fin m) : ℝ :=
  (unif (OpenNetwork h)).ex fun H => H.term μ S y x

theorem average_eq_sum (μ : Triple m → ℝ) (y : Node h → Triple m → Bool) : average y = ∑ S, averageTerm μ S y :=
  funext fun x => by simp only [Finset.sum_apply, averageTerm, ← Law.ex_sum, sum_term, average]

private theorem ex_le_of_ex_sq_le {Ω : Type} {μ : Law Ω} {f : Ω → ℝ} {c : ℝ} (nonneg : 0 ≤ c)
    (le : (μ.ex fun ω => f ω ^ 2) ≤ c ^ 2) : μ.ex f ≤ c :=
  le_of_sq_le_sq ((μ.ex_sq_le f).trans le) nonneg

/-- If `f²` is at most an average of functions whose means are at most `c²`, then the mean of `f` is at most `c`. -/
private theorem ex_le_of_each {Ω ι : Type} {μ : Law Ω} (ν : Law ι) {f : Ω → ℝ} {g : ι → Ω → ℝ} {c : ℝ} (nonneg : 0 ≤ c)
    (each : ∀ i, μ.ex (g i) ≤ c ^ 2) (convex : ∀ ω, f ω ^ 2 ≤ ν.ex (g · ω)) : μ.ex f ≤ c :=
  ex_le_of_ex_sq_le nonneg (by grw [convex, Law.ex_comm, ν.ex_le_const each])

namespace Subcritical

variable (below : Subcritical s τ v) {S : Node h → Bool}

include below

/-- A part of the average with any noise in it has a small component along the secret. -/
theorem ex_abs_dotProduct_averageTerm_le (noisy : S ≠ fun _ => false) :
    ((onNodes h (spike τ v)).ex fun y => |v ⬝ᵥ averageTerm (spike τ v) S y|) ≤ (s ^ 3) ^ (2 * h + 1) / s := by
  have := below.pos
  refine ex_le_of_each (unif _) (by positivity) (fun H => below.ex_term_dotProduct_sq_le H noisy) fun y => ?_
  simpa only [sq_abs, dotProduct, averageTerm, Law.ex_sum, Law.ex_const_mul] using
    (unif (OpenNetwork h)).ex_sq_le fun H => v ⬝ᵥ H.term (spike τ v) S y

/-- **The signal.** The component of the average along the secret is close to `τ ^ (2h + 1)`. -/
theorem ex_abs_dotProduct_average_sub_le :
    ((onNodes h (spike τ v)).ex fun y => |v ⬝ᵥ average y - τ ^ (2 * h + 1)|)
      ≤ 2 ^ (2 * h + 1) * ((s ^ 3) ^ (2 * h + 1) / s) := by
  have := below.pos
  -- The term without noise is `τ ^ (2 h + 1) v`. We bound the others one by one.
  have rest (y : Node h → Triple m → Bool) : v ⬝ᵥ average y - τ ^ (2 * h + 1)
      = ∑ S ∈ univ.erase fun _ => false, v ⬝ᵥ averageTerm (spike τ v) S y := by
    have signal : averageTerm (spike τ v) (fun _ => false) y = τ ^ (2 * h + 1) • v :=
      funext fun x => by simp [averageTerm, term_spike _ below.unit]
    rw [sum_erase_eq_sub (mem_univ _), signal, dotProduct_smul, below.unit, smul_eq_mul, mul_one,
      average_eq_sum (spike τ v), dotProduct_sum]
  simp only [rest]
  grw [abs_sum_le_sum_abs, Law.ex_sum,
    sum_le_sum fun S noisy => below.ex_abs_dotProduct_averageTerm_le (ne_of_mem_erase noisy), erase_subset]
  simp [two_mul]

/-- A part of the average with any spike in it is short. -/
theorem ex_l2Norm_averageTerm_le (spiked : S ≠ fun _ => true) :
    ((onNodes h (spike τ v)).ex fun y => l2Norm (averageTerm (spike τ v) S y)) ≤ (s ^ 3) ^ (2 * h + 1) := by
  have := below.pos
  refine ex_le_of_each (unif _) (by positivity) (fun H => below.ex_term_sq_le H spiked) fun y => ?_
  rw [l2Norm_sq_real, Law.ex_sum]
  exact sum_le_sum fun x _ => Law.ex_sq_le _ _

/-- The mean square of a coordinate of the averaged noise is a mean over two networks. They are the same with
probability `1 / R`, and otherwise their correlation is at most `1 / m`. -/
theorem ex_averageNoise_sq_le (x : Fin m) :
    ((onNodes h (spike τ v)).ex fun y => averageTerm (spike τ v) (fun _ => true) y x ^ 2)
      ≤ (m : ℝ) ^ (3 * h + 1) * (1 / Fintype.card (OpenNetwork h) + 1 / m) := by
  classical
  have coincide (H : OpenNetwork h) :
      ((unif _).ex fun H' => if H = H' then 1 else 0) = 1 / (Fintype.card (OpenNetwork h) : ℝ) := by
    rw [ex_unif, sum_ite_eq, ite_eq_left (mem_univ _)]
  simp only [averageTerm, sq, ← Law.ex_mul_const]
  refine (Law.ex_comm _ _ _).trans_le (Law.ex_le_const _ fun H => ?_)
  simp only [← Law.ex_const_mul]
  refine (Law.ex_comm _ _ _).trans_le ((Law.ex_mono _ fun H' => below.ex_noise_mul_le H H' x).trans_eq ?_)
  rw [Law.ex_const_mul, Law.ex_add, Law.ex_const, coincide]

/-- So averaging over the networks shortens the term of pure noise. -/
theorem ex_l2Norm_averageNoise_le :
    ((onNodes h (spike τ v)).ex fun y => l2Norm (averageTerm (spike τ v) (fun _ => true) y))
      ≤ (s ^ 3) ^ (2 * h + 1) * (s / √(Fintype.card (OpenNetwork h)) + 1) := by
  have := below.pos
  have each := below.ex_averageNoise_sq_le (h := h)
  have many : (0 : ℝ) < Fintype.card (OpenNetwork h) := Nat.cast_pos.2 Fintype.card_pos
  generalize (Fintype.card (OpenNetwork h) : ℝ) = R at many each ⊢
  refine ex_le_of_ex_sq_le (by positivity) ?_
  simp only [l2Norm_sq_real, Law.ex_sum]
  calc _ ≤ _ := sum_le_sum fun x _ => each x
    _ = ((s ^ 3) ^ (2 * h + 1)) ^ 2 * ((s / √R) ^ 2 + 1 / s ^ 2) := by
      rw [Fin.sum_const, nsmul_eq_mul, below.side, div_pow, Real.sq_sqrt many.le]
      field_simp
      ring
    _ ≤ _ := by
      have small : 1 / s ^ 2 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ below.one_le) (sq_nonneg _)
      have : 0 ≤ s / √R := by positivity
      rw [mul_pow]
      gcongr
      linarith

/-- **The noise.** The more networks there are, the shorter their average is. -/
theorem ex_l2Norm_average_le : ((onNodes h (spike τ v)).ex fun y => l2Norm (average y))
    ≤ (s ^ 3) ^ (2 * h + 1) * (s / √(Fintype.card (OpenNetwork h)) + 2 ^ (2 * h + 1)) := by
  have each (S : Node h → Bool) : ((onNodes h (spike τ v)).ex fun y => l2Norm (averageTerm (spike τ v) S y))
      ≤ (s ^ 3) ^ (2 * h + 1) * ((if S = fun _ => true then s / √(Fintype.card (OpenNetwork h)) else 0) + 1) := by
    split_ifs with noise
    · exact noise ▸ below.ex_l2Norm_averageNoise_le
    · simpa using below.ex_l2Norm_averageTerm_le noise
  simp only [average_eq_sum (spike τ v)]
  grw [l2Norm_sum_le, Law.ex_sum, each]
  simp [← mul_sum, sum_add_distrib, two_mul]

end Subcritical

end PlantedClique.Pca.HardNetwork
