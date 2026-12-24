import CoinFlipping.Teams.Increments

/-!
# Lemma 8.7, Step 1: truncation

If `g` is correlated with `f`, there are sets `W i` on which coordinate `i` matters to `g`, and which carry a
noticeable part of the weight of the well-predicted Fourier terms of `f`, without too much of it at any one point.
The paper's three uses of the Cauchy–Schwarz inequality are gathered into one pointwise inequality.
-/

noncomputable section

namespace CoinFlipping.Step

open Cube Finset

variable {n : ℕ}

local notation "Ω" => Fin n → Bool
local notation "𝔼" => Law.ex (unif (Fin n → Bool))

/-- The paper's `xᵢ φᵢ`: the Fourier terms of `f` that lie in the family `good` and start at `i`. -/
def goodPart (f : Ω → Bool) (good : Finset (Finset (Fin n))) (i : Fin n) : Ω → ℝ :=
  part {S ∈ startingAt i | S ∈ good} fun x => bitSign (f x)

/-- The sets `W i` toward which the coalition will steer, with the two inequalities (8.3). -/
structure Targets (φ : Fin n → Ω → ℝ) (g : Ω → ℝ) (κ θ : ℝ) where
  W : Fin n → Set Ω
  known : ∀ i, DependsOn ((W i).indicator fun x => φ i x ^ 2) (Set.Ioi i)
  matters : ∀ i, ∀ x ∈ W i, κ ^ 2 ≤ increment i g x ^ 2
  spread : ∀ x, ∑ i, (W i).indicator (fun x => φ i x ^ 2) x ≤ 4 / θ ^ 2
  heavy : θ ^ 2 / 4 ≤ ∑ i, 𝔼 ((W i).indicator fun x => φ i x ^ 2)

theorem sum_sum_coeff_sq_le (f : Ω → Bool) (E : Finset (Fin n) → Prop) [DecidablePred E] :
    ∑ i, ∑ S ∈ startingAt i with E S, coeff (fun x => bitSign (f x)) S ^ 2 ≤ (spectralSample f).pr E := by
  simp only [sum_filter, sum_sum_startingAt, Law.pr_eq, ex_spectralSample, mul_ite, mul_one, mul_zero]
  exact sub_le_self _ (by split_ifs <;> positivity)

/-- The differences of `f` are close to their good parts if the spectral sample is usually good. -/
theorem sum_ex_sub_goodPart_sq_le (f : Ω → Bool) (good : Finset (Finset (Fin n))) :
    ∑ i, (𝔼 fun x => (increment i (fun y => bitSign (f y)) x - goodPart f good i x) ^ 2) ≤
      (spectralSample f).pr (· ∉ good) := by
  have rest (i : Fin n) (x : Ω) : increment i (fun y => bitSign (f y)) x - goodPart f good i x =
      part {S ∈ startingAt i | S ∉ good} (fun y => bitSign (f y)) x := by
    simp only [increment, goodPart, part]
    rw [sub_eq_iff_eq_add', sum_filter_add_sum_filter_not]
  simp only [rest, ex_part_sq]
  exact sum_sum_coeff_sq_le f _

/-- The four terms into which the paper splits `fᵢ gᵢ`. Either `gᵢ` is small, or the sum of the `φ²` has overflowed
(`u = 1`), or the point is a target (`v = φ²`). -/
private theorem four_terms {θ κ a b φ u v : ℝ} (hθ : 0 ≤ θ) (hκ : 0 ≤ κ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : b ^ 2 ≤ κ ^ 2 ∨ u = 1 ∨ v = φ ^ 2) :
    θ * |a * b| ≤ θ * κ * |a| + (a - φ) ^ 2 / 2 + θ ^ 2 * b ^ 2 + θ ^ 2 / 8 * φ ^ 2 + 2 * (u * b ^ 2) + v / 2 := by
  have := mul_nonneg hu (sq_nonneg b)
  have := mul_nonneg (mul_nonneg hθ hκ) (abs_nonneg a)
  have := sq_nonneg (θ * b)
  have := sq_nonneg (θ * φ)
  rcases h with h | rfl | rfl
  · rw [abs_mul]
    linarith [mul_le_mul_of_nonneg_left (abs_le_of_sq_le_sq h hκ) (mul_nonneg hθ (abs_nonneg a)), sq_nonneg (a - φ)]
  all_goals
    rcases abs_choice (a * b) with h | h <;> rw [h]
    · linarith [sq_nonneg (a - φ - θ * b), sq_nonneg (θ * φ - 4 * b), sq_nonneg (φ - θ * b)]
    · linarith [sq_nonneg (a - φ + θ * b), sq_nonneg (θ * φ + 4 * b), sq_nonneg (φ + θ * b)]

/-- The weight of the `φ l` from coordinate `k` on. The paper's event `Hᵢ` is that `load φ i x ≤ Λ`. -/
private def load (φ : Fin n → Ω → ℝ) (k : ℕ) (x : Ω) : ℝ := ∑ l : Fin n with k ≤ l.1, φ l x ^ 2

private theorem dependsOn_load {φ : Fin n → Ω → ℝ} (known : ∀ i, DependsOn (φ i · ^ 2) (Set.Ioi i)) (i : Fin n) :
    DependsOn (load φ i) (Set.Ioi i) := fun _ _ h =>
  sum_congr rfl fun l hl => (known l).mono (Set.Ioi_subset_Ioi (Fin.le_def.2 (mem_filter.1 hl).2)) h

/-- Little of the variance of `g` comes after the load has passed `Λ`. -/
private theorem overflow_le {φ : Fin n → Ω → ℝ} (known : ∀ i, DependsOn (φ i · ^ 2) (Set.Ioi i))
    (total : ∑ i, (𝔼 fun x => φ i x ^ 2) ≤ 1) {g : Ω → ℝ} (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) {Λ : ℝ} (hΛ : 0 < Λ) :
    ∑ i : Fin n, (𝔼 fun x => (if Λ < load φ i x then 1 else 0) * increment i g x ^ 2) ≤ 1 / Λ / 4 := by
  have anti (k : ℕ) (x : Ω) : load φ (k + 1) x ≤ load φ k x :=
    sum_le_sum_of_subset_of_nonneg (fun l => by simp only [mem_filter]; grind) fun _ _ _ => sq_nonneg _
  have markov : ((unif Ω).pr fun x => Λ < load φ 0 x) ≤ 1 / Λ :=
    (Law.pr_gt_le _ (fun _ => sum_nonneg fun _ _ => sq_nonneg _) hΛ).trans
      (div_le_div_of_nonneg_right (by simpa [Law.ex_sum] using total) hΛ.le)
  refine (sum_ex_mul_increment_sq_le (u := fun k x => if Λ < load φ k x then 1 else 0)
    (fun _ _ => by split_ifs <;> norm_num) (fun k x => by split_ifs <;> linarith [anti k x])
    (fun i x y h => by simp only [dependsOn_load known i h]) g (1 / 2)).trans ?_
  refine le_trans ?_ (div_le_div_of_nonneg_right markov (by norm_num))
  rw [Law.pr_eq, ← Law.ex_div_const]
  exact Law.ex_mono _ fun x => by split_ifs <;> linarith [mul_nonneg (hg x).1 (sub_nonneg.2 (hg x).2)]

/-- **Step 1.** -/
theorem exists_targets {K θ : ℝ} (hK : 0 < K) (hθ : 0 < θ) {f : Ω → Bool} (hf : totalInfluence (unif _) f ≤ K)
    {good : Finset (Finset (Fin n))} (usual : 1 - θ ^ 2 / 4 ≤ (spectralSample f).pr (· ∈ good)) {g : Ω → ℝ}
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (correlated : θ ≤ |(unif Ω).covariance (fun x => bitSign (f x)) g|) :
    Nonempty (Targets (goodPart f good) g (θ / (4 * K)) θ) := by
  have error := sum_ex_sub_goodPart_sq_le f good
  have known (i : Fin n) : DependsOn (goodPart f good i · ^ 2) (Set.Ioi i) := dependsOn_part_sq (filter_subset _ _) _
  have total : ∑ i, (𝔼 fun x => goodPart f good i x ^ 2) ≤ 1 := by
    simp only [goodPart, ex_part_sq]
    exact (sum_sum_coeff_sq_le f _).trans (Law.pr_le_one _ _)
  generalize goodPart f good = φ at *
  let W (i : Fin n) : Set Ω := {x | (θ / (4 * K)) ^ 2 ≤ increment i g x ^ 2 ∧ load φ i x ≤ 4 / θ ^ 2}
  refine ⟨W, fun i x y h => ?_, fun i x hx => hx.1, fun x => ?_, ?_⟩
  · simp only [Set.indicator_apply, W, Set.mem_ofPred_eq, increment, dependsOn_load known i h, known i h,
      dependsOn_part_sq (Subset.refl _) g h]
  · -- Consider the least `i` for which `x ∈ W i`.
    classical
    simp only [Set.indicator_apply]
    rw [← sum_filter]
    rcases eq_empty_or_nonempty {i | x ∈ W i} with h | h
    · rw [h, sum_empty]; positivity
    obtain ⟨i, hi, least⟩ := exists_min_image _ Fin.val h
    exact le_trans (sum_le_sum_of_subset_of_nonneg (fun l hl => mem_filter.2 ⟨mem_univ l, least l hl⟩)
      fun _ _ _ => sq_nonneg _) (mem_filter.1 hi).2.2
  · have split (i : Fin n) (x : Ω) := four_terms (κ := θ / (4 * K)) (a := increment i (fun y => bitSign (f y)) x)
      (b := increment i g x) (φ := φ i x) (u := if 4 / θ ^ 2 < load φ i x then 1 else 0)
      (v := (W i).indicator (fun x => φ i x ^ 2) x) hθ.le (by positivity) (by split_ifs <;> norm_num)
      (Set.indicator_nonneg (fun _ _ => sq_nonneg _) x) <| (le_total _ _).imp_right fun large =>
        (lt_or_ge (4 / θ ^ 2) (load φ i x)).imp (ite_eq_left ·) fun h => Set.indicator_of_mem (s := W i) ⟨large, h⟩ _
    have sum := sum_le_sum (s := univ) fun i _ => (unif Ω).ex_mono (split i)
    simp only [Law.ex_add, Law.ex_const_mul, Law.ex_div_const, sum_add_distrib, ← mul_sum, ← sum_div] at sum
    have covariance : θ ≤ ∑ i, 𝔼 fun x => |increment i (fun y => bitSign (f y)) x * increment i g x| := by
      rw [← sum_ex_increment_mul] at correlated
      exact correlated.trans ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => Law.abs_ex_le _ _))
    have pivotal := mul_le_mul_of_nonneg_left ((sum_le_sum fun i _ => ex_abs_increment_le f i).trans hf)
      (by positivity : 0 ≤ θ * (θ / (4 * K)))
    have variance : ∑ i, (𝔼 fun x => increment i g x ^ 2) ≤ (1 - 0) ^ 2 / 4 := by
      simp only [sq (increment _ _ _), sum_ex_increment_mul, Law.covariance_self]
      exact Law.variance_le_of_bounded _ _ fun x _ => hg x
    have overflow := overflow_le known total hg (by positivity : 0 < 4 / θ ^ 2)
    rw [one_div_div] at overflow
    rw [Law.pr_not] at error
    rw [show θ * (θ / (4 * K)) * K = θ ^ 2 / 4 by field_simp] at pivotal
    linarith [mul_le_mul_of_nonneg_left covariance hθ.le, mul_le_mul_of_nonneg_left variance (sq_nonneg θ),
      mul_le_mul_of_nonneg_left total (sq_nonneg θ)]

end CoinFlipping.Step
