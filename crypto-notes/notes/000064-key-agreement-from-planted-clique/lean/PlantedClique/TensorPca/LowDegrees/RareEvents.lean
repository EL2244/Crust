import PlantedClique.TensorPca.LowDegrees.Detection
import PlantedClique.TensorPca.LowDegrees.Maps
import PlantedClique.TensorPca.LowDegrees.Recovery

/-!
# Rare events stay rare under a tame signal

This joins Steps 3 and 4 of Lemma 14.9, and is the only use of the hardness of tensor PCA at high orders. A test that
notices a tame signal but almost never accepts noise gives a detector of spikes, and a detector finds the secret at the
next order.
-/

noncomputable section

namespace PlantedClique.Pca

open CliqueToHypergraph Filter Finset Matrix

variable {I : Type} [Fintype I] {P n j N Y Z : ℕ} {μ : Random (I → ℝ)} {f : (I → Bool) → ℝ} {ν p : ℝ}

/-! ## The detector -/

/-- Let a test accept a tame signal with probability `p`. On an instance whose strength is on the grid, the reduction
guesses this strength, and the test accepts with probability about `p / N`. So the alarm is seldom much below the square
of that. -/
theorem exists_alarm_on_grid [DecidableEq I] {Λ ζ : ℝ} (N : ℕ) (tame : Tame n j Λ μ) (hν : 1 ≤ ν)
    (nonneg : ∀ y, 0 ≤ f y) (bounded : ∀ y, |f y| ≤ 1) (hn : 0 < n) (hΛ : 0 < Λ) (hζ : 0 < ζ) (hp : 0 < p)
    (often : p ≤ μ.ex (accepts ν f)) : ∃ M : Law (OnLegs I n j), (∀ a ∈ M.support, a.opNorm ≤ 1) ∧
      ∀ x, l2Norm x = 1 → ∀ g : Fin (2 * N + 1), Λ ≤ |meshPoint g| → ((gaussian _).pr fun G =>
        alarm ν M f (spiked (√n ^ j * meshPoint g) x G) ≤ ζ * (p / 2 / (2 * N + 1)) ^ 2 / 2) ≤ 2 * ζ := by
  obtain ⟨M, small, share⟩ := tame.exists_maps (φ := accepts ν f) (L := Fintype.card I + 1) N hn hΛ (half_pos hp)
    (Nat.cast_add_one_pos _) (by unfold accepts; fun_prop) (fun _ => Law.ex_nonneg _ _ nonneg)
    fun S S' => (accepts_lipschitz hν bounded S S').trans (by gcongr; linarith)
  refine ⟨M, small, fun x hx g strong => ?_⟩
  exact pr_no_alarm_le (w := (√n ^ j * meshPoint g) • tensorPower _ x) small nonneg bounded (by positivity) hζ
    ((div_le_iff₀' (by positivity)).2 (by linarith [share x g hx strong]))

/-- An event that is rare at all strengths on a fine grid is rare at the strengths in between. -/
theorem pr_spiked_le_of_grid {E : Tensor P n → Prop} {x : Fin n → ℝ} {σ s δ : ℝ} (hE : Measurable E) (hx : l2Norm x = 1)
    (hn : 0 < n) (fine : 200 * n ≤ N) (strong : 0.01 / n ≤ |s|) (weak : |s| ≤ 1)
    (onGrid : ∀ g : Fin (2 * N + 1), 0.005 / n ≤ |meshPoint g| →
      ((gaussian _).pr fun G => E (spiked (σ * meshPoint g) x G)) ≤ δ) :
    ((gaussian _).pr fun G => E (spiked (σ * s) x G)) ≤ δ + |σ| / N := by
  obtain ⟨g, near⟩ := exists_meshPoint (N := N) (by omega) weak
  rw [abs_sub_comm] at near
  have mesh : 1 / N ≤ (0.01 / n - 0.005 / n : ℝ) :=
    calc _ ≤ (1 / (200 * n : ℕ) : ℝ) := by gcongr
      _ = _ := by push_cast; ring
  have stillStrong : 0.005 / n ≤ |meshPoint g| := by linarith [abs_sub_abs_le_abs_sub s (meshPoint g)]
  have moved : |σ * s - σ * meshPoint g| ≤ |σ| / N := by
    rw [← mul_sub, abs_mul, ← mul_one_div]
    gcongr
  exact (pr_spiked_le hx _ _ E hE).trans (add_le_add (onGrid g stillStrong) moved)

/-- A detector that may err once in `Y` calls guesses the strength of the spike on a grid of mesh `1 / (200 Y²)`. If the
test accepts the signal with probability `p`, then the detector's level `t` is `p²` divided by this number. -/
def detectorLoss (Y : ℕ) : ℕ := 160 * Y * (2 * (200 * Y ^ 2) + 1) ^ 2

/-- A test that accepts the signal with probability `p`, and noise with probability well below `p²`, gives a
detector. -/
theorem exists_detector [DecidableEq I] (tame : Tame n j (0.005 / n) μ) (hν : 1 ≤ ν) (few : Fintype.card I < Z)
    (nonneg : ∀ y, 0 ≤ f y) (bounded : ∀ y, |f y| ≤ 1) (hn : 0 < n) (side : n ≤ Y) (ratio : √n ^ j ≤ Y) (hp : 0 < p)
    (often : p ≤ μ.ex (accepts ν f)) (visible : 1 / Z ≤ p ^ 2 / detectorLoss Y)
    (rare : (unif _).ex f ≤ p ^ 2 / (Y * detectorLoss Y : ℕ)) :
    ∃ M : Law (OnLegs I n j), Detector (√n ^ j) (1 / Y) (p ^ 2 / detectorLoss Y) Z (alarm ν M f) := by
  have hY : (0 : ℝ) < Y := Nat.cast_pos.2 (by omega)
  have level := (one_div_pos.2 (Nat.cast_pos.2 (Nat.zero_lt_of_lt few))).trans_le visible
  -- The alarm is quiet on noise, and loud at the strengths on the grid.
  let N := 200 * Y ^ 2
  obtain ⟨M, small, onGrid⟩ :=
    exists_alarm_on_grid (ζ := 1 / (4 * Y)) N tame hν nonneg bounded hn (by positivity) (by positivity) hp often
  rw [show 1 / (4 * Y) * (p / 2 / (2 * N + 1)) ^ 2 / 2 = 5 * (p ^ 2 / detectorLoss Y) by
    push_cast [detectorLoss, N]; field_simp; ring] at onGrid
  have measurable : Measurable (alarm ν M f) := by unfold alarm; fun_prop
  refine ⟨M, {
    measurable, visible
    lipschitz := fun T T' => (alarm_lipschitz hν small bounded T T').trans (by gcongr)
    quiet := (pr_alarm_on_noise_le small nonneg bounded level).trans <|
      (div_le_iff₀ level).2 (rare.trans_eq (by push_cast; ring))
    loud := fun x s hx strong weak => ?_ }⟩
  -- Every other strength is close to the grid.
  have fine : 200 * n ≤ N := Nat.mul_le_mul_left _ (side.trans (Nat.le_self_pow two_ne_zero Y))
  calc _ ≤ 2 * (1 / (4 * Y)) + |√n ^ j| / N :=
        pr_spiked_le_of_grid (measurable.le' measurable_const) hx hn fine strong weak (onGrid x hx)
    _ ≤ 2 * (1 / (4 * Y)) + Y / (2 * Y ^ 2) := by
        rw [abs_of_nonneg (by positivity)]
        push_cast [N]
        gcongr
        norm_num
    _ = 1 / Y := by field_simp; ring

/-- So such a test solves tensor PCA at the next order. How rare it has to be on noise depends only on a bound `B` on
the number of entries of an instance, and not on the size `Z` of the test. -/
theorem pcaSolvable_of_rare_event : ∃ K c : ℕ, ∀ (I : Type) [Fintype I] (n j B Z : ℕ) (μ : Random (I → ℝ))
    (f : (I → Bool) → ℝ) (ν : ℝ), 2 ≤ n → n ^ (2 * j + 1) ≤ B → B ≤ Z → Fintype.card I ≤ Z → 1 ≤ ν →
    Tame n j (0.005 / n) μ → Tossable Z f → (∀ y, 0 ≤ f y) →
    1 / Z ≤ μ.ex (accepts ν f) → (unif _).ex f ≤ μ.ex (accepts ν f) ^ 2 / (B ^ c : ℕ) →
      PcaSolvable (2 * j + 1) n (√n ^ j) (Z ^ K) := by
  classical
  obtain ⟨C, efficient⟩ := realTest_alarm
  obtain ⟨K, solves⟩ := Detector.pcaSolvable C
  apply Exists.intro
  apply Exists.intro
  intro I _ n j B Z μ f ν hn size hZ few hν tame test nonneg often rare
  have side : n ≤ B := (Nat.le_self_pow (by omega) n).trans size
  obtain ⟨_, _⟩ : 0 < B ∧ 0 < Z := by omega
  have ratio : √n ^ j ≤ B :=
    calc _ ≤ √n ^ (2 * (2 * j + 1)) := pow_le_pow_right₀ (Real.one_le_sqrt.2 (Nat.one_le_cast.2 (by omega))) (by omega)
      _ ≤ _ := by rw [pow_mul, Real.sq_sqrt n.cast_nonneg]; exact_mod_cast size
  have reliable : B ≤ reliability B := (Nat.le_self_pow (by omega) B).trans (Nat.le_mul_of_pos_left _ (by omega))
  let loss := detectorLoss (reliability B)
  have : 0 < loss := by unfold loss detectorLoss reliability; positivity
  have : 0 < reliability B := by omega
  -- The test gives a detector that is as reliable as the solver needs.
  obtain ⟨M, detects⟩ := exists_detector (Z := Z ^ 2 * loss + 5 * Z) tame hν (by omega) nonneg test.bounded (by omega)
    (side.trans reliable) (ratio.trans (Nat.cast_le.2 reliable)) (lt_of_lt_of_le (by positivity) often) le_rfl
    (visible := calc _ ≤ (1 / (Z ^ 2 * loss : ℕ) : ℝ) := by gcongr; omega
      _ = (1 / Z) ^ 2 / loss := by push_cast; ring
      _ ≤ μ.ex (accepts ν f) ^ 2 / loss := by gcongr)
    (rare := rare.trans (by gcongr; unfold detectorLoss reliability; poly_size))
  -- The detector is efficient, so it finds the secret.
  exact solves _ n B _ _ _ _ (by omega) side (by rwa [abs_of_nonneg (by positivity)]) (by omega) (by omega) (by omega)
    ((efficient I _ Z ν M f test).mono (by omega) le_rfl) detects _
    (by simp only [ge_iff_le, loss, detectorLoss, reliability]; poly_size)

/-! ## Contiguity -/

/-- The signs that are tossed for a sample of `μ` plus noise, after they have been weakened. -/
def tossed (ν : ℝ) (μ : Random (I → ℝ)) : Law (I → Bool) := μ.mixture fun S => signs fun i => tossMean ν (S i) / 4

/-- (Odd-order), with the legs counted in pairs. -/
theorem eventually_unsolvable (odd : HardAtOddOrders) (pos : 0 < j) (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, ¬PcaSolvable (2 * j + 1) n (√n ^ j) (n ^ C) := by
  have ratio (n : ℕ) : (n : ℝ) ^ ((2 * j : ℕ) / 4 : ℝ) = √n ^ j := by
    rw [← Real.rpow_natCast, ← Real.rpow_div_two_eq_sqrt _ n.cast_nonneg]
    exact congrArg _ (by push_cast; ring)
  simpa only [ratio] using odd (2 * j) (by omega) (even_two_mul j) C

/-- A test that violates contiguity accepts with a noticeable probability `p`, and accepts noise with a probability
`p₀` that is well below `p²`. -/
private theorem noticeable_and_rare {c p₀ δ : ℝ} (hc : 1 ≤ c) (hp₀ : 0 ≤ p₀) (hδ : 0 ≤ δ) (fails : c * √p₀ + δ < p) :
    δ ≤ p ∧ p₀ ≤ p ^ 2 / c := by
  have root : 0 ≤ c * √p₀ := by positivity
  refine ⟨by linarith, (le_div_iff₀' (by positivity)).2 ?_⟩
  calc c * p₀ ≤ c ^ 2 * p₀ := mul_le_mul_of_nonneg_right (le_self_pow₀ hc two_ne_zero) hp₀
    _ = (c * √p₀) ^ 2 := by rw [mul_pow, Real.sq_sqrt hp₀]
    _ ≤ p ^ 2 := pow_le_pow_left₀ root (by linarith) 2

/-- **The signs of a tame signal of weight `1 / (200 n)` are contiguous,** in the sense of Definition 10.5. This is to
Part III what Lemma 10.4 is to Part II. -/
theorem contiguous_of_tame (odd : HardAtOddOrders) (j : ℕ) : ∃ c : ℕ, ∀ C : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ (I : Type) [Fintype I] (μ : Random (I → ℝ)) (ν : ℝ), Fintype.card I ≤ n ^ C → 1 ≤ ν → Tame n j (0.005 / n) μ →
      Contiguous ((n : ℝ) ^ c) (n ^ C) (tossed ν μ) := by
  obtain ⟨K, c, solves⟩ := pcaSolvable_of_rare_event
  -- We use hardness at the order `2 j + 3`. The spare pair of legs makes sure that this is at least 3.
  refine ⟨(2 * j + 3) * c, fun C => ?_⟩
  filter_upwards [eventually_unsolvable odd j.succ_pos ((2 * j + 3 + C) * K), eventually_ge_atTop 2]
    with n hard hn I _ μ ν few hν tame f test nonneg
  have pos : 0 < n := by omega
  have larger : n ^ C ≤ n ^ (2 * j + 3 + C) := Nat.pow_le_pow_right pos (by omega)
  rw [show (tossed ν μ).ex f = μ.ex (accepts ν f) from μ.ex_mixture f, pow_mul, ← Nat.cast_pow, ← Nat.cast_pow]
  -- A test for which the bound fails would solve tensor PCA of that order.
  by_contra! fails
  obtain ⟨noticeable, rare⟩ := noticeable_and_rare (Nat.one_le_cast.2 (Nat.pow_pos (Nat.pow_pos pos)))
    (Law.ex_nonneg _ _ nonneg) (by positivity) fails
  rw [pow_mul] at hard
  exact hard <| solves I n (j + 1) (n ^ (2 * j + 3)) _ μ f ν hn le_rfl (Nat.pow_le_pow_right pos (by omega))
    (few.trans larger) hν (tame.mono j.le_succ le_rfl) (test.mono larger) nonneg (le_trans (by gcongr) noticeable) rare

end PlantedClique.Pca
