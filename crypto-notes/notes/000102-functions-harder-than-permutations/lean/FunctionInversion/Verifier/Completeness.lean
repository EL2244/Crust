import FunctionInversion.Verifier.Experiments
import FunctionInversion.Verifier.GoodRounds
import FunctionInversion.Verifier.HeavyPoints

/-!
# On an admissible function, the verifier counts many meetings

Lemma 8.5. A trial that selects a point passes, except in four rare cases:

1. the round is not good (`most_rounds_good`);
2. the point is not free (`rarely_on_other_runs`);
3. its truncated run contains a heavy point (`rarely_heavy`);
4. its test runs to the end, and so uses up `κL` points of the round's host (`tests_complete`).
-/

noncomputable section
namespace FunctionInversion
open Finset Real

variable [Parameters] [Setting] {m r : ℕ} {f : U → Y} {Z : List Round}

/-! ## Selected points are usually free -/

/-- The points on the runs of the earlier rounds' locations and of the extra locations. -/
def otherRuns (Z : List Round) (extra : Fin m → Location) (f : U → Y) : Finset U :=
  (Z.map Round.location ++ List.ofFn extra).toFinset.biUnion fun e => run e.1 f

/-- A point of the round's segment is free, unless it was covered or lies on one of these runs. -/
theorem free_of_not_covered {e : Fin (m + 1) → Location} {s : Fin t} {u : U} (point : pointAt (e 0) s f = some u)
    (uncovered : ¬Covered Z f u) (apart : u ∉ otherRuns Z (Fin.tail e) f) : u ∉ known Z e f := by
  simp only [otherRuns, mem_biUnion, List.mem_toFinset, List.mem_append, List.mem_map, List.mem_ofFn] at apart
  rw [mem_known, Fin.exists_fin_succ]
  rintro (⟨R, hR, h⟩ | h | h | ⟨a, h⟩)
  · exact apart ⟨_, .inl ⟨R, hR, rfl⟩, first_subset_run _ _ f h⟩
  · exact uncovered h
  · exact (mem_segment_of_pointAt point).2 h
  · exact apart ⟨_, .inr ⟨a, rfl⟩, first_subset_run _ _ f h⟩

/-- **Case 2.** There are at most `3 m₀` other runs, and the candidate is independent of them. -/
theorem rarely_on_other_runs (few : Z.length + m ≤ 3 * m₀) :
    𝐄 e : Fin (m + 1) → Location, Pr[s : Fin t | ∃ u ∈ otherRuns Z (Fin.tail e) f ∩ W f, candidate f (e 0) s = some u] ≤
      3 / (2 * (P : ℝ) ^ 6) := by
  simp only [ex_locations_cons, Fin.tail_cons, Fin.cons_zero]
  refine Law.ex_le_const _ fun extra => (Law.ex_mono _ fun e₀ => Law.pr_exists_mem_le _ _ _).trans ?_
  have size : #(otherRuns Z extra f ∩ W f) ≤ 3 * m₀ * L :=
    (card_le_card inter_subset_left).trans <| (card_biUnion_le_card_mul _ _ L fun e _ => card_run e.1 f).trans <|
      Nat.mul_le_mul_right L ((List.toFinset_card_le _).trans (by simpa using few))
  rw [Law.ex_sum]
  calc _ ≤ 3 * m₀ * L * (1 / (2 * n * (P : ℝ) ^ 4)) :=
        sum_le_mul (by exact_mod_cast size) (by positivity) fun u hu => (pr_candidate (mem_inter.1 hu).2).le
    _ = m₀ * (L * (P : ℝ) ^ 2) / n * (3 / (2 * (P : ℝ) ^ 6)) := by field_simp
    _ ≤ 3 / (2 * (P : ℝ) ^ 6) := mul_le_of_le_one_left (by positivity) ((div_le_one n_pos).2 m₀_le)

/-! ## One round -/

/-- Outside Cases 2 and 3, the tree that is tested for a selected point is its truncated run, which shares `κL` points
with the round's host. -/
theorem selected_shares_host (e : Fin (m + 1) → Location) {τ : Trial}
    (hτ : τ ∈ (drawTrial f (usable f Z) (e 0)).support) (selects : τ.entry ≠ 0) :
    (∃ u ∈ otherRuns Z (Fin.tail e) f ∩ W f, candidate f (e 0) τ.step = some u) ∨
      Meets (heavy (revealed Z e f)) (reach f (e 0).1) ∨
      κL ≤ #(run (e 0).1 f ∩ (roundTrees Z e f τ.step).first τ.entry f) := by
  obtain ⟨u, isCandidate, length, uncovered⟩ := selected_not_covered hτ selects
  obtain ⟨point, inW, host⟩ := (candidate_eq_some f).1 isCandidate
  obtain ⟨-, onHost, shares⟩ := mem_filter.1 (chosenHosts_subset f u host)
  refine or_iff_not_imp_left.2 fun apart => or_iff_not_imp_left.2 fun light => ?_
  have free := free_of_not_covered point uncovered fun h => apart ⟨u, mem_inter.2 ⟨h, inW⟩, isCandidate⟩
  rwa [length, roundTrees_eq Z e f point free <| disjoint_left.2 fun z inQ isHeavy =>
    light (not_disjoint_iff.2 ⟨z, isHeavy, mem_biUnion.2 ⟨u, mem_inter.2 ⟨onHost, inW⟩, inQ⟩⟩)]

/-- The four cases, for given locations. -/
theorem selected_le_passes_at (e : Fin (m + 1) → Location) :
    𝐄 τs ∼ samples (drawTrial f (usable f Z) (e 0)) k, entryCount τs ≤
      𝐄 τs ∼ samples (drawTrial f (usable f Z) (e 0)) k, roundPasses Z e f τs + k * 𝟙[¬Good Z e f] +
        k * Pr[s : Fin t | ∃ u ∈ otherRuns Z (Fin.tail e) f ∩ W f, candidate f (e 0) s = some u] +
        k * 𝟙[Meets (heavy (revealed Z e f)) (reach f (e 0).1)] + (P : ℝ) ^ 4 := by
  set trial := drawTrial f (usable f Z) (e 0)
  let Shares (τ : Trial) := κL ≤ #(run (e 0).1 f ∩ (roundTrees Z e f τ.step).first τ.entry f)
  have cases_two_three : Pr[τ ∼ trial | τ.entry ≠ 0] ≤
      Pr[s : Fin t | ∃ u ∈ otherRuns Z (Fin.tail e) f ∩ W f, candidate f (e 0) s = some u] +
        (𝟙[Meets (heavy (revealed Z e f)) (reach f (e 0).1)] + trial.pr Shares) := by
    grw [trial.pr_mono_support fun τ => selected_shares_host e, Law.pr_or_le, Law.pr_or_le]
    simp only [trial, drawTrial, ← ex_ind, Law.ex_bind, Law.ex_map, Law.ex_const, Shares, le_refl]
  have cases_one_four :
      k * trial.pr Shares ≤ 𝐄 τs ∼ samples trial k, roundPasses Z e f τs + k * 𝟙[¬Good Z e f] + (P : ℝ) ^ 4 := by
    by_cases good : Good Z e f
    · have host (V : Finset U) : (#(run (e 0).1 f ∩ V) : ℝ) / κL ≤ (P : ℝ) ^ 4 := (div_le_iff₀ κL_pos).2 <| by
        exact_mod_cast ((card_le_card inter_subset_left).trans (card_run _ f)).trans pow_mul_κL.ge
      have := (samples trial k).ex_mono fun τs =>
        (tests_complete (roundTrees Z e f) (run (e 0).1 f) f τs).trans (add_le_add le_rfl (host _))
      simpa [ex_samples_sum, ex_ind, Law.ex_add, roundPasses, good] using this
    · grw [trial.pr_le_one]
      simp [roundPasses, good]
  simp only [entryCount, ex_samples_sum, ex_ind]
  linarith only [mul_le_mul_of_nonneg_left cases_two_three k_pos.le, cases_one_four]

/-- The four cases, on average over the locations. -/
theorem selected_le_passes (admissible : Admissible f) (many : m₀ ≤ m) (few : Z.length + m ≤ 3 * m₀) :
    𝐄 R ∼ drawRound f Z, entryCount R.trials ≤
      𝐄 extra : Fin m → Location, 𝐄 R ∼ drawRound f Z, roundPasses Z (Fin.cons R.location extra) f R.trials +
        k * Pr[e : Fin (m + 1) → Location | ¬Good Z e f] + k * (3 / (2 * (P : ℝ) ^ 6)) + k * (1 / L) + (P : ℝ) ^ 4 := by
  have mean := (unif (Fin (m + 1) → Location)).ex_mono (selected_le_passes_at (f := f) (Z := Z))
  simp only [Law.ex_add, Law.ex_const_mul, Law.ex_const, ex_ind] at mean
  grw [rarely_on_other_runs few, rarely_heavy admissible many] at mean
  simpa only [ex_locations_cons, Fin.cons_zero, Law.ex_const, drawRound, Law.ex_bind, Law.ex_map] using mean

/-! ## All rounds -/

/-- The four bounds sum to at most half the rate of selection. -/
theorem four_cases_rare :
    k * (3 / (P : ℝ) ^ 7) + k * (3 / (2 * (P : ℝ) ^ 6)) + k * (1 / L) + (P : ℝ) ^ 4 ≤
      k * (η / (16 * (P : ℝ) ^ 5)) / 2 := by
  have := one_le_P
  calc _ = k * (4 / (P : ℝ) ^ 7 + 3 / (2 * (P : ℝ) ^ 6) + 1 / (P : ℝ) ^ 240) := by rw [cast_k, cast_L]; field_simp; ring
    _ ≤ k * (4 / (P : ℝ) ^ 6 + 3 / (2 * (P : ℝ) ^ 6) + 1 / (P : ℝ) ^ 6) := by gcongr <;> norm_num
    _ = k * (208 / (32 * (P : ℝ) ^ 6)) := by ring
    _ ≤ k * (η * P / (32 * (P : ℝ) ^ 6)) := by gcongr; exact le_trans (by norm_num) η_mul_P_large
    _ = _ := by field_simp; ring

theorem roundCount_le : roundCount ≤ m₀ := by
  have := nine_le_log_P
  refine Nat.cast_le.1 (le_of_mul_le_mul_right ((trials_so_far le_rfl).trans ?_) k_pos)
  calc n * (P : ℝ) ^ 5 * log P / (2 * L) = n / L * (P : ℝ) ^ 5 * log P / 2 := by ring
    _ ≤ 2 * m₀ * (P : ℝ) ^ 2 * (P : ℝ) ^ 5 * (P : ℝ) ^ 4 / 2 := by
        gcongr
        · exact (div_le_iff₀ L_pos).2 (by linarith only [le_m₀])
        · exact (log_le_self P_pos.le).trans (le_self_pow₀ one_le_P (by norm_num))
    _ = (m₀ : ℝ) * k := by rw [cast_k]; ring

/-- In each round, at least half of the selected points are expected to pass. -/
theorem round_complete (dense : NotTooRare) (hr : r < roundCount) :
    selectedIn r / 2 ≤ 𝐄 j : Fin m₀, 𝐄 w ∼ real r, 𝐄 extra : Fin (m₀ + j) → Location,
      𝐄 R ∼ drawRound w.1 w.2, roundPasses w.2 (Fin.cons R.location extra) w.1 R.trials := by
  have mean := (unif (Fin m₀)).ex_mono fun j => (real r).ex_mono_support fun w hw =>
    selected_le_passes (Z := w.2) (of_mem_real dense.some hw).1 (Nat.le_add_right m₀ j)
      (by have := (of_mem_real dense.some hw).2; have := roundCount_le; omega)
  simp only [Law.ex_add, Law.ex_const_mul, Law.ex_const] at mean
  have good := mul_le_mul_of_nonneg_left (most_rounds_good (little_is_known dense hr.le)) k_pos.le
  have rate := le_selectedIn dense.some hr
  rw [selectedIn] at rate ⊢
  linarith only [mean, good, rate, four_cases_rare]

/-- **Lemma 8.5 (Completeness).** In the real experiment, the verifier's count has expectation at least `J / 2`. -/
theorem completeness (dense : NotTooRare) : ∀ r ≤ roundCount,
    J r / 2 ≤ 𝐄 j : Fin m₀, 𝐄 w ∼ real r, 𝐄 extra : Fin (m₀ + j) → Location, K extra w.1 w.2
  | 0, _ => by simp [J, real, witnessSize, K]
  | r + 1, hr => by
    simp only [J_succ, ex_real_succ, K, Law.ex_add, Law.ex_const, add_div, Law.ex_comm (drawRound _ _)]
    exact add_le_add (completeness dense r (Nat.le_of_succ_le hr)) (round_complete dense hr)

end FunctionInversion
