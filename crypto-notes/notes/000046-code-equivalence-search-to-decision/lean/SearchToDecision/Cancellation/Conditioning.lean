import SearchToDecision.Cancellation.ColumnSums
import SearchToDecision.Analysis.Gowers

/-!
# The form along one frequency

The vector `φ_b` of a frequency is constant on the columns that match one step, so the value of the form at `φ_b` is bounded by
its values at the indicators of such sets of columns. By the shear identity we may take these values at a random neighbor. Where
the entries of the form are Gowers-uniform, it makes no difference if the step to that neighbor is the very step that the
columns match. This is the first half of the proof of Lemma 11.11.
-/

noncomputable section
namespace SearchToDecision.Cancellation
open Matrix
open Fintype (card)

variable {F ρ ι : Type} [Field F] [Fintype ρ] [Fintype ι] (σ : List (Step F ρ ι))

/-- All that the frequencies `(m, w)` in `σ` see of a step `(d, v)`: the products `m ⬝ d` and `w ⬝ v`. -/
def view : Step F ρ ι →+ (Fin σ.length → F × F) :=
  .mk' (fun s i => ((σ.get i).1 ⬝ᵥ s.1, (σ.get i).2 ⬝ᵥ s.2)) fun _ _ =>
    funext fun _ => Prod.ext (dotProduct_add ..) (dotProduct_add ..)

theorem matching_eq [DecidableEq F] [DecidableEq ι] (C : Finset ι) (Y : Matrix ρ ι F) (s : Step F ρ ι) :
    matching σ C Y s = {c ∈ C | view σ s = view σ (Y.col c, Pi.single c 1)} := by
  ext c
  rw [mem_matching, Finset.mem_filter, List.forall_mem_iff_get, eq_comm, funext_iff]
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  rw [Prod.ext_iff, Matches, ← dotProduct_single_one (σ.get i).2 c]
  rfl

variable [Fintype F]

/-- The probability that a given column matches a uniform step. -/
def matchChance : ℝ := ℙ[s : Step F ρ ι, view σ s = 0]

theorem pr_view_eq (s₀ : Step F ρ ι) : ℙ[s : Step F ρ ι, view σ s = view σ s₀] = matchChance σ := by
  rw [← pr_unif_comp (law_add_right s₀)]
  exact Law.pr_congr _ fun s => by rw [map_add, add_eq_right]

theorem le_matchChance : 1 ≤ ((card F : ℝ) ^ σ.length) ^ 2 * matchChance σ := by
  have each (a : Fin σ.length → F × F) : ℙ[s : Step F ρ ι, view σ s = a] ≤ matchChance σ := by
    by_cases h : ∃ s, view σ s = a
    · obtain ⟨s, rfl⟩ := h
      exact (pr_view_eq σ s).le
    · exact (Law.pr_eq_zero _ (not_exists.1 h)).trans_le (Law.pr_nonneg _ _)
  calc 1 = ℙ[s : Step F ρ ι, ∃ a, view σ s = a] := (Law.pr_eq_one _ fun _ => ⟨_, rfl⟩).symm
    _ ≤ card (Fin σ.length → F × F) * matchChance σ := Law.pr_exists_le_card_mul_const _ each
    _ = _ := by simp [sq, mul_pow]

/-- Where `e` is Gowers-uniform, its value at a neighbor is nearly uncorrelated with what a few frequencies see of the step. -/
theorem uncorrelated_of_uniformAt {θ : ℝ} {e : Matrix ρ ι F → ℝ} {Y : Matrix ρ ι F} (hθ : 0 ≤ θ) (uniform : UniformAt θ 1 e Y)
    (β : (Fin σ.length → F × F) → ℝ) (hβ : ∀ a, |β a| ≤ 1) :
    matchChance σ * 𝔼 s : Step F ρ ι, (T 1 e Y - e (Y + rankOne s)) * β (view σ s) ≤ θ := by
  classical
  let G := Matrix ρ (Fin 1) F × Matrix (Fin 1) ι F
  let step : G →+ Step F ρ ι := .mk' (fun x => (x.1.col 0, x.2.row 0)) fun _ _ => rfl
  have change := mean_surjective step (map_add _) fun s => ⟨(.of fun r _ => s.1 r, .of fun _ => s.2), rfl⟩
  have product (x : G) : x.1 * x.2 = rankOne (step x) := Matrix.ext fun r c => Fin.sum_univ_one fun i => x.1 r i * x.2 i c
  have bound := pow_four_le_gowers (fun x : G => e (Y + x.1 * x.2) - T 1 e Y) (α := fun x => if view σ (step x) = 0 then 1 else 0)
    (β := fun x => -β (view σ (step x))) (fun _ => by split_ifs <;> simp) fun _ => (abs_neg _).trans_le (hβ _)
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hθ (le_of_eq_of_le (congrArg (· ^ 4) ?_) (bound.trans uniform))
  rw [matchChance, Law.pr_eq, ← Law.ex_mul_const, ← change]
  refine Law.ex_congr _ fun x => ?_
  by_cases unseen : view σ (step x) = 0
  · rw [ite_eq_left unseen, one_mul, ← change, ← mean_add_left x]
    refine Law.ex_congr _ fun x' => ?_
    simp only [product, map_add, unseen, zero_add]
    ring
  · simp only [unseen, ite_false, mul_zero, zero_mul, Law.ex_const]

variable [DecidableEq ι] (α : Fˣ) (ν : Law (Matrix ρ ι F)) (u : Matrix ρ ι F → ℝ) (l : Fˣ) (C : Finset ι)

/-- The value of the form at the vector `φ_b`, restricted to the columns `C`. The paper writes `a(b)`. -/
def formAlong (b : Step F ρ ι) (Y : Matrix ρ ι F) : ℝ :=
  (ν.prod (unif _)).ex fun ω => ‖∑ c ∈ C, columnDiff α u Y ω c l * signedFactor α l ((b.1 ᵥ* Y) c) (b.2 c)‖ ^ 2

theorem formAlong_zero (Y : Matrix ρ ι F) : formAlong α ν u l C 0 Y = 0 := by simp [formAlong, signedFactor_zero]

variable {σ}

/-- The vector `φ_b` is an average of multiples of the indicators of matching columns. -/
theorem formAlong_le_matching {b : Step F ρ ι} (hb : b ∈ σ) (Y : Matrix ρ ι F) :
    matchChance σ ^ 2 * formAlong α ν u l C b Y ≤ 𝔼 s, form α ν u l (matching σ C Y s) Y := by
  classical
  simp only [form]
  rw [formAlong, Law.ex_comm, ← Law.ex_const_mul]
  refine Law.ex_mono _ fun ω => ?_
  have average : (matchChance σ : ℂ) * ∑ c ∈ C, columnDiff α u Y ω c l * signedFactor α l ((b.1 ᵥ* Y) c) (b.2 c) =
      (unif (Step F ρ ι)).cex fun s =>
        ∑ c ∈ matching σ C Y s, columnDiff α u Y ω c l * signedFactor α l ((b.1 ᵥ* Y) c) (b.2 c) := by
    simp only [matching_eq, Finset.sum_filter, Law.cex_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← pr_view_eq σ (Y.col c, Pi.single c 1), Law.pr_eq, ← Law.cex_ofReal, ← Law.cex_mul_const]
    exact Law.cex_congr _ fun s => by split_ifs <;> simp
  rw [← sq_abs, ← Real.norm_eq_abs, ← Complex.norm_real, ← mul_pow, ← norm_mul, average]
  refine (Law.norm_cex_sq_le _ _).trans (Law.ex_mono _ fun s => ?_)
  rw [Finset.sum_congr rfl fun c hc => by rw [((mem_matching.1 hc).2 b hb).1, ((mem_matching.1 hc).2 b hb).2],
    ← Finset.sum_mul, ← Complex.ofReal_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  grw [norm_signedFactor_le, one_pow, mul_one]

variable {α ν u l} (σ)

/-- Where the entries are uniform, the step to the neighbor may be the one that selects the columns. -/
theorem form_matching_neighbor {θ : ℝ} {Y : Matrix ρ ι F} (hθ : 0 ≤ θ) (uniform : ∀ c c', UniformAt θ 1 (entry α ν u l c c') Y) :
    matchChance σ * ((𝔼 s, T 1 (form α ν u l (matching σ C Y s)) Y) - 𝔼 s, form α ν u l (matching σ C Y s) (Y + rankOne s)) ≤
      (card ι : ℝ) ^ 2 * θ := by
  classical
  -- `β c` tests whether the column `c` matches the step.
  let β (c : ι) (a : Fin σ.length → F × F) : ℝ := if a = view σ (Y.col c, Pi.single c 1) then 1 else 0
  have hβ (c a) : |β c a| ≤ 1 := by simp only [β]; split_ifs <;> simp
  have expand (s) : form α ν u l (matching σ C Y s) =
      fun Z => ∑ c ∈ C, ∑ c' ∈ C, entry α ν u l c c' Z * (β c (view σ s) * β c' (view σ s)) := funext fun Z => by
    simp only [form_eq_sum, matching_eq, Finset.sum_filter, β]
    exact Finset.sum_congr rfl fun c _ => by split_ifs <;> simp
  calc _ = ∑ c ∈ C, ∑ c' ∈ C, matchChance σ * 𝔼 s : Step F ρ ι,
          (T 1 (entry α ν u l c c') Y - entry α ν u l c c' (Y + rankOne s)) * (β c (view σ s) * β c' (view σ s)) := by
        simp only [expand, T_one_eq, Law.ex_sum, ← Finset.mul_sum, sub_mul, Law.ex_sub, Finset.sum_sub_distrib, Law.ex_mul_const]
    _ ≤ ∑ _c ∈ C, ∑ _c' ∈ C, θ := Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun c' _ =>
        uncorrelated_of_uniformAt σ hθ (uniform c c') (fun a => β c a * β c' a) fun a => abs_mul_le_one (hβ c a) (hβ c' a)
    _ = (C.card : ℝ) ^ 2 * θ := by simp only [Finset.sum_const, nsmul_eq_mul, sq, mul_assoc]
    _ ≤ _ := by grw [C.card_le_univ]

omit [Fintype F] [Fintype ρ] in
theorem sum_abs_columnDiff_le (bounded : ∀ Y, |u Y| ≤ 1) (Y ω) : ∑ c ∈ C, |columnDiff α u Y ω c l| ≤ card ι :=
  (Finset.sum_le_sum fun _ _ => abs_columnDiff_le bounded ..).trans (by simpa using C.card_le_univ)

theorem formAlong_le (bounded : ∀ Y, |u Y| ≤ 1) (b Y) : formAlong α ν u l C b Y ≤ (card ι : ℝ) ^ 2 := by
  refine Law.ex_le_const _ fun ω => ?_
  grw [norm_sum_le, ← sum_abs_columnDiff_le (α := α) (l := l) C bounded Y ω]
  gcongr with c
  grw [norm_mul, norm_signedFactor_le, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- The form is small unless the sum over the columns is often large. -/
theorem form_le_largeSum (bounded : ∀ Y, |u Y| ≤ 1) (z : ℝ) (Y : Matrix ρ ι F) :
    form α ν u l C Y ≤ z ^ 2 + (card ι : ℝ) ^ 2 * largeSum α ν u l z C Y := by
  rw [largeSum, Law.pr_eq, ← Law.ex_const_mul, ← Law.ex_const (ν.prod (unif (Step F ρ ι))) (z ^ 2), ← Law.ex_add]
  refine Law.ex_mono _ fun ω => ?_
  rw [← sq_abs]
  split_ifs with large
  · grw [Finset.abs_sum_le_sum_abs, sum_abs_columnDiff_le C bounded]
    linarith [sq_nonneg z]
  · grw [not_le.1 large, mul_zero, add_zero]

end SearchToDecision.Cancellation
