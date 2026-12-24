import LovaszSchrijver.Cells.System

/-!
# Quantiles

The functions that we reweight must be chosen before the row, so the real numbers that a row contributes will be rounded
to members of a short list. The quantiles of a function `ψ` of the column make such a list. The set of columns between
two consecutive quantiles is small, and so it is sparse in almost every cell. This provides both the thresholds and the
slices of Section 6.1.
-/

noncomputable section

namespace LSLowerBound
open Finset

/-- The numbers in `Q` cut the values of `ψ` on the cell `C` into slices of density at most `ζ`. -/
def Slices {Y : Type} (Q : Finset ℝ) (ψ : Y → ℝ) (C : Law Y) (ζ : ℝ) : Prop :=
  ∀ lo hi : ℝ, (∀ q ∈ Q, q ≤ lo ∨ hi ≤ q) → (C.pr fun y => lo < ψ y ∧ ψ y < hi) ≤ ζ

theorem Slices.mono {Y : Type} {Q Q' : Finset ℝ} {ψ : Y → ℝ} {C : Law Y} {ζ : ℝ} (h : Slices Q ψ C ζ) (hQ : Q ⊆ Q') :
    Slices Q' ψ C ζ := fun lo hi gap => h lo hi fun q hq => gap q (hQ hq)

/-- Rounding a bound on `ψ` down to a member of `Q` loses at most one slice. -/
theorem Slices.round_down {Y : Type} {Q : Finset ℝ} {ψ : Y → ℝ} {C : Law Y} {ζ : ℝ} (h : Slices Q ψ C ζ) (S : Set Y) {r : ℝ}
    (dense : ζ < C.pr fun y => y ∈ S ∧ ψ y ≤ r) :
    ∃ t ∈ Q, t ≤ r ∧ (C.pr fun y => y ∈ S ∧ ψ y ≤ r) - ζ ≤ C.pr fun y => y ∈ S ∧ ψ y ≤ t := by
  obtain ⟨hi, mem, least⟩ := exists_min_image {q ∈ insert (r + 1) Q | r < q} id ⟨r + 1, by simp⟩
  have lower (lo : ℝ) (gap : ∀ q ∈ Q, q ≤ r → q ≤ lo) :
      (C.pr fun y => y ∈ S ∧ ψ y ≤ r) - ζ ≤ C.pr fun y => y ∈ S ∧ ψ y ≤ lo := by
    have slice := h lo hi fun q hq => (le_or_gt q r).imp (gap q hq) fun lt => least q (by simp [hq, lt])
    have split := C.pr_le_add (E := fun y => y ∈ S ∧ ψ y ≤ r) fun y hy =>
      (le_or_gt (ψ y) lo).imp (And.intro hy.1) (And.intro · (hy.2.trans_lt (mem_filter.1 mem).2))
    linarith
  by_cases some : ∃ q ∈ Q, q ≤ r
  · obtain ⟨t, ht, greatest⟩ := exists_max_image {q ∈ Q | q ≤ r} id (some.imp fun _ => mem_filter.2)
    exact ⟨t, (mem_filter.1 ht).1, (mem_filter.1 ht).2, lower t fun q hq le => greatest q (mem_filter.2 ⟨hq, le⟩)⟩
  · obtain ⟨y₀, -, bottom⟩ := exists_min_image C.support ψ C.support_nonempty
    have empty : (C.pr fun y => y ∈ S ∧ ψ y ≤ ψ y₀ - 1) = 0 :=
      Law.pr_eq_zero_iff.2 fun y hy low => by linarith [bottom y hy, low.2]
    linarith [lower (ψ y₀ - 1) fun q hq le => absurd ⟨q, hq, le⟩ some]

/-- There are `n + 1` quantiles, and each gap between them lies in one of `n + 1` sets of probability at most `1 / n`. -/
theorem exists_quantiles {Y : Type} [Finite Y] (μ : Law Y) (ψ : Y → ℝ) {n : ℕ} (hn : 0 < n) :
    ∃ (q : ℕ → ℝ) (slice : ℕ → Y → Prop), (∀ j, μ.pr (slice j) ≤ 1 / n) ∧
      ∀ lo hi, (∀ j ≤ n, q j ≤ lo ∨ hi ≤ q j) → ∃ j ≤ n, ∀ y, lo < ψ y ∧ ψ y < hi → slice j y := by
  have pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  let index (r : ℝ) : ℕ := ⌊n * μ.pr (ψ · ≤ r)⌋₊
  have mono : Monotone index := fun r r' le =>
    Nat.floor_le_floor (mul_le_mul_of_nonneg_left (μ.pr_mono fun y hy => hy.trans le) pos.le)
  have bounded (r : ℝ) : index r ≤ n := Nat.floor_le_of_le (mul_le_of_le_one_right pos.le (μ.pr_le_one _))
  -- The quantile `q j` is the least value of `ψ` that has index `j`.
  have (j : ℕ) : ∃ q, ∀ y, index (ψ y) = j → index q = j ∧ q ≤ ψ y := by
    by_cases some : ∃ y, index (ψ y) = j
    · obtain ⟨y₀, same, least⟩ := Set.exists_min_image {y | index (ψ y) = j} ψ (Set.toFinite _) some
      exact ⟨ψ y₀, fun y hy => ⟨same, least y hy⟩⟩
    · exact ⟨0, fun y hy => absurd ⟨y, hy⟩ some⟩
  choose q hq using this
  refine ⟨q, fun j y => index (ψ y) = j ∧ q j < ψ y, fun j => ?_, fun lo hi gap => ?_⟩
  · by_cases some : ∃ y, index (ψ y) = j
    swap
    · exact (μ.pr_eq_zero fun y hy => some ⟨y, hy.1⟩).trans_le (by positivity)
    obtain ⟨y₁, same, greatest⟩ := Set.exists_max_image {y | index (ψ y) = j} ψ (Set.toFinite _) some
    have below : (j : ℝ) ≤ n * μ.pr (ψ · ≤ q j) :=
      (Nat.le_floor_iff (mul_nonneg pos.le (μ.pr_nonneg _))).1 (hq j y₁ same).1.ge
    have above : n * μ.pr (ψ · ≤ ψ y₁) < (j : ℝ) + 1 := same ▸ Nat.lt_floor_add_one _
    have between : μ.pr (ψ · ≤ q j) + (μ.pr fun y => index (ψ y) = j ∧ q j < ψ y) ≤ μ.pr (ψ · ≤ ψ y₁) := by
      rw [← μ.pr_or_of_disjoint fun y le hy => hy.2.not_ge le]
      exact μ.pr_mono fun y hy => hy.elim (·.trans (hq j y₁ same).2) (greatest y ·.1)
    rw [le_div_iff₀ pos]
    nlinarith
  · by_cases some : ∃ y, lo < ψ y ∧ ψ y < hi
    swap
    · exact ⟨0, n.zero_le, fun y hy => absurd ⟨y, hy⟩ some⟩
    have before {y y'} (hy : ψ y < hi) (hy' : lo < ψ y') : q (index (ψ y)) < ψ y' :=
      ((gap _ (bounded _)).resolve_right ((hq _ y rfl).2.trans_lt hy).not_ge).trans_lt hy'
    have index_le {y y'} (hy : ψ y < hi) (hy' : lo < ψ y') : index (ψ y) ≤ index (ψ y') :=
      (hq _ y rfl).1.ge.trans (mono (before hy hy').le)
    obtain ⟨y₀, h₀⟩ := some
    exact ⟨index (ψ y₀), bounded _, fun y hy =>
      ⟨le_antisymm (index_le hy.2 h₀.1) (index_le h₀.2 hy.1), before h₀.2 hy.1⟩⟩

variable {ι Ω Y : Type} [Finite Ω] [Nonempty Ω] [Finite Y] [Nonempty Y] {cell : Ω → (ι → Bool) → Law Y}

theorem SmallSetsStaySmall.rarely_dense (h : SmallSetsStaySmall cell) {A : Y → Prop} {r M : ℝ} (hr : 0 < r) (hM : 0 < M)
    (small : (unif Y).pr A ≤ 1 / r ^ 2) (σ : ι → Bool) :
    ((unif Ω).pr fun ω => 1 / M < (cell ω σ).pr A) ≤ M ^ 2 / r ^ 3 := by
  have root : √((unif Y).pr A) ≤ 1 / r := (Real.sqrt_le_left (by positivity)).2 (by rwa [div_pow, one_pow])
  calc _ ≤ (unif Ω).pr fun ω => (1 / M) ^ 2 ≤ (cell ω σ).pr A ^ 2 :=
        Law.pr_mono _ fun ω lt => pow_le_pow_left₀ (by positivity) lt.le 2
    _ ≤ ((unif Ω).ex fun ω => (cell ω σ).pr A ^ 2) / (1 / M) ^ 2 := Law.pr_ge_le _ (fun _ => sq_nonneg _) (by positivity)
    _ ≤ 1 / r ^ 2 * (1 / r) / (1 / M) ^ 2 := div_le_div_of_nonneg_right
        ((h σ A).trans (mul_le_mul small root (Real.sqrt_nonneg _) (by positivity))) (by positivity)
    _ = M ^ 2 / r ^ 3 := by field_simp

/-- A short list of numbers, chosen before the frame, slices each function in `F` finely on almost every cell. -/
theorem SmallSetsStaySmall.quantiles (h : SmallSetsStaySmall cell) {M : ℝ} (hM : 100 ≤ M) (F : Finset (Y → ℝ))
    (hF : #F ≤ M) : ∃ Q : Finset ℝ, #Q ≤ M ^ 14 ∧
      ∀ σ, ((unif Ω).pr fun ω => ¬∀ ψ ∈ F, Slices Q ψ (cell ω σ) (1 / M)) ≤ 1 / M := by
  have pos : 0 < M := by linarith
  have one : 1 ≤ M ^ 5 := one_le_pow₀ (by linarith)
  obtain ⟨r, lower, upper⟩ : ∃ r : ℕ, M ^ 5 ≤ r ∧ r ≤ M * M ^ 5 :=
    ⟨⌈M ^ 5⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le.trans (by nlinarith)⟩
  have hr : (1 : ℝ) ≤ r := one.trans lower
  have r0 : (0 : ℝ) < r := by linarith
  choose q slice small covers using fun ψ : Y → ℝ => exists_quantiles (unif Y) ψ (pow_pos (Nat.cast_pos.1 r0) 2)
  let cases := F ×ˢ range (r ^ 2 + 1)
  have mem {ψ j} (hψ : ψ ∈ F) (hj : j ≤ r ^ 2) : (ψ, j) ∈ cases := mem_product.2 ⟨hψ, mem_range.2 (Nat.lt_succ_of_le hj)⟩
  have count : #cases ≤ M * (M * r ^ 2) := by
    have : (1 : ℝ) ≤ r ^ 2 := one_le_pow₀ hr
    simp only [cases, card_product, card_range]
    push_cast
    exact mul_le_mul hF (by nlinarith) (by positivity) pos.le
  refine ⟨cases.image fun c => q c.1 c.2, ?_, fun σ => ?_⟩
  · calc _ ≤ M * (M * r ^ 2) := (Nat.cast_le.2 card_image_le).trans count
      _ ≤ M * (M * (M * M ^ 5) ^ 2) := by gcongr
      _ = M ^ 14 := by ring
  calc _ ≤ (unif Ω).pr fun ω => ∃ c ∈ cases, 1 / M < (cell ω σ).pr (slice c.1 c.2) := by
        refine Law.pr_mono _ fun ω bad => ?_
        by_contra sparse
        refine bad fun ψ hψ lo hi gap => ?_
        obtain ⟨j, hj, inside⟩ := covers ψ lo hi fun j hj => gap _ (mem_image.2 ⟨_, mem hψ hj, rfl⟩)
        exact (Law.pr_mono _ inside).trans (not_lt.1 fun dense => sparse ⟨_, mem hψ hj, dense⟩)
    _ ≤ #cases * (M ^ 2 / r ^ 3) :=
        Law.pr_exists_mem_le_card_mul _ _ fun c _ => h.rarely_dense r0 pos (by simpa using small c.1 c.2) σ
    _ ≤ M * (M * r ^ 2) * (M ^ 2 / r ^ 3) := by gcongr
    _ = M ^ 4 / r := by field_simp
    _ ≤ M ^ 4 / M ^ 5 := by gcongr
    _ = 1 / M := by field_simp

end LSLowerBound
