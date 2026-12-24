import LovaszSchrijver.Induction.GoodCells

/-!
# A random frame is good (Lemma 6.2)

By a union bound, each cell of columns is good with high probability. By Markov's inequality, most frames then have few bad
cells. The cells of rows are few enough for a union bound over all of them.
-/

noncomputable section

namespace LSLowerBound
open Finset

variable {V X Y ι Ω : Type} [Fintype X] {violates : V → X → Y → Prop} {Γ : Sequence violates} {N ε : ℝ} {k : ℕ}

/-- Two more numbers make a list surround any finite set. -/
theorem exists_surrounding (A : Finset ℝ) : ∃ B : Finset ℝ, #B ≤ 2 ∧ ∀ ξ ∈ A, (∃ q ∈ B, q ≤ ξ) ∧ ∃ q ∈ B, ξ < q := by
  obtain ⟨lo, hlo⟩ := A.bddBelow
  obtain ⟨hi, hhi⟩ := A.bddAbove
  exact ⟨{lo, hi + 1}, card_le_two, fun ξ hξ => ⟨⟨lo, by simp, hlo hξ⟩, hi + 1, by simp, (hhi hξ).trans_lt (lt_add_one _)⟩⟩

theorem pr_not_and_le {α : Type} {μ : Law α} {A B : α → Prop} {a b : ℝ} (hA : μ.pr (¬A ·) ≤ a) (hB : μ.pr (¬B ·) ≤ b) :
    (μ.pr fun x => ¬(A x ∧ B x)) ≤ a + b :=
  (μ.pr_le_add fun _ => not_and_or.1).trans (add_le_add hA hB)

theorem pr_not_forall_le {α I : Type} [Fintype I] {μ : Law α} {A : I → α → Prop} {a : ℝ} (h : ∀ i, μ.pr (¬A i ·) ≤ a) :
    (μ.pr fun x => ¬∀ i, A i x) ≤ Fintype.card I * a :=
  (μ.pr_mono fun _ => not_forall.1).trans (μ.pr_exists_le_card_mul_const h)

variable [Fintype ι] [Finite Ω] [Nonempty Ω]

/-- **After the preparation, most frames are good.** -/
theorem most_frames_good [Finite Y] [Nonempty Y] (M : Scales N) {cell : Ω → (ι → Bool) → Law Y}
    (system : IsCellSystem cell k ε) (small : SmallSetsStaySmall cell) (hε : ε ≤ 1 / M.tests ^ 100)
    (short : 2 * Γ.length ≤ M.removal) (data : 2 * #Γ.data ≤ M.removal) :
    ∃ (R : Preparation Γ) (π : Y → ℝ), (∀ y, 0 ≤ π y) ∧ #R.functions ≤ M.tests ∧
      ((unif Ω).pr fun ω => ¬∃ good, GoodFrame R π k N (1 / (N ^ 3 * M.sets)) (cell ω) good) ≤ 1 / 8 := by
  classical
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := M.increasing
  have large := M.large
  have large₁ := h₀.trans h₁
  have large₂ := large₁.trans h₂
  have large₃ := large₂.trans h₃
  have large₄ := large₃.trans h₄
  obtain ⟨S, antitone, pruned⟩ := system.removal h₀ (M.precise_removal hε) (m := Γ.length) (by linarith)
    fun i => (Γ.node i).b
  obtain ⟨Θ, cardΘ, thresholds⟩ := small.quantiles large₁ Γ.data (by linarith)
  obtain ⟨Q, cardQ, quantiles⟩ := small.quantiles large₃ Γ.data (by linarith)
  obtain ⟨B, cardB, surrounds⟩ := exists_surrounding Γ.centers
  obtain ⟨R, rfl, hΘ, hQ⟩ : ∃ R : Preparation Γ, R.S = S ∧ R.Θ = Θ ∪ {0} ∧ R.Q = Q ∪ B :=
    ⟨⟨S, Θ ∪ {0}, Q ∪ B, antitone, by simp, fun ξ hξ => (surrounds ξ hξ).imp
      (.imp fun _ => .imp_left (mem_union_right _)) (.imp fun _ => .imp_left (mem_union_right _))⟩, rfl, rfl, rfl⟩
  replace cardΘ : #R.Θ ≤ M.thresholds ^ 15 := hΘ ▸ card_union_le_pow (b := 0) (by linarith) cardΘ (by simp)
  replace cardQ : #R.Q ≤ M.quantiles ^ 15 := hQ ▸ card_union_le_pow (b := 1) (by linarith) cardQ
    (by linarith [show (#B : ℝ) ≤ 2 by exact_mod_cast cardB])
  have basic := Preparation.card_basic_le (short.trans h₁) (by linarith) cardΘ
  have few_basic : #R.basic / M.basic ≤ 1 / M.thresholds := by
    rw [M.basic_eq, pow_succ _ 64, ← div_div]; gcongr; exact div_le_one_of_le₀ basic (by positivity)
  replace basic : #R.basic ≤ M.basic := by
    rw [M.basic_eq]; exact basic.trans (pow_le_pow_right₀ (by linarith only [large₁]) (by norm_num))
  have tests := Preparation.card_tests_le (by linarith) (basic.trans h₃) (by linarith) cardQ
  have few_tests : #R.tests / M.tests ≤ 1 / M.thresholds := by
    rw [M.tests_eq, pow_succ _ 33, ← div_div]; gcongr; exacts [div_le_one_of_le₀ tests (by positivity), h₂.trans h₃]
  obtain ⟨π, J, π0, -, changed, junta, below, close⟩ := system.reweighting (A := R.basic ⊕ R.tests)
    (Sum.elim (·.1) (·.1)) (Sum.elim (fun _ => M.basic) fun _ => M.tests)
    (Sum.rec (fun f => Preparation.basic_nonneg _ f.2) fun f => Preparation.tests_nonneg _ f.2)
    (Sum.rec (fun _ => large₂) fun _ => large₄)
    (Sum.rec (fun _ => hε.trans (by rw [Sum.elim_inl]; gcongr; exact h₃.trans h₄)) fun _ => hε)
  refine ⟨R, π, π0, M.tests_eq ▸ Preparation.card_functions_le (by linarith) (short.trans h₁) (by linarith) cardΘ
    (by rw [M.quantiles_eq, M.basic_eq, ← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by norm_num)) tests, ?_⟩
  -- Each cell is good with high probability.
  have each (σ) : ((unif Ω).pr fun ω => ¬GoodCell M R π k (cell ω) (fun f => J (.inr f) ω) σ) ≤ 11 / M.removal := by
    have reweighted : ((unif Ω).pr fun ω => ¬(cell ω σ).pr (π · ≠ 1) ≤ 1 / M.removal ^ 150 / 2) ≤ 4 / M.removal := by
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul,
        mul_one_div] at changed
      simp only [not_le]
      calc _ ≤ _ := Law.pr_gt_le _ (fun _ => Law.pr_nonneg ..) (by positivity)
        _ ≤ (1 / M.thresholds + 1 / M.thresholds) / (1 / M.removal ^ 150 / 2) := by
          gcongr ?_ / _; exact (system.unbiased σ _).trans_le (changed.trans (add_le_add few_basic few_tests))
        _ = _ := by rw [M.thresholds_eq]; field_simp; norm_num
    refine (pr_not_and_le (pruned σ) <|
      pr_not_and_le ((Law.pr_mono _ fun ω => mt fun h ψ hψ => (h ψ hψ).mono (hΘ ▸ subset_union_left)).trans (thresholds σ)) <|
      pr_not_and_le ((Law.pr_mono _ fun ω => mt fun h ψ hψ => (h ψ hψ).mono (hQ ▸ subset_union_left)).trans (quantiles σ)) <|
      pr_not_and_le reweighted <|
      pr_not_and_le (pr_not_forall_le (a := 2 / M.basic) fun φ => (Law.pr_mono _ fun ω => mt And.left).trans (close (.inl φ) σ))
      (pr_not_forall_le (a := 2 / M.tests) fun f => (Law.pr_mono _ fun ω => mt fun h => ?_).trans (close (.inr f) σ))).trans ?_
    · exact (abs_of_nonneg (sub_nonneg.2 (below (.inr f) ω σ))).trans_le
        (sub_le_iff_le_add'.2 (h.2.trans_eq (one_add_mul ..)))
    · have : 1 / M.thresholds ≤ 1 / M.removal := by gcongr
      have : 1 / M.quantiles ≤ 1 / M.thresholds := by gcongr; exact h₂.trans h₃
      simp only [Fintype.card_coe]
      linear_combination 2 * few_basic + 2 * few_tests + this + 6 * ‹1 / M.thresholds ≤ _›
  -- So most frames have few bad cells.
  calc _ ≤ (unif Ω).pr fun ω =>
        1 / N ^ 4 / 2 < (unif (ι → Bool)).pr fun σ => ¬GoodCell M R π k (cell ω) (fun f => J (.inr f) ω) σ :=
        Law.pr_mono _ fun ω none => not_le.1 fun rare => none ⟨_, goodFrame_of_goodCells M π0 (fun f => junta _ ω) rare⟩
    _ ≤ _ := Law.pr_gt_le _ (fun _ => Law.pr_nonneg ..) (by positivity)
    _ ≤ 11 / (100 * N ^ 5) / (1 / N ^ 4 / 2) := by
        gcongr ?_ / _
        exact (Law.ex_comm ..).trans_le ((Law.ex_le_const _ each).trans (by gcongr; exact M.le_removal (by norm_num)))
    _ = 11 / (50 * N) := by field_simp; norm_num
    _ ≤ 1 / 8 := by rw [div_le_iff₀ (by positivity)]; linarith only [large]

omit [Fintype X] in
/-- **Most frames give good rows.** The rows are the images under `row` of the elements of a system of cells. -/
theorem most_frames_goodRows {X' : Type} [Finite X'] [Nonempty X'] (M : Scales N) {cell : Ω → (ι → Bool) → Law X'}
    (system : IsCellSystem cell k ε) (hε : ε ≤ 1 / M.tests ^ 100) (short : 2 * Γ.length ≤ M.removal)
    (cells : 2 ^ Fintype.card ι ≤ N) (row : X' → X) :
    ((unif Ω).pr fun ω => ¬Nonempty (GoodRows Γ k fun s => row '' (cell ω s).support)) ≤ 1 / 8 := by
  classical
  have large := M.increasing.1
  obtain ⟨S, antitone, pruned⟩ := system.removal large (M.precise_removal hε) (m := Γ.length) (by linarith)
    fun i x => -(Γ.node i).a (row x)
  refine (Law.pr_mono _ fun ω => mt fun all => ⟨?rows⟩).trans ((pr_not_forall_le pruned).trans ?count)
  case rows =>
    refine ⟨fun i s => row '' ((cell ω s).support ∩ S i), fun i s => Set.image_mono Set.inter_subset_left,
      fun s i j le => Set.image_mono (Set.inter_subset_inter_right _ (antitone le)),
      fun s => Set.Nonempty.image _ (all s).start, ?_⟩
    rintro i hi s _ ⟨x, ⟨hx, survives⟩, rfl⟩
    obtain ⟨U, hU, move⟩ := (all s).subcube i hi x hx survives
    refine ⟨U, hU, fun s' same => ?_⟩
    obtain ⟨x', hx', survives', le⟩ := move s' same
    exact ⟨row x', ⟨x', ⟨hx', survives'⟩, rfl⟩, neg_le_neg_iff.1 le⟩
  case count =>
    rw [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, mul_one_div, div_le_iff₀ (by positivity)]
    linarith [M.le_removal (n := 1) (by norm_num)]

end LSLowerBound
