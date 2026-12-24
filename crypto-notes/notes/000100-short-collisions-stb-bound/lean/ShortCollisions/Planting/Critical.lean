import ShortCollisions.Planting.Guides

/-!
# Selecting a critical vertex

A critical vertex is an answer of the extended sequence, and then the selection lemma applies, or it is one of its few critical
roots, and then it is unlikely to be a target at all.
-/

noncomputable section
namespace ShortCollisions
open Real Fintype

variable {Ω Q R V I ι H : Type} [Finite Ω] [Nonempty Ω] [Fintype R] [Nonempty R] [Fintype V] [Nonempty V] [Fintype ι] [Fintype H]
  {M : Model Ω Q R V} {S T : ℕ} {L : ℝ}

/-- The selector picks an answer no more often than its preferences allow. -/
theorem pr_selects_answer_le [Fintype I] (E : Exploration M I) (sel : Selector Q R ι) (F : Ω) :
    ((unif (ι → R)).pr fun y => ∃ i, (sel y).result (M.answer F) T = some i ∧ E.IsAnswer F (M.vertex (y i))) ≤
      (∑ p, ind (E.New F p) * M.preference sel T F (M.vertex (E.answer F p))) / card V := by
  have pos : (0 : ℝ) < card V := Nat.cast_pos.2 card_pos
  rw [Finset.sum_div]
  refine (Law.pr_mono _ ?_).trans ((Law.pr_exists_le _ fun p (y : ι → R) => E.New F p ∧
    ∃ i, (sel y).result (M.answer F) T = some i ∧ M.vertex (y i) = M.vertex (E.answer F p)).trans (Finset.sum_le_sum fun p _ => ?_))
  · exact fun y ⟨i, result, p, new, e⟩ => ⟨p, new, i, result, e.symm⟩
  · by_cases new : E.New F p
    · simp only [new, true_and, ind_true, one_mul, Model.preference, mul_div_cancel_left₀ _ pos.ne', le_refl]
    · simp [new]

/-- A target hits a set that does not depend on it no more often than any uniform vertex. -/
theorem pr_target_mem [DecidableEq ι] (M : Model Ω Q R V) (i : ι) (K : (ι → R) → V → Prop)
    (blind : ∀ y r, K (Function.update y i r) = K y) :
    ((unif (ι → R)).pr fun y => K y (M.vertex (y i))) = ((unif (ι → R)).ex fun y => count (K y)) / card V := by
  rw [← Law.ex_div_const, unif_fun, Law.pr_pi_update _ i]
  simp only [blind, Function.update_self, M.pr_vertex]

/-- **A critical vertex is hard to select.** Which vertices are critical for a target may depend on the other targets, through the
view before that target is given. -/
theorem pr_selects_critical_le [DecidableEq ι] (hard : M.HardToSelect S T L) (hL : 1 ≤ L) (few : card ι ≤ T) (small : card H ≤ exp L)
    (off : Offline M S T L) {critical : Ω → V → List R → V → Prop} {k : ℝ} (roots : off.FewCriticalRoots critical k)
    (sel : (H → Prop) → Selector Q R ι) (hint : Ω → H → Prop) (a : V) (view : Ω → (ι → R) → ι → List R)
    (short : ∀ F y i, (view F y i).length < T) (blind : ∀ F y i r, view F (Function.update y i r) i = view F y i) :
    (off.law.ex fun F => (unif (ι → R)).pr fun y =>
        ∃ i, (sel (hint F) y).result (M.answer F) T = some i ∧ critical F a (view F y i) (M.vertex (y i))) ≤
      (2 ^ 61 * L ^ 5 * T * (S + (off.law.ex fun F => count (hint F)) + card ι) + card ι * k) / card V := by
  obtain ⟨samples, answers⟩ := hard ι H few small off.runs off.law _ off.dense sel hint
  let extended (F : Ω) := (samples (hint F)).append off.runs
  let root (F : Ω) (i : ι) (y : ι → R) (v : V) : Prop := critical F a (view F y i) v ∧ ¬(extended F).IsAnswer F v
  have few_roots (i : ι) : (off.law.ex fun F => (unif (ι → R)).ex fun y => count (root F i y)) ≤
      k + 2 ^ 10 * L * off.law.ex fun F => count (hint F) := by
    rw [Law.ex_comm]
    exact Law.ex_le_const _ fun y => roots H small samples hint a (view · y i) fun F => short F y i
  calc _ ≤ off.law.ex fun F =>
          ((∑ p, ind ((extended F).New F p) * M.preference (sel (hint F)) T F (M.vertex ((extended F).answer F p))) +
            ∑ i, (unif (ι → R)).ex fun y => count (root F i y)) / card V := Law.ex_mono _ fun F => by
        rw [add_div]
        refine (Law.pr_le_add _ (G := fun y => ∃ i, root F i y (M.vertex (y i))) ?_).trans
          (add_le_add (pr_selects_answer_le (extended F) (sel (hint F)) F) ?_)
        · rintro y ⟨i, result, h⟩
          by_cases answer : (extended F).IsAnswer F (M.vertex (y i))
          exacts [.inl ⟨i, result, answer⟩, .inr ⟨i, h, answer⟩]
        · rw [Finset.sum_div]
          exact (Law.pr_exists_le _ _).trans
            (Finset.sum_le_sum fun i _ => (pr_target_mem M i (root F i) fun y r => by simp only [root, blind]).le)
    _ ≤ _ := by
        rw [Law.ex_div_const, Law.ex_add]
        refine div_le_div_of_nonneg_right ((add_le_add answers ((Law.ex_sum _ _ _).le.trans
          (Finset.sum_le_sum fun i _ => few_roots i))).trans ?_) (Nat.cast_nonneg _)
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have h0 : 0 ≤ off.law.ex fun F => count (hint F) := Law.ex_nonneg _ _ fun _ => count_nonneg _
        generalize (off.law.ex fun F => count (hint F)) = h at h0
        have L0 : 0 ≤ L := by linarith
        have e₁ : L ^ 4 * (T * S) ≤ L ^ 5 * (T * S) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (by norm_num)) (by positivity)
        have e₂ : card ι * L * h ≤ T * L ^ 5 * h := by gcongr; exact le_self_pow₀ hL (by norm_num)
        have e₃ : 0 ≤ T * L ^ 5 * h := by positivity
        have e₄ : 0 ≤ L ^ 5 * (T * S) := by positivity
        have e₅ : 0 ≤ L ^ 5 * (T * card ι) := by positivity
        linarith

end ShortCollisions
