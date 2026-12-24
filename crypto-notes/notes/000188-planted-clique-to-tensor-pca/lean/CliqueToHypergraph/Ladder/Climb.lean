import CliqueToHypergraph.Ladder.Stage

/-!
# Climbing the ladder (Section 3 and Construction 5.6)
-/

noncomputable section

namespace CliqueToHypergraph

open Complexity Finset Function

namespace Setting

variable {α : ℝ} {h n Γ : ℕ} (L : Setting α h n Γ)

/-- Each stage ends with a stand-in of value nearly 1. -/
theorem reaches (a : ℕ) (ha : a ≤ h) : ∃ (P : Progress L a (a * (1000 * Γ ^ 3))) (g : GraphScore h n),
    StandIn L.costs a (L.memory (a * (1000 * Γ ^ 3))) g ∧ 0.999 + (h - a) * (3 / Γ) ≤ P.value g := by
  have hΓ : (0 : ℝ) < Γ := by linarith [L.one_le_Γ]
  have reliable : 6000 * (h : ℝ) ≤ Γ := by exact_mod_cast L.reliable
  induction a with
  | zero =>
    rw [zero_mul]
    refine ⟨⟨L.cliques, ∅, le_rfl, le_rfl, le_rfl, by simp⟩, _, by simpa [memory] using standIn_one L.costs, ?_⟩
    have : h * (3 / Γ : ℝ) ≤ 1 / 2000 := by rw [← mul_div_assoc, div_le_iff₀ hΓ]; linarith
    simp [Progress.value, Progress.chance, Responds, response, normSq, penalty]
    linarith
  | succ a ih =>
    obtain ⟨P, g, hg, high⟩ := ih (by omega)
    have left : (a + 1 : ℝ) ≤ h := by exact_mod_cast ha
    have small : (1 / Γ : ℝ) < 0.999 := by rw [div_lt_iff₀ hΓ]; linarith [a.cast_nonneg (α := ℝ)]
    obtain ⟨P', g', hg', next⟩ := P.stage ha ((add_one_mul _ _).ge.trans (Nat.mul_le_mul_right _ ha)) hg
      (small.trans_le ((le_add_of_nonneg_right (mul_nonneg (by linarith) (by positivity))).trans high))
    rw [add_one_mul]
    exact ⟨P', g', hg', by push_cast; linarith⟩

/-- At the top the price of noise is so high that the last stand-in, if it responds, is useful itself. -/
theorem wins : ∃ P : Progress L (h + 1) L.cliques, 0.999 ≤ P.chance fun _ _ => False := by
  classical
  obtain ⟨P, g, hg, high⟩ := L.reaches h le_rfl
  rw [sub_self, zero_mul, add_zero] at high
  refine ⟨P.list g (hg.cheap.choose_spec.mono (by unfold Costs.rung; omega)).easy hg.bounded, high.trans ?_⟩
  rw [Progress.value, ← Law.ex_const_mul, sub_le_iff_le_add]
  refine (L.π.ex_mono fun X => ?_).trans_eq (Law.ex_add _ _ _)
  have price : 0 < penalty h := lt_of_lt_of_le (by norm_num) (le_penalty h)
  refine (Law.pr_le_add _ fun H old => or_iff_not_imp_right.2 fun quiet typical => .inl ?_).trans <|
    add_le_add le_rfl <| Law.pr_le_ex _ (fun H => mul_nonneg price.le (normSq_nonneg (g H))) fun _ loud => loud
  obtain ⟨r, hr, useful⟩ | responds := old typical
  · exact ⟨r, by simp [Progress.list, hr], useful⟩
  refine ⟨g, by simp [Progress.list], responds.trans (le_abs_self _), .inr ?_⟩
  rw [← one_div_div, ← penalty, le_div_iff₀ price]
  linarith [not_le.1 quiet]

end Setting

/-- The number of twists and the number of auxiliary cliques are at most `n`. -/
theorem LadderBounds.le_n {α : ℝ} {h n Γ : ℕ} (B : LadderBounds α h n Γ) : 2 ^ h ≤ n ∧ h * (1000 * Γ ^ 3) ≤ n := by
  have one : (1 : ℝ) ≤ n := by exact_mod_cast B.n_pos
  have room : 2 ^ h ^ 2 * Γ ^ 5 ≤ n := mod_cast B.room.trans (Real.sqrt_le_self_iff.2 (.inr one))
  have hΓ : 0 < Γ := by exact_mod_cast B.one_le_Γ
  exact ⟨(Nat.pow_le_pow_right two_pos (Nat.le_self_pow two_ne_zero h)).trans
      ((Nat.le_mul_of_pos_right _ (Nat.pow_pos hΓ)).trans room),
    B.cliques_lt.le.trans <| (Nat.pow_le_pow_right hΓ (Nat.le_succ 4)).trans
      ((Nat.le_mul_of_pos_left _ (Nat.pow_pos two_pos)).trans room)⟩

theorem LadderBounds.stages_le_n {α : ℝ} {h n Γ : ℕ} (B : LadderBounds α h n Γ) : h ≤ n :=
  Nat.lt_two_pow_self.le.trans B.le_n.1

theorem LadderBounds.Γ_le_n {α : ℝ} {h n Γ : ℕ} (B : LadderBounds α h n Γ) : Γ ≤ n :=
  (Nat.le_self_pow three_ne_zero Γ).trans <|
    (Nat.le_mul_of_pos_left _ (by omega)).trans ((Nat.le_mul_of_pos_left _ B.stages).trans B.le_n.2)

/-- **The ladder.** Draw a clique `X` from `π`, and suppose that whatever a known clique `predicts` can be learned. Then
without knowing `X` we can compute `h + 1` scores from the graph, at one fixed polynomial cost, such that nearly always
one of them responds to `X` and is either not predicted by `X` or very small on random inputs. -/
theorem ladder (K₀ : ℕ) : ∃ K : ℕ, ∀ (α : ℝ) (h n Γ Z : ℕ), LadderBounds α h n Γ → n ≤ Z →
    ∀ (Clique : Type) (π : Law Clique) (inner : Clique → Finset (Inner h n)),
      (∀ X ∈ π.support, ∀ b, (inPart (inner X) b).card ≤ 2 * √n) →
    ∀ predicts : Clique → (Row h n → ℝ) → Prop, (∀ X, Learnable Γ Z K₀ (predicts X)) →
    ∃ scores : Finset (GraphScore h n), scores.card ≤ h + 1 ∧
      (∀ r ∈ scores, EasyReal (Z ^ K) (uncurry r) ∧ ∀ H y, |r H y| ≤ 1) ∧
      0.999 ≤ π.ex fun X => (innerGraph (inner X)).pr fun H => (∀ b, α * √n ≤ (inPart (inner X) b).card) →
        ∃ r ∈ scores, α ^ (6 * h) ≤ |response (α ^ 3) (· ∈ inner X) (r H)| ∧
          (¬ predicts X (r H) ∨ normSq (r H) ≤ 2000 / 2 ^ h.choose 2) := by
  obtain ⟨K₁, costs⟩ := exists_costs
  apply Exists.intro
  intro α h n Γ Z B hn Clique π inner sparse predicts learnable
  obtain ⟨twists, cliques⟩ := B.le_n
  have hZ : 2 ≤ Z := (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 B.stages) 2).trans (twists.trans hn)
  obtain ⟨c, cheap⟩ := costs α h n Z (1000 * Γ ^ 3) hZ hn (twists.trans hn)
    ((Nat.le_mul_of_pos_left _ B.stages).trans (cliques.trans hn))
  let L : Setting α h n Γ := ⟨B, Clique, π, inner, sparse, predicts, Z, K₀, learnable, c⟩
  obtain ⟨P, likely⟩ := L.wins
  obtain ⟨_, P', none, likelier⟩ := P.exists_none_hidden
  refine ⟨P'.listed, P'.few, fun r hr => ⟨(P'.easy r hr).1.mono ?_, (P'.easy r hr).2⟩, ?_⟩
  · have := cliques.trans hn
    dsimp only [L, Setting.total, Setting.memory, Setting.cliques]
    poly_size
  · refine (likely.trans likelier).trans_eq ?_
    simp only [Progress.chance, none, or_false, innerGraph_eq]
    rfl

end CliqueToHypergraph
