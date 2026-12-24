import CliqueToHypergraph.Learning.Predictors

/-!
# From `t` copies to one: Levin's proof of the XOR lemma

Let `F` correlate with a product of `t` copies of `r`. Take its inner product with `r` in one argument after another.
This leads from `F` to the correlation, so the mean square cannot fall by a large factor `Γ` every time. At an argument
where it does not, we find a predictor for one copy whose angle with `r` is good, however short the predictor is.
-/

noncomputable section

namespace CliqueToHypergraph

open Complexity Finset

variable {A : Type} [Fintype A] {s t : ℕ}

namespace Levin

/-- The inner product of `F` with a product of copies of `r`. -/
def advantage (r : (A → Bool) → ℝ) (F : (Fin t → A → Bool) → ℝ) : ℝ := (unif _).ex fun y => F y * ∏ i, r (y i)

/-- The mean square of `F`. -/
def energy (F : (Fin t → A → Bool) → ℝ) : ℝ := (unif _).ex fun y => F y ^ 2

variable (r : (A → Bool) → ℝ) (F : (Fin (t + 1) → A → Bool) → ℝ)

/-- The inner product of `F` with `r` in the first argument. -/
def contract (rest : Fin t → A → Bool) : ℝ := (unif _).ex fun y => F (Fin.cons y rest) * r y

/-- The predictor for the first argument: the other arguments are weighted by how well `F` predicts with them. -/
def single (y : A → Bool) : ℝ := (unif _).ex fun rest => contract r F rest * F (Fin.cons y rest)

theorem ex_unif_cons (φ : (Fin (t + 1) → A → Bool) → ℝ) :
    (unif _).ex φ = (unif _).ex fun y : A → Bool => (unif _).ex fun rest : Fin t → A → Bool => φ (Fin.cons y rest) :=
  congrArg (Law.ex · id) (law_finCons φ)

theorem advantage_contract : advantage r (contract r F) = advantage r F := by
  rw [advantage, advantage, ex_unif_cons, Law.ex_comm]
  simp only [contract, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ← mul_assoc, Law.ex_mul_const]

theorem corr_single : corr (single r F) r = energy (contract r F) := by
  simp only [corr, single, ← Law.ex_mul_const]
  refine (Law.ex_comm _ _ _).trans (Law.ex_congr _ fun rest => ?_)
  simp only [mul_assoc, Law.ex_const_mul, pow_two]
  rfl

theorem normSq_single_le : normSq (single r F) ≤ energy (contract r F) * energy F := by
  rw [energy.eq_1 F, ex_unif_cons, ← Law.ex_const_mul]
  exact Law.ex_mono _ fun y => Law.ex_mul_sq_le _ _ _

theorem sq_advantage_le (hr : ∀ y, |r y| ≤ 1) (F : (Fin t → A → Bool) → ℝ) : advantage r F ^ 2 ≤ energy F := by
  refine (Law.ex_sq_le _ _).trans (Law.ex_mono _ fun y => ?_)
  rw [mul_pow, ← sq_abs (∏ i, _), abs_prod]
  exact mul_le_of_le_one_right (sq_nonneg _) <| pow_le_one₀ (prod_nonneg fun _ _ => abs_nonneg _) <|
    prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => hr _

end Levin

open Levin in
/-- **The XOR lemma.** A predictor for `t` copies gives `t` predictors for one copy. If its advantage is more than
`Γ ^ (-t / 2)` times its norm, then one of them has an advantage of at least `Γ ^ (-1 / 2)` times its norm. -/
theorem Predictor.exists_single {F : ((A → Bool) → ℝ) → (Fin t → A → Bool) → ℝ} (h : Predictor s F) :
    ∃ φ : Fin t → ((A → Bool) → ℝ) → (A → Bool) → ℝ, (∀ i, Predictor (2 * s + 4 * t) (φ i)) ∧
      ∀ r : (A → Bool) → ℝ, (∀ y, |r y| ≤ 1) → ∀ Γ : ℝ, 0 ≤ Γ → energy (F r) < advantage r (F r) ^ 2 * Γ ^ t →
        ∃ i, advantage r (F r) ^ 2 ≤ corr (φ i r) r ∧ normSq (φ i r) ≤ Γ * corr (φ i r) r ^ 2 := by
  induction t generalizing s with
  | zero =>
    refine ⟨Fin.elim0, fun i => i.elim0, fun r _ Γ _ big => absurd big (not_lt.2 ?_)⟩
    simpa [advantage, energy] using Law.ex_sq_le _ _
  | succ t ih =>
    have contracted : Predictor (s + 1 + 1) fun r => contract r (F r) :=
      .mix _ fun y => (h.rewire (.cons (.const y) .id)).mul (.query y)
    have first : Predictor (s + 1 + 1 + s + 1) fun r => single r (F r) :=
      .mix _ fun rest => (contracted.rewire (.const rest)).mul (h.rewire (.cons .id (.const rest)))
    obtain ⟨φ, small, good⟩ := ih contracted
    refine ⟨Fin.cons (fun r => single r (F r)) φ,
      Fin.cases (first.mono (by omega)) fun i => (small i).mono (by omega), fun r hr Γ hΓ big => ?_⟩
    rw [← advantage_contract] at big ⊢
    by_cases steady : energy (F r) ≤ energy (contract r (F r)) * Γ
    · refine ⟨0, ?_⟩
      rw [Fin.cons_zero, corr_single]
      exact ⟨sq_advantage_le r hr _, (normSq_single_le _ _).trans <|
        (mul_le_mul_of_nonneg_left steady ((sq_nonneg _).trans (sq_advantage_le r hr _))).trans_eq (by ring)⟩
    · rw [pow_succ Γ, ← mul_assoc] at big
      obtain ⟨i, hi⟩ := good r hr Γ hΓ (lt_of_mul_lt_mul_right ((not_le.1 steady).trans big) hΓ)
      exact ⟨i.succ, hi⟩

end CliqueToHypergraph
