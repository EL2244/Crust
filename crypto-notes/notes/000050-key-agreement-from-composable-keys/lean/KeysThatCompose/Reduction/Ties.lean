import KeysThatCompose.Reduction.Ties.Anticoncentration
import KeysThatCompose.Reduction.Ties.Degrees

/-!
# Ties are rare (Lemma 10.3)

Relabel a tournament at random, and count the wins of two given letters against a given middling set. They are tied with
probability at most `40 n^(-1/3)`.

Two random players almost always have many results in common, and many that differ. The difference of their counts is
then a sum of varied weights over a random set, and such a sum is rarely zero. Taking "many" to mean `n^(2/3)` balances
the two ways to fail.
-/

noncomputable section
namespace KeysThatCompose
open Finset

variable {n : ℕ} {Γ : Games n} {A : Finset (Fin n)} {x y : Fin n} {h : ℝ}

/-- How much better `u` does than `v` against `w`. -/
def margin (Γ : Games n) (u v w : Fin n) : ℤ := (if Γ u w then 1 else 0) - if Γ v w then 1 else 0

theorem margin_eq_zero {u v w : Fin n} : margin Γ u v w = 0 ↔ Γ v w = Γ u w := by
  unfold margin
  cases Γ u w <;> cases Γ v w <;> simp

theorem wins_relabel_eq_iff (π : Key n) :
    wins (relabel π⁻¹ Γ) A x = wins (relabel π⁻¹ Γ) A y ↔ ∑ z ∈ A, margin Γ (π x) (π y) (π z) = 0 := by
  simp only [wins, relabel, inv_inv, margin, sum_sub_distrib, sum_boole, sub_eq_zero, Nat.cast_inj]

/-- Two random players seldom have nearly the same results, or nearly opposite ones. -/
theorem IsTournament.pr_not_varied_le (tournament : IsTournament Γ) (nonneg : 0 ≤ h) (ne : x ≠ y) :
    ((unif (Key n)).pr fun π => ¬Varied h (margin Γ (π x) (π y))) ≤ (8 * h + 5) / n := by
  have : Nonempty (Fin n) := ⟨x⟩
  have similar (results : Fin n → Bool) :
      ((unif (Fin n)).pr fun v => #{w | Γ v w ≠ results w} ≤ h) ≤ (4 * h + 2) / n := by
    rw [pr_unif, Fintype.card_fin]
    exact div_le_div_of_nonneg_right (tournament.card_similar_le nonneg results) n.cast_nonneg
  have rare (u : Fin n) :
      ((unif (Fin n)).pr fun v => ¬Varied h (margin Γ u v)) ≤ (4 * h + 2) / n + (4 * h + 2) / n := by
    refine le_trans (Law.pr_le_add _ fun v notVaried => ?_) (add_le_add (similar (Γ u)) (similar fun w => !Γ u w))
    simp only [Varied, ne_eq, margin_eq_zero, not_and_or, not_le] at notVaried
    exact notVaried.imp le_of_lt fun opposite => by simpa using opposite.le
  refine le_trans (Law.pr_mono _ fun π notVaried => ?_)
    ((pr_images_related_le (injective_pair_iff_ne.2 ne) _ rare).trans_eq ?_)
  · simpa using notVaried
  · simp only [Nat.choose_self, Fintype.card_fin, Nat.cast_one]
    ring

/-- A third of the letters can be paired across the boundary of a middling set, without touching two given letters. -/
theorem Middling.exists_pairing (middling : Middling A) (large : 90 ≤ n) (x y : Fin n) :
    ∃ P : Pairing (Fin (n / 6 + 1)) A, P.Avoids x ∧ P.Avoids y := by
  have room (B : Finset (Fin n)) (big : n ≤ 5 * #B) :
      ∃ f : Fin (n / 6 + 1) ↪ Fin n, ∀ i, f i ∈ B ∧ f i ≠ x ∧ f i ≠ y := by
    have := le_card_sdiff {x, y} B
    have := card_le_two (a := x) (b := y)
    obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin (n / 6 + 1)) (s := B \ {x, y})
      (by rw [Fintype.card_fin]; omega)
    exact ⟨f, fun i => by simpa using hf ⟨i, rfl⟩⟩
  obtain ⟨inside, hin⟩ := room A middling.1
  obtain ⟨outside, hout⟩ := room Aᶜ (by have := middling.2; rw [card_compl, Fintype.card_fin]; omega)
  exact ⟨⟨inside, outside, fun i => (hin i).1, fun i => mem_compl.1 (hout i).1⟩,
    fun i => ⟨(hin i).2.1, (hout i).2.1⟩, fun i => ⟨(hin i).2.2, (hout i).2.2⟩⟩

/-- The probability of a tie, for any meaning `h` of "many". -/
theorem pr_tie_le (tournament : IsTournament Γ) (middling : Middling A) (ne : x ≠ y) (large : 90 ≤ n) (pos : 0 < h) :
    ((unif (Key n)).pr fun ρ => wins (relabel ρ Γ) A x = wins (relabel ρ Γ) A y) ≤
      1 / √(h / 48 / 2) + Real.exp (-(h / 48 / 8)) + ((8 * h + 5) / n + (n * n : ℕ) * (2 * Real.exp (-(h / 48)))) := by
  have : Nonempty (Fin n) := ⟨x⟩
  obtain ⟨P, avoidsX, avoidsY⟩ := middling.exists_pairing large x y
  let LowContrast (u v : Fin n) (π : Key n) : Prop := P.contrast (fun z => margin Γ u v (π z)) < h / 48
  -- Almost always, no two players with a varied margin have low contrast.
  have unlucky : ((unif (Key n)).pr fun π => ∃ p : Fin n × Fin n, Varied h (margin Γ p.1 p.2) ∧ LowContrast p.1 p.2 π) ≤
      (n * n : ℕ) * (2 * Real.exp (-(h / 48))) := by
    refine (Law.pr_exists_le_card_mul_const _ fun p => ?_).trans_eq (by rw [Fintype.card_prod, Fintype.card_fin])
    by_cases varied : Varied h (margin Γ p.1 p.2)
    · exact (Law.pr_mono _ fun _ => And.right).trans
        (P.pr_low_contrast_le (by simp only [Fintype.card_fin]; omega) varied)
    · exact (Law.pr_eq_zero _ fun _ both => varied both.1).trans_le (by positivity)
  have seldomLow := ((unif (Key n)).pr_le_add (E := fun π => LowContrast (π x) (π y) π) fun π low =>
    or_iff_not_imp_left.2 fun varied => ⟨(π x, π y), not_not.1 varied, low⟩).trans
      (add_le_add (tournament.pr_not_varied_le pos.le ne) unlucky)
  -- Stirring does not move `x` or `y`, and if the contrast is high it seldom leaves them tied.
  rw [← pr_unif_comp law_inv, pr_unif_eq_perturbed P.stir]
  refine (Law.ex_le_add_pr _ (by positivity) (fun _ => Law.pr_le_one ..) fun π high => ?_).trans
    (add_le_add le_rfl seldomLow)
  refine le_trans (Law.pr_mono_support _ fun σ hσ tie => ?_)
    (P.pr_stir_sum_eq_zero_le _ (by positivity) (not_lt.1 high))
  simpa only [wins_relabel_eq_iff, Equiv.Perm.mul_apply, P.apply_of_mem_stir hσ avoidsX,
    P.apply_of_mem_stir hσ avoidsY] using tie

/-- **Ties are rare** (Lemma 10.3). Here `t` is the cube root of the number of letters. -/
theorem ties_are_rare (tournament : IsTournament Γ) (middling : Middling A) (ne : x ≠ y) {t : ℝ} (cube : n = t ^ 3)
    (large : 40320 ≤ t) : ((unif (Key n)).pr fun ρ => wins (relabel ρ Γ) A x = wins (relabel ρ Γ) A y) ≤ 40 / t := by
  have pos : 0 < t := by linarith
  have one : 1 ≤ t := by linarith
  have many : (90 : ℝ) ≤ n := by linarith [le_self_pow₀ one three_ne_zero]
  have square : 40320 * t ≤ t ^ 2 := by rw [sq]; gcongr
  have tiny {s : ℝ} (le : t ≤ s) : t ^ 6 * Real.exp (-s) ≤ 1 / t := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos s) pos, one_mul]
    calc t ^ 6 * t = t ^ 7 * 40320 / 40320 := by ring
      _ ≤ t ^ 7 * t / 40320 := by gcongr
      _ = t ^ 8 / (Nat.factorial 8 : ℕ) := by rw [← pow_succ]; norm_num [Nat.factorial]
      _ ≤ Real.exp s := (Real.pow_div_factorial_le_exp t pos.le 8).trans (Real.exp_le_exp.2 le)
  have stirred : 1 / √(t ^ 2 / 48 / 2) ≤ 10 * (1 / t) :=
    (one_div_le_one_div_of_le (by positivity) (Real.le_sqrt_of_sq_le (x := t / 10) (by linarith))).trans_eq
      (by field_simp)
  have fewPairs : Real.exp (-(t ^ 2 / 48 / 8)) ≤ 1 / t :=
    (le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ one)).trans (tiny (by linarith))
  have alike : (8 * t ^ 2 + 5) / n ≤ 9 * (1 / t) := by
    rw [cube, div_le_iff₀ (by positivity), show 9 * (1 / t) * t ^ 3 = 9 * t ^ 2 by field_simp]
    linarith
  have lowContrast := tiny (s := t ^ 2 / 48) (by linarith)
  have bound := pr_tie_le tournament middling ne (by exact_mod_cast many) (pow_pos pos 2)
  rw [show ((n * n : ℕ) : ℝ) = t ^ 6 by rw [Nat.cast_mul, cube]; ring] at bound
  rw [← mul_one_div 40]
  linarith [one_div_pos.2 pos]

end KeysThatCompose
