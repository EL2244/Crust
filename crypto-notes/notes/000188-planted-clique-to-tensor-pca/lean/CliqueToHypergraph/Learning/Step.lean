import CliqueToHypergraph.Learning.Levin
import CliqueToHypergraph.Learning.Selection

/-!
# From a weak prediction of a product to real progress on one factor (Lemma 5.5)

The XOR lemma gives `t` predictors for `r`, one of which points in a good direction. A suitable multiple of it lowers
the mean square of `r` by `3 / (4 Γ)`. We store all the predictors, try all their multiples, and select the best.
-/

noncomputable section

namespace CliqueToHypergraph

open Complexity Finset

variable {A : Type} [Fintype A]

/-- If `φ` points in a good direction, then one of its multiples `j / Γ` makes real progress. -/
theorem exists_step_size {φ r : (A → Bool) → ℝ} {Γ : ℝ} {Z : ℕ} (hΓ : 0 < Γ) (long : 1 ≤ Z * corr φ r)
    (short : corr φ r ≤ 1) (aligned : normSq φ ≤ Γ * corr φ r ^ 2) :
    ∃ j : Fin (Z + 1), (normSq fun y => r y - j.val / Γ * φ y) ≤ normSq r - 3 / (4 * Γ) := by
  have expand (β : ℝ) : (normSq fun y => r y - β * φ y) = normSq r - 2 * β * corr φ r + β ^ 2 * normSq φ := by
    simp only [normSq, corr, ← Law.ex_const_mul, ← Law.ex_sub, ← Law.ex_add]
    exact Law.ex_congr _ fun y => by ring
  generalize corr φ r = a at *
  have ha : 0 < a := pos_of_mul_pos_right (one_pos.trans_le long) Z.cast_nonneg
  obtain ⟨j, low, half⟩ : ∃ j : ℕ, j * a ≤ 1 ∧ 1 / 2 ≤ j * a :=
    ⟨⌊1 / a⌋₊, (le_div_iff₀ ha).1 (Nat.floor_le (by positivity)),
      (div_le_iff₀ ha).1 ((div_right_comm _ _ _).trans_le (Nat.div_two_lt_floor (one_le_one_div ha short)).le)⟩
  refine ⟨⟨j, Nat.lt_succ_of_le (Nat.cast_le.1 (le_of_mul_le_mul_right (low.trans long) ha))⟩, ?_⟩
  calc _ ≤ normSq r - 2 * (j / Γ) * a + (j / Γ) ^ 2 * (Γ * a ^ 2) := by rw [expand]; gcongr
    _ = normSq r - (8 * (j * a) - 4 * (j * a) ^ 2) / (4 * Γ) := by field_simp; ring
    _ ≤ _ := by gcongr; nlinarith only [half, low]

/-- Replacing a predictor by an approximation of it changes the progress little. -/
theorem normSq_sub_mul_le {r φ ψ : (A → Bool) → ℝ} {β B : ℝ} (hβ : |β| ≤ B) (hφ : ∀ y, |r y - β * φ y| ≤ B)
    (hψ : ∀ y, |r y - β * ψ y| ≤ B) :
    (normSq fun y => r y - β * ψ y)
      ≤ (normSq fun y => r y - β * φ y) + 2 * B ^ 2 * (unif _).ex fun y => |ψ y - φ y| := by
  rw [normSq, normSq, ← Law.ex_const_mul, ← Law.ex_add]
  refine Law.ex_mono _ fun y => sub_le_iff_le_add'.1 ?_
  calc _ = -((r y - β * ψ y + (r y - β * φ y)) * β * (ψ y - φ y)) := by ring
    _ ≤ |r y - β * ψ y + (r y - β * φ y)| * |β| * |ψ y - φ y| := by simpa only [abs_mul] using neg_le_abs (_ * β * _)
    _ ≤ (B + B) * B * |ψ y - φ y| := by
      have := (abs_nonneg β).trans hβ
      gcongr
      exact (abs_add_le _ _).trans (add_le_add (hψ y) (hφ y))
    _ = _ := by ring

/-- From some predictors we can build a function that is nearly as close to `r m` as the best of their multiples. -/
theorem exists_best_multiple : ∃ build run : ℕ, ∀ (M A ι : Type) [Bits M] [Fintype A] [Fintype ι] [Nonempty ι]
    (Z S : ℕ) (Γ : ℝ), 2 ≤ Z → Fintype.card ι ≤ Z → Z ≤ S → 1 ≤ Γ →
    ∀ (μ : Law M) (r : M → (A → Bool) → ℝ), EasyReal S (Function.uncurry r) → (∀ m y, |r m y| ≤ 1) →
    ∀ φ : ι → ((A → Bool) → ℝ) → (A → Bool) → ℝ, (∀ i, Predictor Z (φ i)) →
    ∃ ψ : M → (A → Bool) → ℝ, TwoPhase (S ^ build) (Z ^ run) ψ ∧ ∀ k : M → ι × Fin (Z + 1),
      (μ.ex fun m => normSq fun y => r m y - ψ m y)
        ≤ (μ.ex fun m => normSq fun y => r m y - (k m).2.val / Γ * φ (k m).1 (r m) y) + 1 / Z := by
  obtain ⟨K, select⟩ := exists_selection
  iterate 2 apply Exists.intro
  intro M A ι _ _ _ _ Z S Γ hZ few hS hΓ μ r easy hr φ small
  have hβ (j : Fin (Z + 1)) : |j.val / Γ| ≤ Z := by
    rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (by linarith))]
    exact (div_le_self (Nat.cast_nonneg _) hΓ).trans (Nat.cast_le.2 j.is_le)
  have bounded (j : Fin (Z + 1)) (m y) {x : ℝ} (hx : |x| ≤ 1) : |r m y - j.val / Γ * x| ≤ Z + 1 := by
    linarith [abs_sub (r m y) (j.val / Γ * x), hr m y, abs_mul (j.val / Γ) x, hβ j,
      mul_le_of_le_one_right (abs_nonneg (j.val / Γ)) hx]
  obtain ⟨n, hn⟩ : ∃ n, n = 2 * Z ^ 2 * (Z + 1) ^ 2 * (Z + 2) := ⟨_, rfl⟩
  have pos : 0 < n := by rw [hn]; positivity
  have toss (y) := (easy.rewire (f := fun m : M => (m, y)) (by fun_prop)).tossable (hr · y)
  choose stored cheap range close using fun i => (small i).exists_twoPhase (r := r) toss (μ.prod (unif _)) pos
  obtain ⟨ψ, built, best⟩ := select M A (ι × Fin (Z + 1))
    (S + Fintype.card (ι × Fin (Z + 1)) + n + n ^ 2 * (Z * (17 * (S + 3) ^ 4 + 1)) + n ^ 2 * ((Z + 3) * 4))
    (n ^ 2 * ((Z + 3) * 4)) n (by omega) (by omega) (by omega) pos (by omega)
    μ r (fun k m y => k.2.val / Γ * stored k.1 m y) (Z + 1) (easy.mono (by omega))
    (fun k => ((cheap k.1).const_mul _).mono (by omega) le_rfl) fun k m y => bounded _ _ _ (range _ _ _)
  refine ⟨ψ, ?_, fun k => (best k).trans ?_⟩
  · subst hn
    apply built.mono <;> poly_size
  have each (m : M) := (normSq_sub_mul_le ((hβ (k m).2).trans (le_add_of_nonneg_right zero_le_one))
    (fun y => bounded _ m y ((small (k m).1).bounded (hr m) y)) fun y => bounded _ m y (range (k m).1 m y)).trans <|
    add_le_add le_rfl <| mul_le_mul_of_nonneg_left (single_le_sum
      (f := fun i => (unif _).ex fun y => |stored i m y - φ i (r m) y|)
      (fun _ _ => Law.ex_nonneg _ _ fun _ => abs_nonneg _) (mem_univ (k m).1)) (by positivity)
  have total : (μ.ex fun m => ∑ i, (unif _).ex fun y => |stored i m y - φ i (r m) y|) ≤ Z * (1 / n) := by
    refine (μ.ex_sum _ _).trans_le ((sum_le_sum fun i _ => close i).trans ?_)
    rw [sum_const, card_univ, nsmul_eq_mul]
    gcongr
  have many : (Fintype.card (ι × Fin (Z + 1)) : ℝ) ≤ Z * (Z + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]; exact_mod_cast Nat.mul_le_mul_right _ few
  have split : (1 / Z : ℝ) = 2 * (Z + 1) ^ 2 * (Z * (1 / n)) + 2 * (Z * (Z + 1)) * ((Z + 1) ^ 2 / n) := by
    have : (0 : ℝ) < Z := Nat.cast_pos.2 (by omega)
    rw [hn]; push_cast; field_simp; ring
  refine (add_le_add (μ.ex_mono each) le_rfl).trans ?_
  rw [Law.ex_add, Law.ex_const_mul, split, add_assoc]
  gcongr

/-- If a predictor guesses the product of `t` copies of `r`, then a multiple of one of `t` fixed predictors makes real
progress on `r`. -/
theorem exists_progress (t : ℕ) : ∃ K : ℕ, ∀ (A : Type) [Fintype A] (Z : ℕ) (Γ ε : ℝ),
    2 ≤ Z → 0 < Γ → 1 / Z ≤ ε → 1 < ε ^ 2 * Γ ^ t →
    ∀ Φ : ((Fin t × A → Bool) → ℝ) → (Fin t × A → Bool) → ℝ, Predictor Z Φ →
    ∃ φ : Fin t → ((A → Bool) → ℝ) → (A → Bool) → ℝ, (∀ i, Predictor (Z ^ K) (φ i)) ∧
      ∀ r : (A → Bool) → ℝ, (∀ y, |r y| ≤ 1) → ε ≤ corr (Φ (copies t r)) (copies t r) → ∀ L, Z ^ 2 ≤ L →
        ∃ k : Fin t × Fin (L + 1), (normSq fun y => r y - k.2.val / Γ * φ k.1 r y) ≤ normSq r - 3 / (4 * Γ) := by
  obtain ⟨K, of_copies⟩ := Predictor.of_copies t
  apply Exists.intro
  intro A _ Z Γ ε hZ hΓ hε big Φ hΦ
  have hF := (of_copies A _ Z hZ Φ hΦ).rewire (f := fun (y : Fin t → A → Bool) u => y u.1 u.2) (by fun_prop)
  obtain ⟨φ, small, good⟩ := hF.exists_single
  refine ⟨φ, fun i => ?_, fun r hr predicted L hL => ?_⟩
  · apply (small i).mono
    poly_size
  have hZ : (0 : ℝ) < Z := Nat.cast_pos.2 (by omega)
  have advantage : ε ^ 2 ≤ Levin.advantage r (fun y => Φ (copies t r) fun u => y u.1 u.2) ^ 2 :=
    pow_le_pow_left₀ (le_trans (by positivity) hε)
      (predicted.trans_eq (ex_unif_equiv (Equiv.curry (Fin t) A Bool).symm _).symm) 2
  have energy : Levin.energy (fun y => Φ (copies t r) fun u => y u.1 u.2) ≤ 1 :=
    Law.ex_le_const _ fun y => (sq_le_one_iff_abs_le_one _).2 (hF.bounded hr y)
  obtain ⟨i, long, aligned⟩ := good r hr Γ hΓ.le (energy.trans_lt (big.trans_le (by gcongr)))
  have short : corr (φ i r) r ≤ 1 := Law.ex_le_const _ fun y => (le_abs_self _).trans <| by
    rw [abs_mul]; exact mul_le_one₀ ((small i).bounded hr y) (abs_nonneg _) (hr y)
  obtain ⟨j, progress⟩ := exists_step_size (Z := L) hΓ
    (calc (1 : ℝ) = Z ^ 2 * (1 / Z) ^ 2 := by field_simp
      _ ≤ L * ε ^ 2 := by gcongr; exact_mod_cast hL
      _ ≤ _ := by gcongr; exact advantage.trans long) short aligned
  exact ⟨(i, j), progress⟩

/-- **The learning step.** The functions `r` whose product of `t` copies a predictor guesses with advantage `ε` can be
learned, at a rate that is a power of `ε ^ (1 / t)`. -/
theorem learnable_of_predictor (t : ℕ) : ∃ K : ℕ, ∀ (A : Type) [Fintype A] (Γ Z : ℕ) (ε : ℝ),
    2 ≤ Z → 1 ≤ Γ → Γ ≤ Z → 1 / Z ≤ ε → 1 < ε ^ 2 * Γ ^ t →
    ∀ Φ : ((Fin t × A → Bool) → ℝ) → (Fin t × A → Bool) → ℝ, Predictor Z Φ →
      Learnable Γ (Z ^ (K + 1)) K fun r => ε ≤ corr (Φ (copies t r)) (copies t r) := by
  obtain ⟨K, progress⟩ := exists_progress t
  obtain ⟨build, run, best_multiple⟩ := exists_best_multiple
  refine ⟨build + (K + t + 3) + (K + t + 3) * run, fun A _ Γ Z ε hZ hΓ hΓZ hε big Φ hΦ M _ μ r S hS easy hr often => ?_⟩
  have pow_le {j k : ℕ} (h : j ≤ k) : Z ^ j ≤ Z ^ k := Nat.pow_le_pow_right (by omega) h
  have large : K + t + 3 < Z ^ (K + t + 3) := Nat.lt_pow_self hZ
  have hLS : Z ^ (K + t + 3) ≤ S := (pow_le (by omega)).trans hS
  have hΓ : (1 : ℝ) ≤ Γ := Nat.one_le_cast.2 hΓ
  obtain ⟨φ, small, good⟩ := progress A Z Γ ε hZ (by linarith) hε big Φ hΦ
  have good (m : M) (predicted) := good (r m) (hr m) predicted (Z ^ (K + t + 3)) (pow_le (by omega))
  obtain ⟨m₀, predicted⟩ := μ.exists_of_pr_pos (lt_of_lt_of_le (by positivity) often)
  have : Nonempty (Fin t) := ⟨(good m₀ predicted).choose.1⟩
  obtain ⟨ψ, built, best⟩ := best_multiple M A (Fin t) (Z ^ (K + t + 3)) S Γ (by omega)
    (by rw [Fintype.card_fin]; omega) hLS hΓ μ r easy hr φ fun i => (small i).mono (pow_le (by omega))
  refine ⟨ψ, built.mono (Nat.pow_le_pow_right (by omega) (by omega)) ((pow_mul _ _ _).ge.trans (pow_le (by omega))), ?_⟩
  -- Compare with the good multiple if the function is predicted, and with the multiple 0 if it is not.
  have compare (m : M) : ∃ k : Fin t × Fin (Z ^ (K + t + 3) + 1),
      (normSq fun y => r m y - k.2.val / Γ * φ k.1 (r m) y)
        ≤ normSq (r m) - if ε ≤ corr (Φ (copies t (r m))) (copies t (r m)) then 3 / (4 * Γ : ℝ) else 0 := by
    split_ifs with predicted
    exacts [good m predicted, ⟨(Classical.arbitrary _, 0), by simp⟩]
  choose k compare using compare
  have gain := μ.ex_mono compare
  rw [Law.ex_sub, Law.ex_ite] at gain
  have loss : 1 / ((Z ^ (K + t + 3) : ℕ) : ℝ) ≤ 1 / (2 * Γ ^ 2) := by
    have : 2 * Γ ^ 2 ≤ Z ^ 3 := (Nat.mul_le_mul hZ (Nat.pow_le_pow_left hΓZ 2)).trans_eq (by ring)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast this.trans (pow_le (by omega)))
  have balance : 1 / Γ * (3 / (4 * Γ)) = 1 / (2 * Γ ^ 2) + 1 / (4 * Γ ^ 2 : ℝ) := by field_simp; norm_num
  linarith [best k, mul_le_mul_of_nonneg_right often (by positivity : 0 ≤ 3 / (4 * Γ : ℝ))]

end CliqueToHypergraph
