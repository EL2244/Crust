import Majority.MonotoneShrinkage.Pieces
import Majority.MonotoneShrinkage.Critical

/-!
# Monotone formulas shrink with exponent 5/2 (Section 7)

Call a piece of the formula simple if it has sensitivity at most 2 after the restriction. A simple piece costs at most
16 leaves. So we split the formula again and again, until every piece is simple, and count the splits. By the bound on
the 2.51st moment of the sensitivity, a piece much smaller than p^(-5/2) rarely has to be split.

The paper sums over a decomposition tree (Definition 7.4 and Lemma 7.5). Here the tree is implicit in two inductions on
the logarithm of the size of a piece, and the constants are a little larger.
-/

namespace Majority
open Complexity Finset

namespace Pieces

variable {ι : Type} {ρ : Restriction ι} {π : Piece ι} {part : Fin 5 → Piece ι} {p : ℝ}

/-- After the restriction, the piece adds at most `k` leaves to whatever is in its hole. -/
def Costs (ρ : Restriction ι) (π : Piece ι) (k : ℕ) : Prop := ∀ f, Monotone f → Lmon (path π f ↾ ρ) ≤ Lmon (f ↾ ρ) + k

variable [Fintype ι] [DecidableEq ι]

/-- With either constant in its hole, the restricted piece has sensitivity at most 2. -/
def IsSimple (ρ : Restriction ι) (π : Piece ι) : Prop := ∀ b, Insensitive (path π (fun _ => b) ↾ ρ)

/-! ## The cost of a piece -/

theorem isSimple_of_size_le (mono : IsMonotone π) (small : size π ≤ 2) (ρ : Restriction ι) : IsSimple ρ π := fun b x =>
  calc _ ≤ sensitivity (path π fun _ => b) (ρ.fill x) :=
        (sensitivity_restrict _ ρ x).trans_le (card_le_card (filter_subset_filter _ (subset_univ _)))
    _ ≤ Lmon (path π fun _ => b) :=
      (sensitivity_le_card_relevant _ _).trans (card_relevant_le_Lmon (mono.monotone monotone_const))
    _ ≤ 2 := (mono.Lmon_le b).trans small

/-- Write π(f) = π(0) ∨ (π(1) ∧ f), and apply Lemma 7.7 twice. -/
theorem IsSimple.costs (simple : IsSimple ρ π) (mono : IsMonotone π) : Costs ρ π 16 := by
  intro f hf
  have monotone (b : Bool) := monotone_restrict (mono.monotone (f := fun _ => b) monotone_const) ρ
  have e : path π f ↾ ρ = gate true (path π (fun _ => false) ↾ ρ) (gate false (path π (fun _ => true) ↾ ρ) (f ↾ ρ)) := by
    rw [gate_true, gate_false]; exact congrArg (· ↾ ρ) (decisionList_eq π f)
  have := Lmon_gate_le true (monotone false) (monotone_gate false (monotone true) (monotone_restrict hf ρ))
  have := Lmon_gate_le false (monotone true) (monotone_restrict hf ρ)
  have := (simple false).Lmon_le (monotone false)
  have := (simple true).Lmon_le (monotone true)
  rw [e]
  omega

theorem Splits.costs (h : Splits π part) {cost : Fin 5 → ℕ} (costs : ∀ k, Costs ρ (part k) (cost k)) :
    Costs ρ π (∑ k, cost k) := by
  intro f hf
  obtain ⟨c, e⟩ := h.path_eq
  have m₃ := (h.isMonotone 3).monotone (f := fun _ => false) monotone_const
  have m₂ := (h.isMonotone 2).monotone m₃
  have m₁ := (h.isMonotone 1).monotone m₂
  have m₄ := (h.isMonotone 4).monotone hf
  have : Lmon ((fun _ => false : BoolFn ι) ↾ ρ) = 0 := Lmon_const false
  have := costs 3 (fun _ => false) monotone_const
  have := costs 2 _ m₃
  have := costs 1 _ m₂
  have := costs 4 _ hf
  have := Lmon_gate_le c (monotone_restrict m₁ ρ) (monotone_restrict m₄ ρ)
  have top := costs 0 _ (monotone_gate c m₁ m₄)
  rw [restrict_gate] at top
  rw [e, Fin.sum_univ_five]
  omega

/-! ## The probability that a piece is not simple -/

/-- A piece is critical if it is not simple although its five parts are. It then costs at most 80 leaves. -/
theorem Splits.pr_critical_le (h : Splits π part) (mono : IsMonotone π) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ((ℛ ι p).pr fun ρ => ¬IsSimple ρ π ∧ ∀ k, IsSimple ρ (part k)) ≤ 2 ^ 81 * p ^ (251 / 100 : ℝ) * size π :=
  calc _ ≤ (ℛ ι p).pr fun ρ => ∃ b, Lmon (path π (fun _ => b) ↾ ρ) ≤ 80 ∧ ¬Insensitive (path π (fun _ => b) ↾ ρ) :=
        Law.pr_mono _ fun ρ ⟨critical, simple⟩ => (not_forall.1 critical).imp fun b sensitive =>
          ⟨(h.costs (fun k => (simple k).costs (h.isMonotone k)) _ monotone_const).trans_eq
            (congrArg (· + 80) (Lmon_const b)), sensitive⟩
    _ ≤ Fintype.card Bool * (2 ^ 80 * (p ^ (251 / 100 : ℝ) * size π)) := Law.pr_exists_le_card_mul_const _ fun b =>
      (pr_small_and_sensitive_le h0 h1 (mono.monotone monotone_const) 80).trans (by gcongr; exact mono.Lmon_le b)
    _ = _ := by rw [Fintype.card_bool]; push_cast; ring

/-- A piece that is not simple contains a critical piece at one of its `j` levels. -/
theorem pr_not_isSimple_le (h0 : 0 ≤ p) (h1 : p ≤ 1) (mono : IsMonotone π) {j : ℕ} (small : size π ≤ 2 ^ j) :
    ((ℛ ι p).pr fun ρ => ¬IsSimple ρ π) ≤ 2 ^ 81 * p ^ (251 / 100 : ℝ) * j * size π := by
  induction j generalizing π with
  | zero => simp [isSimple_of_size_le mono (by omega)]
  | succ j ih =>
    obtain smaller | large := le_or_gt (size π) (2 ^ j)
    · exact (ih mono smaller).trans (by gcongr; omega)
    obtain ⟨part, splits, halves⟩ := exists_splits mono large (by omega)
    have parts := ((ℛ ι p).pr_exists_le fun k ρ => ¬IsSimple ρ (part k)).trans
      (sum_le_sum fun k _ => ih (splits.isMonotone k) (halves k))
    rw [← mul_sum, ← Nat.cast_sum, splits.sum_size] at parts
    refine ((Law.pr_le_add _ fun ρ h => ?_).trans (add_le_add (splits.pr_critical_le mono h0 h1) parts)).trans_eq ?_
    · exact (forall_or_exists_not _).imp_left (And.intro h)
    · push_cast; ring

/-- The share of level `j` in the number of splits. -/
noncomputable def levelShare (j : ℕ) : ℝ := (j + 1) * (499 / 500) ^ j

theorem sum_levelShare_le (j : ℕ) : ∑ i ∈ range j, levelShare i ≤ 500 ^ 2 := by
  have series := hasSum_choose_mul_geometric_of_norm_lt_one 1 (r := (499 / 500 : ℝ)) (by norm_num)
  simp only [Nat.choose_one_right, Nat.cast_succ] at series
  exact (sum_le_hasSum _ (fun _ _ => by positivity) series).trans_eq (by norm_num)

/-- A probability is also at most 1. So the spare factor p^0.01 can be traded for one that decays with the level. -/
theorem pr_not_isSimple_le_levelShare (h0 : 0 < p) (h1 : p ≤ 1) (mono : IsMonotone π) {j : ℕ} (large : 2 ^ j < size π)
    (small : size π ≤ 2 ^ (j + 1)) :
    ((ℛ ι p).pr fun ρ => ¬IsSimple ρ π) ≤ 2 ^ 81 * p ^ (5 / 2 : ℝ) * levelShare j * size π := by
  unfold levelShare
  obtain spare | spare := le_total (p ^ (1 / 100 : ℝ)) ((499 / 500) ^ j)
  · calc _ ≤ _ := pr_not_isSimple_le h0.le h1 mono small
      _ = 2 ^ 81 * p ^ (5 / 2 : ℝ) * ((j + 1) * p ^ (1 / 100 : ℝ)) * size π := by
        rw [show (251 / 100 : ℝ) = 5 / 2 + 1 / 100 by norm_num, Real.rpow_add h0]; push_cast; ring
      _ ≤ _ := by gcongr
  · have hp : ((499 / 500) ^ 250) ^ j ≤ p ^ (5 / 2 : ℝ) := by
      rw [show (5 / 2 : ℝ) = 1 / 100 * (250 : ℕ) by norm_num, Real.rpow_mul_natCast h0.le, pow_right_comm]
      exact pow_le_pow_left₀ (by positivity) spare _
    have hs : (2 : ℝ) ^ j ≤ size π := by exact_mod_cast large.le
    calc _ ≤ (1 : ℝ) := Law.pr_le_one _ _
      _ ≤ ((499 / 500) ^ 250 * (499 / 500) * 2) ^ j := one_le_pow₀ (by norm_num)
      _ = 1 * ((499 / 500) ^ 250) ^ j * (1 * (499 / 500) ^ j) * 2 ^ j := by rw [mul_pow, mul_pow, one_mul, one_mul]
      _ ≤ _ := by gcongr <;> norm_num

/-! ## The number of splits -/

/-- Split the piece until all of its parts are simple, and let `N` be the number of splits. Each makes four more
pieces. -/
theorem exists_few_splits (h0 : 0 < p) (h1 : p ≤ 1) (mono : IsMonotone π) {j : ℕ} (small : size π ≤ 2 ^ j) :
    ∃ N : Restriction ι → ℕ, (∀ ρ, Costs ρ π (16 + 64 * N ρ)) ∧ (∀ ρ, N ρ = 0 → IsSimple ρ π) ∧
      ((ℛ ι p).ex fun ρ => N ρ) ≤ 2 ^ 81 * p ^ (5 / 2 : ℝ) * (∑ i ∈ range j, levelShare i) * size π := by
  classical
  induction j generalizing π with
  | zero =>
    have simple := isSimple_of_size_le mono (by omega)
    exact ⟨fun _ => 0, fun ρ => (simple ρ).costs mono, fun ρ _ => simple ρ, by simp⟩
  | succ j ih =>
    rw [sum_range_succ]
    obtain smaller | large := le_or_gt (size π) (2 ^ j)
    · obtain ⟨N, costs, zero, mean⟩ := ih mono smaller
      refine ⟨N, costs, zero, mean.trans ?_⟩
      gcongr
      exact le_add_of_nonneg_right (by unfold levelShare; positivity)
    obtain ⟨part, splits, halves⟩ := exists_splits mono large (by omega)
    choose N costs _ mean using fun k => ih (splits.isMonotone k) (halves k)
    refine ⟨fun ρ => if IsSimple ρ π then 0 else 1 + ∑ k, N k ρ, fun ρ => ?_, fun ρ => by simp, ?_⟩
    · dsimp only
      split_ifs with simple
      · exact simple.costs mono
      · exact Eq.subst (by simp [sum_add_distrib, ← mul_sum]; omega) (splits.costs (costs · ρ))
    calc _ ≤ ((ℛ ι p).pr fun ρ => ¬IsSimple ρ π) + ∑ k, (ℛ ι p).ex fun ρ => N k ρ := by
          rw [Law.pr_eq, ← Law.ex_sum, ← Law.ex_add]
          exact Law.ex_mono _ fun ρ => by by_cases simple : IsSimple ρ π <;> simp [simple, sum_nonneg]
      _ ≤ _ := add_le_add (pr_not_isSimple_le_levelShare h0 h1 mono large small) (sum_le_sum fun k _ => mean k)
      _ = _ := by rw [← mul_sum, ← Nat.cast_sum, splits.sum_size]; ring

end Pieces

open Pieces in
/-- **Theorem 7.1.** If the formula is split at all, it costs at most 80 leaves for each split. If it is not, its size
is bounded by its total influence, which shrinks by the factor p. -/
theorem monotone_shrinkage : MonotoneShrinkage := by
  refine ⟨80 * 2 ^ 81 * 500 ^ 2, fun n f p hf h0 h1 => ?_⟩
  obtain ⟨F, mono, rfl, sizeF⟩ := exists_smallest_monotoneFormula hf
  obtain ⟨N, costs, zero, mean⟩ := exists_few_splits (π := [⟨true, F⟩]) h0 h1 (List.forall_mem_singleton.2 mono)
    Nat.lt_two_pow_self.le
  rw [show size [⟨true, F⟩] = Lmon F.eval from sizeF] at mean
  have pointwise (ρ) : (Lmon (F.eval ↾ ρ) : ℝ) ≤ 80 * N ρ + 2048 * totalInfluence (F.eval ↾ ρ) := by
    by_cases whole : N ρ = 0
    · exact le_add_of_nonneg_of_le (by positivity)
        (Insensitive.Lmon_le_totalInfluence (path_formula F ▸ zero ρ whole false) (monotone_restrict hf ρ))
    · have cost := costs ρ (fun _ => false) monotone_const
      rw [path_formula, show Lmon ((fun _ => false) ↾ ρ) = 0 from Lmon_const false] at cost
      exact le_add_of_le_of_nonneg (by norm_cast; omega) (mul_nonneg (by norm_num) (totalInfluence_nonneg _))
  have splits : ((ℛ (Fin n) p).ex fun ρ => N ρ) ≤ 2 ^ 81 * p ^ (5 / 2 : ℝ) * 500 ^ 2 * Lmon F.eval :=
    mean.trans (by gcongr; exact sum_levelShare_le _)
  have influence := mul_le_mul_of_nonneg_left (sensitivity_bound n _ hf).2 h0.le
  refine (Law.ex_mono _ pointwise).trans ?_
  rw [Law.ex_add, Law.ex_const_mul, Law.ex_const_mul, ex_totalInfluence_restrict h0.le h1]
  linarith [mul_nonneg h0.le (totalInfluence_nonneg F.eval)]

end Majority
