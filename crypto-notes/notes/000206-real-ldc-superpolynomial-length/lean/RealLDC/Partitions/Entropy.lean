import RealLDC.Background.Blocks

/-!
# The entropy of a partition, and what it gains when a set is cut off
-/

noncomputable section

namespace RealLDC

open Finset Real
open scoped BigOperators

variable {E : Type} [Fintype E] {P Q : Setoid E} {X Z : Finset E} {σ : E}

/-- Split each block of `P` into its part inside `Z` and its part outside. -/
def split (P : Setoid E) (Z : Finset E) : Setoid E := P ⊓ Setoid.ker (· ∈ Z)

omit [Fintype E] in
theorem split_le (P : Setoid E) (Z : Finset E) : split P Z ≤ P := inf_le_left

omit [Fintype E] in
theorem split_mono (h : P ≤ Q) (Z : Finset E) : split P Z ≤ split Q Z := inf_le_inf_right _ h

theorem mem_block_split {τ : E} : τ ∈ block (split P Z) σ ↔ τ ∈ block P σ ∧ (τ ∈ Z ↔ σ ∈ Z) := by
  rw [mem_block, mem_block]
  exact and_congr_right' eq_iff_iff

theorem log_card_block_div_nonneg (h : P ≤ Q) (σ : E) : 0 ≤ log (#(block Q σ) / #(block P σ)) :=
  log_nonneg ((one_le_div (card_block_pos P σ)).2 (card_block_mono h σ))

/-- A block has at most one part on each side of `Z`, and none inside `Z` unless it lies in `X`. -/
private theorem sum_div_card_split_le [DecidableEq E] (hX : ∀ σ ∈ X, block P σ ⊆ X) (hZ : Z ⊆ X) {t : ℝ} (ht : 0 ≤ t)
    (σ : E) : ∑ τ ∈ block P σ, (if τ ∈ Z then t else 1) / #(block (split P Z) τ) ≤ (if σ ∈ X then t else 0) + 1 := by
  have part (s : Finset E) {c : ℝ} (hc : 0 ≤ c) (hs : ∀ τ ∈ s, block (split P Z) τ = s) :
      ∑ τ ∈ s, c / #(block (split P Z) τ) ≤ c := by
    rw [sum_congr rfl fun τ h => by rw [hs τ h], sum_const, nsmul_eq_mul, mul_div_left_comm]
    exact mul_le_of_le_one_right hc (div_self_le_one _)
  simp only [ite_div]
  rw [sum_ite]
  refine add_le_add ?_ (part _ zero_le_one fun τ h => ?_)
  · split_ifs with hσ
    · refine part _ ht fun τ h => ?_
      ext x; simp only [mem_block_split, block_eq_of_mem (mem_filter.1 h).1, (mem_filter.1 h).2, mem_filter, iff_true]
    · refine (sum_eq_zero fun τ h => absurd (hX τ (hZ (mem_filter.1 h).2) ?_) hσ).le
      exact block_eq_of_mem (mem_filter.1 h).1 ▸ self_mem_block P σ
  · ext x; simp only [mem_block_split, block_eq_of_mem (mem_filter.1 h).1, (mem_filter.1 h).2, mem_filter, iff_false]

private theorem expect_ite_mem_const [DecidableEq E] (s : Finset E) (c : ℝ) :
    (𝔼 σ, if σ ∈ s then c else 0) = #s / Fintype.card E * c := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_ite_mem, sum_const, nsmul_eq_mul, div_mul_eq_mul_div]

/-- The entropy, in nats, of the block of a uniformly random element. -/
def entropy (P : Setoid E) : ℝ := 𝔼 σ, log (Fintype.card E / #(block P σ))

theorem entropy_nonneg (P : Setoid E) : 0 ≤ entropy P :=
  expect_nonneg fun σ _ => log_nonneg ((one_le_div (card_block_pos P σ)).2 (card_block_le P σ))

variable [Nonempty E]

theorem entropy_le (P : Setoid E) : entropy P ≤ log (Fintype.card E) :=
  expect_le univ_nonempty fun σ _ => log_le_log (div_pos (Nat.cast_pos.2 Fintype.card_pos) (card_block_pos P σ))
    (div_le_self (Nat.cast_nonneg _) (Nat.one_le_cast.2 (card_pos.2 (block_nonempty P σ))))

theorem entropy_sub (P Q : Setoid E) : entropy P - entropy Q = 𝔼 σ, log (#(block Q σ) / #(block P σ)) := by
  have hN : (Fintype.card E : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [entropy, entropy, ← expect_sub_distrib]
  refine expect_congr rfl fun σ _ => ?_
  rw [log_div hN (card_block_pos P σ).ne', log_div hN (card_block_pos Q σ).ne',
    log_div (card_block_pos Q σ).ne' (card_block_pos P σ).ne']
  ring

theorem entropy_anti (h : P ≤ Q) : entropy Q ≤ entropy P :=
  sub_nonneg.1 (entropy_sub P Q ▸ expect_nonneg fun σ _ => log_card_block_div_nonneg h σ)

/-- Cutting `Z` off a block `β` gains at least `Pr[Z] ln(|β| / |Z|)`. -/
theorem le_entropy_split_sub (hZ : Z ⊆ block P σ) :
    #Z / Fintype.card E * log (#(block P σ) / #Z) ≤ entropy (split P Z) - entropy P := by
  classical
  rw [← expect_ite_mem_const, entropy_sub]
  gcongr with τ
  split_ifs with h
  · have cut : block (split P Z) τ = Z := by
      ext x; simpa only [mem_block_split, block_eq_of_mem (hZ h), h, iff_true, and_iff_right_iff_imp] using @hZ x
    rw [cut, block_eq_of_mem (hZ h)]
  · exact log_card_block_div_nonneg (split_le P Z) τ

/-- Cutting `Z` off a union `X` of blocks gains at most `Pr[Z] ln(e |X| / |Z|)`. -/
theorem entropy_split_sub_le (hX : ∀ σ ∈ X, block P σ ⊆ X) (hZ : Z ⊆ X) (ne : Z.Nonempty) :
    entropy (split P Z) - entropy P ≤ #Z / Fintype.card E * (1 + log (#X / #Z)) := by
  classical
  have z : (0 : ℝ) < #Z := Nat.cast_pos.2 (card_pos.2 ne)
  have x : (0 : ℝ) < #X := Nat.cast_pos.2 (card_pos.2 (ne.mono hZ))
  -- As in Gibbs' inequality, use `ln x ≤ x - 1`, with the weight `|Z| / |X|` inside `Z` and the weight `1` outside.
  let w (σ : E) : ℝ := if σ ∈ Z then #Z / #X else 1
  have gibbs (σ : E) : log (#(block P σ) / #(block (split P Z) σ)) ≤
      #(block P σ) * (w σ / #(block (split P Z) σ)) - 1 + if σ ∈ Z then log (#X / #Z) else 0 := by
    have ratio := div_pos (card_block_pos P σ) (card_block_pos (split P Z) σ)
    have pos : 0 < w σ := by simp only [w]; split_ifs; exacts [div_pos z x, one_pos]
    have log_w : (if σ ∈ Z then log (#X / #Z) else 0) = -log (w σ) := by
      simp only [w]; split_ifs <;> simp [← log_inv]
    have := log_le_sub_one_of_pos (mul_pos pos ratio)
    rw [log_mul pos.ne' ratio.ne', mul_div_left_comm] at this
    linarith
  have total : 𝔼 σ, #(block P σ) * (w σ / #(block (split P Z) σ)) ≤ 𝔼 σ, ((if σ ∈ X then (#Z / #X : ℝ) else 0) + 1) := by
    rw [← expect_avg P, ((constOnBlocks_block P).comp fun β => (#β : ℝ)).avg_mul]
    exact expect_le_expect fun σ _ => (card_mul_expect _ _).trans_le (sum_div_card_split_le hX hZ (div_pos z x).le σ)
  have := expect_le_expect (s := univ) fun σ _ => gibbs σ
  simp only [expect_add_distrib, expect_sub_distrib, Fintype.expect_const, expect_ite_mem_const] at this total
  rw [show (#X / Fintype.card E * (#Z / #X) : ℝ) = #Z / Fintype.card E by field_simp] at total
  rw [entropy_sub]
  linarith

end RealLDC
