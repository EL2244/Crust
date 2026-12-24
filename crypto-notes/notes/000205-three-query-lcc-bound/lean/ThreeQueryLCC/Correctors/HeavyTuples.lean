import ThreeQueryLCC.Correctors.Degrees

/-!
# Heavy tuples (Section 13, Step 3)

With `q = 2 r + 2` queries, half of a whole path has `r + 1` variables. If we read them one at a time, such a half has
overlap `u ^ (2 r + 2) = n u` with itself, which is too much if it occurs in many trees. But only few tuples can be that
heavy, so we can afford to give each of them a variable of its own.
-/

noncomputable section

namespace ThreeQueryLCC.Correctors.SmoothMap

open Finset hiding card
open Fintype (card)

variable {X ι A : Type} [Fintype ι] [Fintype A] [DecidableEq ι] [DecidableEq A] {q r : ℕ} {δ B u : ℝ}

/-- The total weight, over all rows, of the paths whose half `e` is the tuple `ξ`. -/
def frequency (T : SmoothMap q δ ι A) (e : Fin r → Fin q) (ξ : Fin r → Var q ι A) : ℝ :=
  ∑ i, ∑ π, if ξ = half e π then T.weight i π else 0

theorem frequency_nonneg (T : SmoothMap q δ ι A) (e : Fin r → Fin q) (ξ : Fin r → Var q ι A) : 0 ≤ T.frequency e ξ :=
  sum_nonneg fun i _ => sum_nonneg fun π _ => by have := T.nonneg i π; positivity

/-- The overlap of two halves, up to a constant, if the tuples in `H` have variables of their own. -/
def heavyOverlap (u : ℝ) (H : Finset (Fin r → Var q ι A)) (α α' : Fin r → Var q ι A) : ℝ :=
  1 + card ι * common α α' + if α ∉ H ∧ α = α' then card ι * u else 0

namespace Scales

variable {T : SmoothMap (2 * r + 2) δ ι A} (S : T.Scales B u)
include S

theorem root_even : (u ^ 2) ^ r * u = card ι := by rw [← pow_mul, ← pow_succ, ← S.root]; rfl

theorem sum_frequency (e : Fin (r + 1) → Fin (2 * r + 2)) : ∑ ξ, T.frequency e ξ ≤ B ^ 2 * card ι := by
  have hB := S.two_le
  calc _ = ∑ i, ∑ π, T.weight i π := sum_comm.trans (sum_congr rfl fun i _ => by rw [sum_comm]; simp)
    _ ≤ card ι * card A * B := (sum_le_sum fun i _ => S.row i).trans (by simp)
    _ ≤ _ := by grw [S.alphabet_le]; linarith

/-- Few tuples have frequency above `1 / u`. -/
theorem exists_heavy (e e' : Fin (r + 1) → Fin (2 * r + 2)) : ∃ H : Finset (Fin (r + 1) → Var (2 * r + 2) ι A),
    #H ≤ B ^ 3 * card ι * u ∧ (∀ ξ ∉ H, u * T.frequency e ξ ≤ 1) ∧ ∀ ξ ∉ H, u * T.frequency e' ξ ≤ 1 := by
  have hu : 0 ≤ u := zero_le_one.trans S.one_le
  have nonneg (e ξ) := mul_nonneg hu (T.frequency_nonneg (r := r + 1) e ξ)
  refine ⟨univ.filter fun ξ => 1 < u * T.frequency e ξ + u * T.frequency e' ξ, ?_,
    fun ξ light => by simp at light; linarith [nonneg e' ξ], fun ξ light => by simp at light; linarith [nonneg e ξ]⟩
  calc _ ≤ ∑ ξ, (u * T.frequency e ξ + u * T.frequency e' ξ) := by
        rw [card_filter, Nat.cast_sum]
        exact sum_le_sum fun ξ _ => by split_ifs <;> push_cast <;> linarith [nonneg e ξ, nonneg e' ξ]
    _ ≤ 2 * B ^ 2 * card ι * u := by
        grw [sum_add_distrib, ← mul_sum, ← mul_sum, S.sum_frequency, S.sum_frequency]
        linarith
    _ ≤ _ := by rw [pow_succ' B 2]; gcongr; exact S.two_le

/-- Read the tuples in `H` from variables of their own, and the others one variable at a time. -/
theorem readable_heavy {Y : X → Fin (2 * r + 2) → ι × A → ℝ} (hY : ∀ x k v, |Y x k v| ≤ 2)
    {H : Finset (Fin (r + 1) → Var (2 * r + 2) ι A)} (few : #H ≤ B ^ 3 * card ι * u) :
    Readable (fun x α => monomial (Y x) α) (B ^ 2 * cost B u (card ι)) fun α α' => B ^ 6 * heavyOverlap u H α α' := by
  have hB := S.two_le
  have hu := S.one_le
  have hn : (1 : ℝ) ≤ card ι := pow_zero u ▸ S.pow_le_length (Nat.zero_le _)
  have bounded (x) (α : H) : |monomial (Y x) α.1| ≤ B :=
    calc _ ≤ ∏ _s : Fin (r + 1), (32 : ℝ) :=
          (abs_prod _ _).trans_le (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun _ _ => (hY ..).trans (by norm_num))
      _ ≤ B := le_trans (by rw [prod_const]; exact pow_le_pow_right₀ (by norm_num) (by simp; omega)) S.pow_le
  have enough : card H ≤ B ^ 3 * card ι / u ^ 2 * card ι :=
    calc (card H : ℝ) ≤ B ^ 3 * card ι / u ^ 2 * u ^ 3 := by rw [Fintype.card_coe]; exact few.trans_eq (by field_simp)
      _ ≤ _ := by gcongr; exact S.pow_le_length (by have := S.three_le; omega)
  refine ((S.readable_outside (by omega) hY H).mul
    (readable_ite (by linarith) bounded hn le_rfl S.one_le_copies enough (· ∈ H) Subtype.mk)).mono
    (fun x α => by split_ifs <;> simp) ?_ fun α α' => ?_
  · rw [← cost, ← add_one_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith) S.cost_nonneg
  rw [mul_mul_mul_comm]
  refine mul_le_mul (by nlinarith [pow_pos (two_pos.trans_le hB) 5]) ?_ (by positivity) (by positivity)
  have shared : (0 : ℝ) ≤ card ι * common α α' := by positivity
  by_cases heavy : α ∈ H <;> obtain rfl | ne := eq_or_ne α α'
  · simp [heavyOverlap, heavy, common]
    nlinarith [r.cast_nonneg (α := ℝ)]
  · simpa [heavyOverlap, heavy, ne] using shared
  · have self : (u ^ 2) ^ common α α = card ι * u := by simp [common, ← S.root_even]; ring
    simp [heavyOverlap, heavy, self]
    positivity
  · obtain ⟨s, hs⟩ := Function.ne_iff.1 ne
    have some : common α α' < #(univ : Finset (Fin (r + 1))) := card_lt_card (filter_ssubset.2 ⟨s, mem_univ _, hs⟩)
    simpa [heavyOverlap, heavy, ne] using pow_le_one_add (r := r) (one_le_pow₀ hu) (by simpa using some)
      (S.root_even ▸ le_mul_of_one_le_right (by positivity) hu : (u ^ 2) ^ r ≤ card ι)

variable {e : Fin (r + 1) → Fin (2 * r + 2)} {H : Finset (Fin (r + 1) → Var (2 * r + 2) ι A)}

theorem sum_heavyOverlap (i : ι × A) (ξ : Fin (r + 1) → Var (2 * r + 2) ι A) :
    ∑ π, T.weight i π * heavyOverlap u H ξ (half e π) ≤
      B + B ^ 2 + (if ξ ∈ H then 0 else card ι * u) * ∑ π, if ξ = half e π then T.weight i π else 0 :=
  calc _ = ∑ π, T.weight i π + card ι * ∑ π, T.weight i π * common ξ (half e π) +
          (if ξ ∈ H then 0 else card ι * u) * ∑ π, if ξ = half e π then T.weight i π else 0 := by
        simp only [mul_sum, ← sum_add_distrib, heavyOverlap, ite_and, ite_not]
        exact sum_congr rfl fun π _ => by split_ifs <;> ring
    _ ≤ _ := by grw [S.row, S.sum_common (by omega), mul_div_cancel₀ _ S.length_pos.ne']

/-- A half has total overlap `≲ u` with the terms of any one row. -/
theorem heavyOverlap_row (i : ι × A) (ξ : Fin (r + 1) → Var (2 * r + 2) ι A) :
    ∑ π, T.weight i π * heavyOverlap u H ξ (half e π) ≤ B ^ 4 * u := by
  have hB := S.two_le
  have hu := S.one_le
  have hn := S.length_pos
  have rare : ∑ π, (if ξ = half e π then T.weight i π else 0) ≤ B / card ι := by
    refine le_trans (sum_le_sum fun π _ => ?_) (S.sum_half_eq i (ξ 0) e 0)
    have := T.nonneg i π
    by_cases same : ξ = half e π
    · rw [ite_eq_left same, ite_eq_left (congrFun same 0)]
    · rw [ite_eq_right same]
      positivity
  calc _ ≤ (B + B ^ 2) * u + card ι * u * (B / card ι) := by
        grw [S.sum_heavyOverlap, rare]
        gcongr ?_ + ?_ * _
        exacts [le_mul_of_one_le_right (by positivity) hu, by split_ifs; exacts [by positivity, le_rfl]]
    _ = (B * 2 + B ^ 2) * u := by field_simp; ring
    _ ≤ _ := by gcongr; nlinarith [mul_nonneg (sq_nonneg B) (show 0 ≤ B ^ 2 - 2 by nlinarith)]

/-- If all the heavy tuples are in `H`, then on average over the rows it has total overlap only `≲ 1`. -/
theorem heavyOverlap_rows (light : ∀ ξ ∉ H, u * T.frequency e ξ ≤ 1) (ξ : Fin (r + 1) → Var (2 * r + 2) ι A) :
    ∑ i, ∑ π, T.weight i π * heavyOverlap u H ξ (half e π) ≤ B ^ 4 * card ι := by
  have hB := S.two_le
  have hn := S.length_pos
  calc _ ≤ card ι * card A * (B + B ^ 2) + (if ξ ∈ H then 0 else card ι * u) * T.frequency e ξ := by
        refine (sum_le_sum fun i _ => S.sum_heavyOverlap i ξ).trans_eq ?_
        rw [sum_add_distrib, ← mul_sum, frequency, sum_const, nsmul_eq_mul, card_univ, Fintype.card_prod, Nat.cast_mul]
    _ ≤ card ι * B * (B + B ^ 2) + card ι := by
        gcongr
        · exact S.alphabet_le
        split_ifs with heavy
        exacts [by simp, by nlinarith [light ξ heavy]]
    _ = (B ^ 3 + B ^ 2 + 1) * card ι := by ring
    _ ≤ _ := by gcongr; nlinarith [mul_nonneg (sq_nonneg B) (show 0 ≤ B ^ 2 - B - 2 by nlinarith)]

end Scales

end ThreeQueryLCC.Correctors.SmoothMap
