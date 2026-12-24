import Shared.Probability.Uniform
import Shared.LinearAlgebra.Binomial

/-! # The Littlewood–Offord inequality, from Sperner's theorem -/

noncomputable section

open Finset

variable {ι : Type*}

/-- **The Littlewood–Offord inequality**, with Erdős's constant. If each bit changes its term by at least `d`, then the
sum rarely lies in a given half-open interval of length `d`. -/
theorem littlewood_offord [Fintype ι] (X : ι → Bool → ℝ) {d : ℝ} (h : ∀ i, d ≤ |X i true - X i false|) (c : ℝ) :
    ((unif (ι → Bool)).pr fun b => c ≤ ∑ i, X i (b i) ∧ ∑ i, X i (b i) < c + d) ≤
      (Fintype.card ι).choose (Fintype.card ι / 2) / 2 ^ Fintype.card ι := by
  classical
  have up (i : ι) : ∃ u, X i (!u) ≤ X i u ∧ d ≤ X i u - X i (!u) := by
    rcases le_total (X i false) (X i true) with le | le
    · exact ⟨true, le, (h i).trans_eq (abs_of_nonneg (sub_nonneg.2 le))⟩
    · exact ⟨false, le, (h i).trans_eq ((abs_sub_comm _ _).trans (abs_of_nonneg (sub_nonneg.2 le)))⟩
  choose u le gap using up
  have inj : Function.Injective fun b : ι → Bool => univ.filter fun i => b i = u i := fun x y e => funext fun i =>
    (by decide : ∀ a b c : Bool, (a = c ↔ b = c) → a = b) _ _ (u i) (by
      simpa only [mem_filter, mem_univ, true_and] using Finset.ext_iff.1 e i)
  rw [pr_unif, ← card_map ⟨_, inj⟩, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 (IsAntichain.sperner fun A hA B hB distinct AB => distinct ?_))
    (by positivity)
  obtain ⟨x, hx, rfl⟩ := mem_map.1 hA
  obtain ⟨y, hy, rfl⟩ := mem_map.1 hB
  have differ (i : ι) (ne : x i ≠ y i) : x i = (!u i) ∧ y i = u i :=
    (by decide : ∀ a b c : Bool, (a = c → b = c) → a ≠ b → a = (!c) ∧ b = c) _ _ _
      (fun e => (mem_filter.1 (AB (mem_filter.2 ⟨mem_univ i, e⟩))).2) ne
  refine congrArg _ (funext fun i => by_contra fun ne => ?_)
  have := single_le_sum (f := fun j => X j (y j) - X j (x j)) (fun j _ => sub_nonneg.2 (by
    by_cases e : x j = y j
    · rw [e]
    · rw [(differ j e).1, (differ j e).2]
      exact le j)) (mem_univ i)
  simp only [sum_sub_distrib, (differ i ne).1, (differ i ne).2] at this
  linarith [gap i, (mem_filter.1 hx).2.1, (mem_filter.1 hy).2.2]

theorem littlewood_offord_sqrt [Fintype ι] (X : ι → Bool → ℝ) {d : ℝ} (h : ∀ i, d ≤ |X i true - X i false|) (c : ℝ) :
    ((unif (ι → Bool)).pr fun b => c ≤ ∑ i, X i (b i) ∧ ∑ i, X i (b i) < c + d) ≤ 1 / √(Fintype.card ι + 1) := by
  refine (littlewood_offord X h c).trans ?_
  rw [div_le_iff₀' (by positivity), mul_one_div]
  exact Nat.choose_le_two_pow_div_sqrt _ _
