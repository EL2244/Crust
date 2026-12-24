import Shared.LinearAlgebra.GrowthTactic
import LongSecrets.Statements
import LongSecrets.AlmostAll
import LongSecrets.Korshunov.Correlation
import LongSecrets.Korshunov.Spread
/-!
# Only four sizes are in doubt (Theorem 8.1 and Section 9)

This is a consequence of Korshunov's asymptotic count of monotone functions. The proof is direct, and does not need the count. It
shows that a set two short of the middle is authorized with probability `p = exp (-Ω(n²))`.

Let `h = ⌊n/2⌋`, and let `N` be the number of sets of size `h`. Choose about `M = O(N/h³)` random sets of size `h - 2`, and count the
up-sets that contain them and all the sets of size more than `h`.

* By positive correlation, there are at least `p ^ M * 2 ^ N` (`Korshunov.Correlation`).
* By counting level by level, there are at most `exp (-Ω(N/h)) * 2 ^ N` (`Korshunov.Counting` and `Korshunov.Spread`).

So `p ≤ exp (-Ω(h²))`. A union bound and the symmetry of complementation finish the proof.
-/
namespace LongSecrets
open Finset Filter Real
open scoped FinsetFamily
variable {n : ℕ}

/-- **Inequality (9.2).** Compare the lower bound with the upper bound. -/
theorem sum_le_card_mul_log {h : ℕ} (pos : 1 ≤ h) (hn : h ≤ n / 2) {A : Finset (Fin n)} (hp : 0 < chance A) {𝒜 : Family n}
    (h𝒜 : 𝒜 ⊆ level n #A) :
    ∑ B ∈ level n (h - 1), (3 / 7 - (2 ^ #(above B ∩ forced h 𝒜))⁻¹ : ℝ) ≤ h * #𝒜 * log (1 / chance A) := by
  have compare := (le_card_containing A h h𝒜).trans (card_containing_le pos hn 𝒜)
  rw [mul_comm, mul_le_mul_iff_right₀ (by positivity)] at compare
  replace compare := log_le_log (by positivity) compare
  rw [log_pow, finsetProd_rpow _ _ fun _ _ => by positivity, log_rpow (by positivity), log_prod fun _ _ => by positivity,
    le_inv_mul_iff₀ (by positivity)] at compare
  rw [one_div, log_inv, mul_neg, le_neg, ← sum_neg_distrib, mul_assoc]
  exact compare.trans (sum_le_sum fun B _ => (log_le_sub_one_of_pos (by positivity)).trans_eq (by ring))

/-- **A set that is two short of the middle is hardly ever authorized.** This is the bound at the end of Section 9.4. -/
theorem chance_le {h : ℕ} (five : 5 ≤ h) (hn : h ≤ n / 2) {A : Finset (Fin n)} (hA : #A = h - 2) :
    chance A ≤ exp (-((h - 3) ^ 2 / 28)) := by
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 2 := ⟨h - 2, by omega⟩
  rcases (chance_nonneg A).eq_or_lt with zero | hp
  · exact zero ▸ exp_nonneg _
  have three : (3 : ℝ) ≤ m := mod_cast (by omega : 3 ≤ m)
  have pos : (0 : ℝ) < m - 1 := by linarith
  have hK : ((m + 1).choose 2 : ℝ) = (m + 1) * m / 2 := by simp [Nat.cast_choose_two]
  set ρ : ℝ := 8 / ((m - 1) * ((m + 1) * m)) with hρ
  have h0 : 0 < ρ := by positivity
  have h1 : ρ ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith [mul_nonneg (sub_nonneg.2 three) (sub_nonneg.2 three)])
  -- Average (9.2) over the random family.
  have average := ((coin ρ).iid _).ex_mono fun x =>
    sum_le_card_mul_log (by omega) hn hp (𝒜 := chosen m x) (hA ▸ filter_subset _ _)
  rw [Law.ex_sum, Law.ex_mul_const, Law.ex_const_mul, ex_card_chosen h0.le h1] at average
  have lower := (card_nsmul_le_sum _ _ (2 / 7 : ℝ) fun B hB => ?_).trans average
  · have more : (n.choose m : ℝ) ≤ n.choose (m + 1) := mod_cast Nat.choose_le_succ_of_lt_half_left (by omega)
    have some : (0 : ℝ) < n.choose m := mod_cast Nat.choose_pos (by omega)
    rw [card_level, nsmul_eq_mul] at lower
    have bound : 2 / 7 ≤ (m + 2) * ρ * log (1 / chance A) :=
      le_of_mul_le_mul_left (by push_cast at lower; linarith) some
    rw [hρ, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at bound
    rw [← log_le_iff_le_exp hp, le_neg, ← log_inv, ← one_div]
    push_cast
    exact le_of_mul_le_mul_left (by nlinarith) (show (0 : ℝ) < (m + 2) * 8 by positivity)
  · rw [Law.ex_sub, Law.ex_const]
    linarith [ex_inv_two_pow_le_seventh h0.le h1 (by omega) hn (by rw [hK, hρ]; field_simp; norm_num) (mem_level.1 hB)]

/-- **Proposition 9.1.** -/
theorem chance_two_short (hn : 14 ≤ n) {A : Finset (Fin n)} (hA : #A = n / 2 - 2) : chance A ≤ exp (-(n ^ 2 / 448)) := by
  refine (chance_le (by omega) le_rfl hA).trans (exp_le_exp.2 ?_)
  have : (n : ℝ) ≤ 4 * (n / 2 : ℕ) - 12 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (by omega : n + 12 ≤ 4 * (n / 2))
  nlinarith [n.cast_nonneg (α := ℝ)]

/-- The dual of a family consists of the sets whose complements are not in it. -/
def dual (Γ : Family n) : Family n := Γᶜˢᶜ

/-- Almost all access structures have no authorized set of size `⌊n/2⌋ - 2`, and authorize the complements of all such sets. -/
theorem almostAll_two_from_middle : AlmostAll fun n Γ => ∀ A : Finset (Fin n), #A = n / 2 - 2 → A ∉ Γ ∧ Aᶜ ∈ Γ := by
  refine .of_few_exceptions (δ := fun n => 2 * (2 ^ n * exp (-(n ^ 2 / 448)))) (by growth) ?_
  filter_upwards [eventually_ge_atTop 14] with n hn
  let 𝔈 := (level n (n / 2 - 2)).biUnion fun A => containing {A}
  have few : #𝔈 ≤ 2 ^ n * (exp (-(n ^ 2 / 448)) * #(upSets n)) := by
    refine (Nat.cast_le.2 card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    refine (sum_le_sum fun A hA => (div_le_iff₀ (Nat.cast_pos.2 card_upSets_pos)).1
      (chance_two_short hn (mem_level.1 hA))).trans ?_
    rw [sum_const, card_level, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (mod_cast Nat.choose_le_two_pow _ _) (mul_nonneg (exp_nonneg _) (Nat.cast_nonneg _))
  refine ⟨𝔈 ∪ 𝔈.image dual, ?_, fun Γ hΓ A hA => ?_⟩
  · have : (#(𝔈 ∪ 𝔈.image dual) : ℝ) ≤ #𝔈 + #𝔈 := mod_cast (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    linarith
  have mem {Δ : Family n} (up : IsUpperSet (Δ : Set (Finset (Fin n)))) (h : A ∈ Δ) : Δ ∈ 𝔈 :=
    mem_biUnion.2 ⟨A, mem_level.2 hA, mem_filter.2 ⟨mem_upSets.2 up, singleton_subset_iff.2 h⟩⟩
  refine ⟨fun h => hΓ (mem_union_left _ (mem Γ.isUpperSet h)), not_not.1 fun h => hΓ (mem_union_right _ ?_)⟩
  refine mem_image.2 ⟨dual Γ.authorized, mem (fun B C hBC => ?_) (mem_compl.2 (mt mem_compls.1 h)), by ext; simp [dual]⟩
  simpa only [mem_coe, dual, mem_compl, mem_compls] using mt (Γ.isUpperSet (compl_subset_compl.2 hBC))

/-- **Theorem 8.1.** -/
theorem korshunov : Korshunov := by
  refine almostAll_two_from_middle.mono ?_
  filter_upwards [eventually_ge_atTop 6] with n hn Γ h
  have extend {A : Finset (Fin n)} (hA : #A ≤ n / 2 - 2) := exists_superset_card_eq hA (by rw [Fintype.card_fin]; omega)
  simp only [Nat.even_iff]
  refine ⟨by split_ifs <;> omega, fun A size hA => ?_, fun A size => ?_⟩
  · obtain ⟨B, hAB, hB⟩ := extend (A := A) (by omega)
    exact (h B hB).1 (Γ.isUpperSet hAB hA)
  · obtain ⟨B, hAB, hB⟩ := extend (A := Aᶜ) (by rw [card_compl, Fintype.card_fin]; split_ifs at size <;> omega)
    exact Γ.isUpperSet (compl_le_of_compl_le hAB) (h B hB).2

end LongSecrets
