import LongSecrets.Korshunov.Counting
/-!
# A few small sets force sets all over the middle level (Section 9.4)

Choose each set of size `m` independently with probability `ρ`. An upper neighbour of a set `B` of size `m + 1` is forced by any of the
`K` sets made from it by removing two elements of `B`. Different neighbours use different sets, so these events are independent.
-/
namespace LongSecrets
open Finset
variable {n m : ℕ} {ρ : ℝ}

/-- The sets of size `m` whose coin shows heads. -/
def chosen (m : ℕ) (x : Finset (Fin n) → Bool) : Family n := {A ∈ level n m | x A}

theorem ex_card_chosen (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) : (((coin ρ).iid _).ex fun x => (#(chosen (n := n) m x) : ℝ)) = n.choose m * ρ := by
  simp only [chosen, Law.ex_card_filter]
  rw [sum_congr rfl fun A _ => (Law.pr_pi_apply (fun _ => coin ρ) A fun b => b = true).trans (pr_coin h0 h1), sum_const, card_level, nsmul_eq_mul]

/-- The expectation of `2 ^ (-c_B)` is at most `(1 - θ/2) ^ d`, where `1 - θ = (1 - ρ) ^ K` and `B` has `d` upper neighbours. -/
theorem ex_inv_two_pow_le (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hm : 1 ≤ m) {B : Finset (Fin n)} (hB : #B = m + 1) :
    (((coin ρ).iid _).ex fun x => (2 ^ #(above B ∩ forced (m + 2) (chosen m x)))⁻¹) ≤
      ((1 + (1 - ρ) ^ (m + 1).choose 2) / 2) ^ (n - (m + 1)) := by
  let helpful (i : Fin n) : Family n := (powersetCard (m - 1) B).image (insert i)
  let g (i : Fin n) (x : Finset (Fin n) → Bool) : ℝ := if ∀ A ∈ helpful i, x A = false then 1 else 2⁻¹
  have nonneg (i x) : 0 ≤ g i x := by simp only [g]; split_ifs <;> norm_num
  have outside {i A} (hA : A ∈ helpful i) : i ∈ A ∧ A ⊆ insert i B := by
    obtain ⟨D, hD, rfl⟩ := mem_image.1 hA
    exact ⟨mem_insert_self i D, insert_subset_insert i (mem_powersetCard.1 hD).1⟩
  have fresh {i D} (hi : i ∈ Bᶜ) (hD : D ∈ powersetCard (m - 1) B) : i ∉ D := fun h => mem_compl.1 hi ((mem_powersetCard.1 hD).1 h)
  calc _ ≤ ((coin ρ).iid _).ex fun x => ∏ i ∈ Bᶜ, g i x := by
        refine Law.ex_mono _ fun x => ?_
        rw [prod_ite, prod_const_one, one_mul, prod_const, inv_pow]
        refine inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two ?_)
        refine card_le_card_of_injOn (insert · B) (fun i hi => ?_) ((insert_inj_on' B).mono fun i hi => (mem_filter.1 hi).1)
        obtain ⟨hi, hit⟩ := mem_filter.1 hi
        simp only [not_forall, Bool.not_eq_false] at hit
        obtain ⟨A, hA, heads⟩ := hit
        refine mem_inter.2 ⟨insert_mem_upShadow (mem_singleton_self B) (mem_compl.1 hi), mem_filter.2
          ⟨by rw [mem_level, card_insert_of_notMem (mem_compl.1 hi), hB], A, mem_filter.2 ⟨?_, heads⟩, (outside hA).2⟩⟩
        obtain ⟨D, hD, rfl⟩ := mem_image.1 hA
        rw [mem_level, card_insert_of_notMem (fresh hi hD), (mem_powersetCard.1 hD).2]
        omega
    _ ≤ ∏ i ∈ Bᶜ, ((coin ρ).iid _).ex (g i) := by
        -- Each coin matters to at most one factor.
        simpa using finner (fun _ => coin ρ) le_rfl Bᶜ helpful (fun A => card_le_one.2 fun i hi i' hi' =>
          (mem_insert.1 ((outside (mem_filter.1 hi').2).2 (outside (mem_filter.1 hi).2).1)).resolve_right
            (mem_compl.1 (mem_filter.1 hi).1)) g nonneg
          fun i x x' agree => if_congr (forall₂_congr fun A hA => by rw [agree A hA]) rfl rfl
    _ = _ := by
        rw [show n - (m + 1) = #Bᶜ by rw [card_compl, Fintype.card_fin, hB], ← prod_const]
        refine prod_congr rfl fun i hi => ?_
        rw [Law.ex_ite, Law.pr_pi_forall_mem _ _ fun _ b => b = false, prod_const, ← Law.mass_def, mass_coin h0 h1,
          card_image_of_injOn fun D hD D' hD' e => by rw [← erase_insert (fresh hi hD), e, erase_insert (fresh hi hD')],
          card_powersetCard, hB, Nat.choose_symm_of_eq_add (show m + 1 = m - 1 + 2 by omega)]
        simp only [Bool.false_eq_true, ite_false]
        ring

/-- With `ρ K = 4 / (h - 3)`, where `h = m + 2`, the expectation is less than `1/7`. -/
theorem ex_inv_two_pow_le_seventh (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hm : 3 ≤ m) (hn : m + 2 ≤ n / 2)
    (hρ : ρ * (m + 1).choose 2 = 4 / (m - 1)) {B : Finset (Fin n)} (hB : #B = m + 1) :
    (((coin ρ).iid _).ex fun x => (2 ^ #(above B ∩ forced (m + 2) (chosen m x)))⁻¹) ≤ 1 / 7 := by
  have three : (3 : ℝ) ≤ m := mod_cast hm
  have pos : (0 : ℝ) < m - 1 := by linarith
  have missed : (1 - ρ) ^ (m + 1).choose 2 ≤ 1 - 4 / (m + 3 : ℕ) := calc
    _ ≤ Real.exp (-ρ) ^ (m + 1).choose 2 := pow_le_pow_left₀ (sub_nonneg.2 h1) (Real.one_sub_le_exp_neg ρ) _
    _ = (Real.exp (4 / (m - 1)))⁻¹ := by rw [← Real.exp_nat_mul, mul_neg, mul_comm, hρ, Real.exp_neg]
    _ ≤ (4 / (m - 1) + 1 : ℝ)⁻¹ := inv_anti₀ (by positivity) (Real.add_one_le_exp _)
    _ = _ := by
      rw [div_add_one pos.ne', inv_div, show (4 + (m - 1) : ℝ) = m + 3 by ring]
      push_cast
      field_simp
      ring
  have base : 0 ≤ (1 + (1 - ρ) ^ (m + 1).choose 2) / 2 := by have := pow_nonneg (sub_nonneg.2 h1) ((m + 1).choose 2); linarith
  have small : (1 + (1 - ρ) ^ (m + 1).choose 2) / 2 ≤ 1 - 2 / (m + 3 : ℕ) := by
    linarith [show (4 : ℝ) / (m + 3 : ℕ) = 2 * (2 / (m + 3 : ℕ)) by ring]
  calc _ ≤ _ := ex_inv_two_pow_le h0 h1 (by omega) hB
    _ ≤ _ := pow_le_pow_of_le_one base (small.trans (sub_le_self _ (by positivity))) (show m + 3 ≤ _ by omega)
    _ ≤ _ := pow_le_pow_left₀ base small _
    _ ≤ Real.exp (-2) := Real.one_sub_div_pow_le_exp_neg (by push_cast; linarith)
    _ ≤ 1 / 7 := by
      rw [Real.exp_neg, one_div, show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      exact inv_anti₀ (by norm_num) (by nlinarith [Real.exp_one_gt_d9])

end LongSecrets
