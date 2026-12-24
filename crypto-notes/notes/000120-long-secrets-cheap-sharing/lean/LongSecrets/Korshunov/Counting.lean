import LongSecrets.Korshunov.Correlation
import LongSecrets.Korshunov.Finner
/-!
# Counting up-sets level by level

Below the middle of the cube, a set has more upper neighbours than lower ones. So once the levels above `j` are fixed, the levels
below `j` add little to the `2 ^ |U|` ways of choosing from a family `U` of sets of size `j`. We prove this by induction on `j`, with
Finner's inequality in the role that Shearer's inequality has in Kahn's count of antichains.
-/
namespace LongSecrets
open Finset
variable {n j : ℕ} {𝔊 : Finset (Family n)}

/-- `𝔊` is a collection of up-sets that all have the same members of size more than `j`. -/
def FixedAbove (j : ℕ) (𝔊 : Finset (Family n)) : Prop := 𝔊 ⊆ upSets n ∧ ∀ Γ ∈ 𝔊, ∀ Δ ∈ 𝔊, ∀ A ∈ Γ, j < #A → A ∈ Δ

/-- The number of ways to fill in the levels up to `j` is at most `β` for each set of size `j` that is available. -/
def HasRate (n j : ℕ) (β : ℝ) : Prop :=
  ∀ 𝔊, FixedAbove j 𝔊 → ∀ U ⊆ level n j, (∀ Γ ∈ 𝔊, Γ ∩ level n j ⊆ U) → #𝔊 ≤ β ^ #U

/-- Suppose that the sets in `F` are forced at level `j + 1`, those in `U` are free, and the others are forbidden. A set `x` of
size `j` is available only if all its upper neighbours are chosen, and Finner's inequality treats these conditions one at a time. -/
theorem HasRate.card_pow_le {β : ℝ} (h : HasRate n j β) (hβ : 0 ≤ β) (h𝔊 : FixedAbove (j + 1) 𝔊) {F U : Family n}
    (hU : U ⊆ level n (j + 1)) (hFU : Disjoint F U) (between : ∀ Γ ∈ 𝔊, F ⊆ Γ ∧ Γ ∩ level n (j + 1) ⊆ F ∪ U) :
    (#𝔊 : ℝ) ^ (j + 1) ≤ ∏ x ∈ level n j, (2 ^ #(above x ∩ U) + if above x ⊆ F ∪ U then β ^ (j + 1) else 0) := by
  let f (x : Finset (Fin n)) (S : Family n) : ℝ := if above x ⊆ F ∪ S then β ^ (j + 1) else 1
  have hf (x S) : 0 ≤ f x S := by simp only [f]; split_ifs <;> positivity
  have top {Γ A} (hΓ : Γ ∈ 𝔊) (hA : A ∈ Γ) (size : #A = j + 1) : A ∈ F ∪ Γ ∩ U := by
    simpa [hA] using (between Γ hΓ).2 (mem_inter.2 ⟨hA, mem_level.2 size⟩)
  -- Fix the choice `S` of free sets, and count the ways to fill in the lower levels.
  have fibre (S : Family n) : #{Γ ∈ 𝔊 | Γ ∩ U = S} ≤ ∏ x ∈ level n j, f x (above x ∩ S) ^ ((j + 1 : ℕ) : ℝ)⁻¹ := by
    refine (h _ ⟨(filter_subset _ _).trans h𝔊.1, fun Γ hΓ Δ hΔ A hA size => ?_⟩ {x ∈ level n j | above x ⊆ F ∪ S}
      (filter_subset _ _) fun Γ hΓ x hx => ?_).trans_eq ?_
    · rw [mem_filter] at hΓ hΔ
      rcases (Nat.succ_le_of_lt size).eq_or_lt with size | size
      · have := top hΓ.1 hA size.symm
        rw [hΓ.2, ← hΔ.2] at this
        exact union_subset (between Δ hΔ.1).1 inter_subset_left this
      · exact h𝔊.2 Γ hΓ.1 Δ hΔ.1 A hA size
    · rw [mem_filter] at hΓ
      obtain ⟨hΓ, rfl⟩ := hΓ
      rw [mem_inter] at hx
      refine mem_filter.2 ⟨hx.2, fun y hy => ?_⟩
      rw [mem_above, mem_level.1 hx.2] at hy
      exact top hΓ (mem_upSets.1 (h𝔊.1 hΓ) hy.1 hx.1) hy.2
    · rw [← prod_const, prod_filter]
      refine prod_congr rfl fun x _ => ?_
      have : above x ⊆ F ∪ above x ∩ S ↔ above x ⊆ F ∪ S := by simp +contextual [subset_iff]
      simp only [f, this]
      split_ifs
      exacts [(Real.pow_rpow_inv_natCast hβ j.succ_ne_zero).symm, (Real.one_rpow _).symm]
  -- Around one set `x`, only one choice makes `x` available.
  have around (x) : ∑ S ∈ (above x ∩ U).powerset, f x S ≤ 2 ^ #(above x ∩ U) + if above x ⊆ F ∪ U then β ^ (j + 1) else 0 := by
    refine (sum_le_sum (g := fun S => 1 + if S = above x ∩ U then if above x ⊆ F ∪ U then β ^ (j + 1) else 0 else 0)
      fun S hS => ?_).trans_eq (by simp [sum_add_distrib, -powerset_inter])
    rw [mem_powerset] at hS
    by_cases all : above x ⊆ F ∪ S
    · rw [ite_eq_left (hS.antisymm fun y hy => (mem_union.1 (all (mem_inter.1 hy).1)).resolve_left
        (disjoint_right.1 hFU (mem_inter.1 hy).2)), ite_eq_left (all.trans (union_subset_union_right (hS.trans inter_subset_right)))]
      simp [f, all]
    · simp only [f, ite_eq_right all, le_add_iff_nonneg_right]
      split_ifs <;> positivity
  calc (#𝔊 : ℝ) ^ (j + 1)
      ≤ (∏ x ∈ level n j, (∑ S ∈ (above x ∩ U).powerset, f x S) ^ ((j + 1 : ℕ) : ℝ)⁻¹) ^ (j + 1) := by
        refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _
        rw [card_eq_sum_card_fiberwise (f := (· ∩ U)) (t := U.powerset) fun Γ _ => mem_powerset.2 inter_subset_right, Nat.cast_sum]
        exact (sum_le_sum fun S _ => fibre S).trans (finner_sum j.succ_ne_zero _ above U (fun y hy => card_below (hU hy)) f hf)
    _ = ∏ x ∈ level n j, ∑ S ∈ (above x ∩ U).powerset, f x S := by
        rw [← prod_pow]
        exact prod_congr rfl fun x _ => Real.rpow_inv_natCast_pow (sum_nonneg fun S _ => hf x S) j.succ_ne_zero
    _ ≤ _ := prod_le_prod₀ (fun x _ => sum_nonneg fun S _ => hf x S) fun x _ => around x

/-- The rate of a level below the middle is barely more than `2`. -/
noncomputable def rate (j : ℕ) : ℝ := 2 * (8 / 7) ^ ((j + 1 : ℕ) : ℝ)⁻¹

theorem two_le_rate (j : ℕ) : 2 ≤ rate j :=
  le_mul_of_one_le_right zero_le_two (Real.one_le_rpow (by norm_num) (by positivity))

theorem rate_nonneg (j : ℕ) : 0 ≤ rate j := zero_le_two.trans (two_le_rate j)

theorem rate_pow (j : ℕ) : rate j ^ (j + 1) = 2 ^ (j + 1) * (8 / 7) := by
  rw [rate, mul_pow, Real.rpow_inv_natCast_pow (by norm_num) j.succ_ne_zero]

theorem hasRate (hj : 2 * j + 2 ≤ n) : HasRate n j (rate j) := by
  induction j with
  | zero =>
    intro 𝔊 h𝔊 U _ within
    refine le_trans ?_ (pow_le_pow_left₀ zero_le_two (two_le_rate 0) _)
    have sub {Γ Δ} (hΓ : Γ ∈ 𝔊) (hΔ : Δ ∈ 𝔊) (e : Γ ∩ level n 0 = Δ ∩ level n 0) : Γ ⊆ Δ := fun A hA =>
      (Nat.eq_zero_or_pos #A).elim (fun h => (mem_inter.1 (e ▸ mem_inter.2 ⟨hA, mem_level.2 h⟩)).1) (h𝔊.2 Γ hΓ Δ hΔ A hA)
    exact_mod_cast (card_le_card_of_injOn (· ∩ level n 0) (fun Γ hΓ => mem_powerset.2 (within Γ hΓ))
      fun Γ hΓ Δ hΔ e => (sub hΓ hΔ e).antisymm (sub hΔ hΓ e.symm)).trans_eq (card_powerset U)
  | succ j ih =>
    intro 𝔊 h𝔊 U hU within
    refine le_of_pow_le_pow_left₀ j.succ_ne_zero (pow_nonneg (rate_nonneg _) _) <|
      ((ih (by omega)).card_pow_le (rate_nonneg j) h𝔊 hU (disjoint_empty_left U) (by simpa using within)).trans ?_
    rw [← pow_mul, ← sum_card_above_inter hU, ← prod_pow_eq_pow_sum, rate_pow, empty_union]
    refine prod_le_prod₀ (fun x _ => add_nonneg (pow_nonneg zero_le_two _) (by split_ifs <;> positivity)) fun x hx => ?_
    split_ifs with all
    · obtain ⟨e, he⟩ : ∃ e, n - j = j + 1 + 1 + (2 + e) := ⟨n - j - (j + 4), by omega⟩
      rw [inter_eq_left.2 all, card_above, mem_level.1 hx, he, pow_add (rate _), rate_pow]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_two (two_le_rate _) _) (by positivity))
      have : (2 : ℝ) ^ j ≤ 2 ^ j * 2 ^ e := le_mul_of_one_le_right (by positivity) (one_le_pow₀ one_le_two)
      simp only [pow_add]
      linarith
    · exact (add_zero _).trans_le (pow_le_pow_left₀ zero_le_two (two_le_rate _) _)

/-- A family of sets of size at most `j` that contains all the supersets of size at most `j` of its members. -/
def MonotoneUpTo (j : ℕ) (Φ : Family n) : Prop := ∀ A ∈ Φ, #A ≤ j ∧ ∀ B, A ⊆ B → #B ≤ j → B ∈ Φ

open scoped Classical in
/-- The paper's `Z_j(U)`: the number of families that are monotone up to size `j` and have all their sets of size `j` in `U`. -/
noncomputable def countUpTo (j : ℕ) (U : Family n) : ℕ := #{Φ : Family n | MonotoneUpTo j Φ ∧ Φ ∩ level n j ⊆ U}

/-- **Lemma 9.4.** Adding all the larger sets turns such a family into an up-set. -/
theorem countUpTo_le (hj : j + 1 ≤ n / 2) {U : Family n} (hU : U ⊆ level n j) : countUpTo j U ≤ rate j ^ #U := by
  classical
  rw [countUpTo, ← card_image_of_injOn (f := (· ∪ larger n j)) fun Φ hΦ Ψ hΨ e => ?_]
  · refine hasRate (by omega) _ ⟨fun Γ hΓ => ?_, fun _ _ Δ hΔ A _ size => ?_⟩ U hU fun Γ hΓ A hA => ?_
    · obtain ⟨Φ, hΦ, rfl⟩ := mem_image.1 hΓ
      refine mem_upSets.2 fun A B hAB hA => ?_
      have := card_le_card hAB
      have := (mem_filter.1 hΦ).2.1 A
      simp only [mem_coe, mem_union, mem_larger] at hA ⊢
      grind
    · obtain ⟨Φ, -, rfl⟩ := mem_image.1 hΔ
      exact mem_union_right _ (mem_larger.2 size)
    · obtain ⟨Φ, hΦ, rfl⟩ := mem_image.1 hΓ
      refine (mem_filter.1 hΦ).2.2 ?_
      simp only [mem_inter, mem_union, mem_larger, mem_level] at hA ⊢
      grind
  · ext A
    have := (mem_filter.1 hΦ).2.1 A
    have := (mem_filter.1 hΨ).2.1 A
    have := Finset.ext_iff.1 e A
    simp only [mem_union, mem_larger] at this
    grind

/-- The sets of size `h` that contain a member of `𝒜`. -/
def forced (h : ℕ) (𝒜 : Family n) : Family n := {y ∈ level n h | ∃ A ∈ 𝒜, A ⊆ y}

/-- With `c` forced neighbours and `u` free ones, the local factor is at most `2 ^ (-c) + 4/7` of `2 ^ (c + u)`. -/
private theorem local_factor_le {c u : ℕ} (h : j + 2 ≤ c + u) : 2 ^ u + rate j ^ (j + 1) ≤ 2 ^ (c + u) * ((2 ^ c)⁻¹ + 4 / 7) := by
  have lower : (2 : ℝ) ^ (j + 1) * 2 ≤ 2 ^ (c + u) := by rw [← pow_succ]; exact pow_le_pow_right₀ one_le_two h
  have free : (2 : ℝ) ^ (c + u) * (2 ^ c)⁻¹ = 2 ^ u := by rw [pow_add, mul_right_comm, mul_inv_cancel₀ (by positivity), one_mul]
  rw [rate_pow, mul_add, free]
  linarith

/-- **Lemma 9.5, the upper bound** on the number of up-sets that contain `𝒜` and all the sets of size more than `h`. -/
theorem card_containing_le {h : ℕ} (pos : 1 ≤ h) (hn : h ≤ n / 2) (𝒜 : Family n) :
    (#(containing (𝒜 ∪ larger n h)) : ℝ) ≤
      2 ^ n.choose h * ∏ B ∈ level n (h - 1), ((2 ^ #(above B ∩ forced h 𝒜))⁻¹ + 4 / 7 : ℝ) ^ (h : ℝ)⁻¹ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' pos
  set F := forced (j + 1) 𝒜
  have hβ := pow_nonneg (rate_nonneg j) (j + 1)
  have fixed : FixedAbove (j + 1) (containing (𝒜 ∪ larger n (j + 1))) :=
    ⟨filter_subset _ _, fun _ _ Δ hΔ B _ hB => (mem_filter.1 hΔ).2 (mem_union_right _ (mem_larger.2 hB))⟩
  refine le_of_pow_le_pow_left₀ j.succ_ne_zero (by positivity) (((hasRate (by omega)).card_pow_le (rate_nonneg j) fixed
    (F := F) (U := level n (j + 1) \ F) sdiff_subset disjoint_sdiff fun Γ hΓ => ⟨fun y hy => ?_, ?_⟩).trans ?_)
  · obtain ⟨A, hA, hAy⟩ := (mem_filter.1 hy).2
    exact mem_upSets.1 (mem_filter.1 hΓ).1 hAy ((mem_filter.1 hΓ).2 (mem_union_left _ hA))
  · rw [union_sdiff_self_eq_union]
    exact inter_subset_right.trans subset_union_right
  calc _ ≤ ∏ B ∈ level n j, 2 ^ #(above B ∩ level n (j + 1)) * ((2 ^ #(above B ∩ F))⁻¹ + 4 / 7 : ℝ) := by
        refine prod_le_prod₀ (fun x _ => add_nonneg (pow_nonneg zero_le_two _) (by split_ifs <;> simp [hβ])) fun x hx => ?_
        rw [mem_level] at hx
        have sub : above x ⊆ level n (j + 1) := fun y hy => by rw [mem_level, (mem_above.1 hy).2, hx]
        rw [← inter_sdiff_assoc, inter_eq_left.2 sub, ← card_inter_add_card_sdiff (above x) F]
        exact le_trans (by split_ifs <;> simp [hβ])
          (local_factor_le (j := j) (by rw [card_inter_add_card_sdiff, card_above]; omega))
    _ = _ := by
        rw [prod_mul_distrib, prod_pow_eq_pow_sum, sum_card_above_inter Subset.rfl, card_level, pow_mul, mul_pow, ← prod_pow]
        exact congrArg _ (prod_congr rfl fun x _ => (Real.rpow_inv_natCast_pow (by positivity) j.succ_ne_zero).symm)

end LongSecrets
