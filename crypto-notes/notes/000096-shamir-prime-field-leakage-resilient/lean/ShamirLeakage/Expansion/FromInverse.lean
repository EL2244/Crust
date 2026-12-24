import ShamirLeakage.Expansion.Separate
import ShamirLeakage.Relations.Large

/-!
# From the inverse statement to the expansion (Proposition 14.2)

Split every function in two, so that each choice of parts correlates with at most one relation. The expansion holds for
each choice, and both of its sides are linear in each function, so we can sum over the choices.
-/

noncomputable section

namespace ShamirLeakage.Expansion

open Finset Polynomial

variable {p : ℕ} [Fact p.Prime] {I : Finset (ZMod p)} {d k ℓ : ℕ} {δ η L : ℝ} {ψ : ZMod p → ZMod p → ℂ}

/-- **Lemma 11.12(c).** A term is linear in each party's function. -/
theorem term_add (R : Relation I d k) (a b : ZMod p → ZMod p → ℂ) :
    R.term (a + b) = ∑ T ∈ I.powerset, R.term fun z => if z ∈ T then a z else b z := by
  have linear : R.project (a + b) = R.project a + R.project b := by
    ext z x
    simp only [Relation.project, Pi.add_apply, corr_eq_mean, add_mul, cex_add]
    split_ifs <;> rfl
  simp only [R.term_eq_productMean, linear, productMean_add]
  refine sum_congr rfl fun T _ => productMean_congr fun z _ => _root_.funext fun x => ?_
  by_cases mem : z ∈ T <;> simp only [Relation.project, mem, ite_true, ite_false]

/-- **Steps 2 to 5.** The expansion over the relations that take almost all their phases from the functions' lists. -/
theorem expansion_over_lists (inverse : ScaledInverse I d k δ η) (weyl : Equidistributed p d (η ^ 3 / 16)) (hη : 0 < η)
    (le_one : η ≤ 1) (hδ : η ^ (k / 7) ≤ δ) (hL : 1 ≤ L) (tail : 6400 * Real.exp (-(L ^ 2 / 16)) ≤ η ^ 3)
    (large : 1600 ^ 3 ≤ k) (hψ : ∀ z x, ‖ψ z x‖ ≤ 1) {𝓡 : Finset (Relation I d k)} (card : #𝓡 ≤ few k)
    (all : IsTransversal Relation.Equivalent (fun R => #{z ∈ I | R.poly z ∉ largeSpectrum d (η / 2) (ψ z)} ≤ k / 6) 𝓡) :
    ‖productMean I k ψ - ∑ R ∈ 𝓡, R.term ψ‖ ≤ (#𝓡 + 1) * (8 * L) ^ #I * δ := by
  -- Split each function in two at random, and fix splits that confuse no two of the relations.
  choose μ split apart using fun z => exists_random_split weyl hη le_one hL tail (hψ z)
  obtain ⟨parts, mem, separate⟩ := exists_separating apart large card
  have split (z) := split z _ (mem z)
  -- A choice `σ` of parts leaves at most one relation, so the expansion holds for it.
  have each (σ : ZMod p → Bool) :
      ‖productMean I k (fun z => parts z (σ z)) - ∑ R ∈ 𝓡, R.term fun z => parts z (σ z)‖ ≤
        (#𝓡 + 1) * ((4 * L) ^ #I * δ) := by
    have complete (R : Relation I d k) (few : #(misses η (fun z => parts z (σ z)) R) ≤ k / 6) :
        ∃ R' ∈ 𝓡, R.Equivalent R' :=
      all.complete R <| card_le_of_imp few fun z _ unlisted =>
        lt_of_not_ge fun le => unlisted ((split z).listed _ (mem_largeSpectrum.2 ⟨R.isPhase z, le⟩))
    refine expansion_of_unique (weyl.mono (by linarith [pow_le_of_le_one hη.le le_one three_ne_zero])) hη hL
      (fun z => (split z).bounded _) inverse le_one hδ all.distinct complete fun R R' few few' => ?_
    obtain ⟨S, hS, same⟩ := complete R few
    obtain ⟨S', hS', same'⟩ := complete R' few'
    exact (same.trans <| separate S hS S' hS'
      ⟨σ, card_misses_le_of_equivalent same few, card_misses_le_of_equivalent same' few'⟩).trans same'.symm
  -- Sum over the choices.
  have sum : ψ = (parts · true) + (parts · false) := funext₂ fun z x => ((split z).add x).symm
  rw [sum, productMean_add, sum_congr (s₁ := 𝓡) rfl fun R _ => term_add R _ _, sum_comm, ← sum_sub_distrib]
  refine (norm_sum_le_of_le _ (n := fun _ => (#𝓡 + 1) * ((4 * L) ^ #I * δ)) fun T _ => ?_).trans_eq ?_
  · simpa only [apply_ite (parts _)] using each fun z => if z ∈ T then true else false
  · rw [sum_const, card_powerset, nsmul_eq_mul, show 8 * L = 2 * (4 * L) by ring, mul_pow 2]
    push_cast
    ring

/-- Two lists of the large relations give nearly the same sum. -/
theorem norm_sum_sub_sum_le {C : ℝ} {𝓡 𝓢 : Finset (Relation I d k)} (first : ListsLarge 𝓡 C ψ)
    (second : ListsLarge 𝓢 C ψ) : ‖∑ R ∈ 𝓡, R.term ψ - ∑ R ∈ 𝓢, R.term ψ‖ ≤ (#𝓡 + #𝓢) * 2 ^ (-((C + 1) * k)) := by
  classical
  have small (𝓣 : Finset (Relation I d k)) : ‖∑ R ∈ 𝓣 with ¬R.IsLarge C ψ, R.term ψ‖ ≤ #𝓣 * 2 ^ (-((C + 1) * k)) := by
    refine (norm_sum_le_of_le _ (n := fun _ => 2 ^ (-((C + 1) * k)))
      fun R hR => le_of_not_ge (mem_filter.1 hR).2).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_filter_le _ _)) (by positivity)
  have large {R R' : Relation I d k} (same : R.Equivalent R') (h : R.IsLarge C ψ) : R'.IsLarge C ψ := by
    rwa [Relation.IsLarge, ← same.term_eq]
  choose! partner mem same using second.complete
  have matched : ∑ R ∈ 𝓡 with R.IsLarge C ψ, R.term ψ = ∑ R ∈ 𝓢 with R.IsLarge C ψ, R.term ψ := by
    refine sum_bij (fun R _ => partner R) ?_ ?_ ?_ ?_ <;> simp only [mem_filter]
    · exact fun R hR => ⟨mem R hR.2, large (same R hR.2) hR.2⟩
    · exact fun R hR R' hR' eq => first.distinct R hR.1 R' hR'.1 ((eq ▸ same R hR.2).trans (same R' hR'.2).symm)
    · intro S hS
      obtain ⟨R, hR, near⟩ := first.complete S hS.2
      have h := large near hS.2
      exact ⟨R, ⟨hR, h⟩, (second.distinct S hS.1 _ (mem R h) (near.trans (same R h))).symm⟩
    · exact fun R hR => (same R hR.2).term_eq ψ
  rw [← sum_filter_add_sum_filter_not 𝓡 (·.IsLarge C ψ), ← sum_filter_add_sum_filter_not 𝓢 (·.IsLarge C ψ), matched,
    add_sub_add_left_eq_sub, add_mul (#𝓡 : ℝ)]
  exact (norm_sub_le _ _).trans (add_le_add (small 𝓡) (small 𝓢))

/-- So it is enough to prove the expansion, with a smaller error, for one short list. -/
theorem expansionHolds_of_one_list {C : ℝ} (large : 512 ≤ k)
    (h : ∀ (p : ℕ) [Fact p.Prime] (I : Finset (ZMod p)), IsConfiguration I d k → ∀ ψ, (∀ z x, ‖ψ z x‖ ≤ 1) →
      ∃ 𝓡 : Finset (Relation I d k), #𝓡 ≤ few k ∧ ListsLarge 𝓡 C ψ ∧
        ‖productMean I k ψ - ∑ R ∈ 𝓡, R.term ψ‖ ≤ 2 ^ (-((C + 1) * k))) : ExpansionHolds d C k := by
  intro p _ I config ψ hψ 𝓢 size second
  obtain ⟨𝓡, card, first, error⟩ := h p I config ψ hψ
  have square : ((2 : ℝ) ^ (k / 2 : ℝ)) ^ 2 = 2 ^ k := by rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; simp
  have room : (1 + (#𝓡 + #𝓢) : ℝ) ≤ 2 ^ k := by
    nlinarith [few_sq_add_lt large, one_le_few k, sq_nonneg (few k - 1), sq_nonneg ((2 : ℝ) ^ (k / 2 : ℝ) - 2)]
  calc _ ≤ (1 + (#𝓡 + #𝓢)) * (2 : ℝ) ^ (-((C + 1) * k)) := by
        rw [one_add_mul]
        exact (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add error (norm_sum_sub_sum_le first second))
    _ ≤ 2 ^ k * 2 ^ (-((C + 1) * k)) := by gcongr
    _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_add two_pos]; congr 1; ring

/-- Truncation at height `2 ^ m` changes little, for correlations down to about `2 ^ (-4 ^ m / 48)`. -/
theorem tail_le {m A : ℕ} (h : 16 * (13 + A * 3) ≤ (2 ^ m) ^ 2) :
    6400 * Real.exp (-(((2 : ℝ) ^ m) ^ 2 / 16)) ≤ ((2⁻¹ : ℝ) ^ A) ^ 3 := by
  have half : Real.exp (-1) ≤ 2⁻¹ := one_div (2 : ℝ) ▸ Real.exp_neg_one_lt_half.le
  rw [← pow_mul _ A]
  refine le_trans (mul_le_mul (by norm_num) (le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le half _))
    (Real.exp_pos _).le (by positivity)) (two_pow_mul_half_pow_le (a := 13) le_rfl)
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  have h : (16 * (13 + A * 3) : ℝ) ≤ (2 ^ m) ^ 2 := by exact_mod_cast h
  push_cast
  linarith

/-- The parts of the functions are bounded by `2 ^ height d C`. -/
def height (d C : ℕ) : ℕ := C / (d + 1) + (2 * d + 15)

/-- The paper's `C₂`. It is `2 C + O(d²)`: the induction can afford to lose only a constant factor in `C`. -/
def inverseParameter (d C : ℕ) : ℕ := 2 * (d + 1) * height d C

theorem inverseParameter_le (d C : ℕ) : inverseParameter d C ≤ 2 * C + 2 * (d + 1) * (2 * d + 15) := by
  unfold inverseParameter height
  linarith [Nat.mul_div_le C (d + 1)]

theorem height_spec (d C : ℕ) : C + 2 + (3 + height d C) * (d + 1) ≤ inverseParameter d C ∧
    16 * (13 + 240 * inverseParameter d C * (d + 1) * 3) ≤ (2 ^ height d C) ^ 2 := by
  constructor
  · unfold inverseParameter height
    linarith [Nat.lt_mul_div_succ C (show 0 < d + 1 by omega), (d * d).zero_le, d.zero_le]
  have pos : 0 < (d + 1) ^ 2 * height d C := by unfold height; positivity
  have big : (d + 1) ^ 2 * 2 ^ 15 ≤ 2 ^ height d C :=
    calc _ ≤ (2 ^ d) ^ 2 * 2 ^ 15 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left Nat.lt_two_pow_self 2)
      _ ≤ _ := by rw [← pow_mul', ← pow_add]; exact Nat.pow_le_pow_right two_pos (Nat.le_add_left _ _)
  unfold inverseParameter
  linarith [Nat.mul_le_mul big (Nat.lt_two_pow_self (n := height d C)).le]

/-- **Proposition 14.2.** The inverse statement, for a somewhat larger `C`, gives the expansion. -/
theorem expansion_of_inverse : ForLargeK fun d C k =>
    InverseHolds d (inverseParameter d C) k → ∀ C' : ℝ, C' ≤ C → ExpansionHolds d C' k := by
  have moderate : Moderate inverseParameter := .of_le inverseParameter_le (by size_class)
  for_large_k [lists_give_few fun d C => 2 * 4 ^ (240 * inverseParameter d C * (d + 1) + 1) + (d + 1),
    .le fun d C => d * (2 * 4 ^ (240 * inverseParameter d C * (d + 1) + 1)) ^ 2 ^ d,
    .le fun d C => d * (16 * (2 ^ (240 * inverseParameter d C * (d + 1))) ^ 3) ^ 2 ^ d, .le fun _ _ => 1600 ^ 3]
  intro d C k ⟨count, large₁, large₂, hk⟩ inverse C' hC'
  refine expansionHolds_of_one_list (by omega) fun p _ I config ψ hψ => ?_
  obtain ⟨room, tall⟩ := height_spec d C
  have inverse := scaledInverse inverse config
  have hA : 240 * inverseParameter d C ≤ 240 * inverseParameter d C * (d + 1) := Nat.le_mul_of_pos_right _ d.succ_pos
  generalize 240 * inverseParameter d C * (d + 1) = A at *
  -- By list recovery few relations take their phases from the functions' lists, and the large ones are among them.
  obtain ⟨𝓡, all, card⟩ := (count p I config).relations (d := d) (Nat.le_add_left _ _) _
    (fun z => Nat.le_add_right_of_le (card_largeSpectrum_le (large₁.trans_lt config.lt_prime) (hψ z)))
    (fun R => #{z ∈ I | R.poly z ∉ largeSpectrum d (2⁻¹ ^ (A + 1)) (ψ z)} ≤ k / 6) fun R h => h.trans (by omega)
  refine ⟨𝓡, card, ⟨all.distinct, fun R large => all.complete R (large.card_unlisted_le hC' (by omega) hψ)⟩, ?_⟩
  -- The expansion holds over those relations, with an error that is small enough.
  have weyl : Equidistributed p d ((2⁻¹ ^ A) ^ 3 / 16) :=
    (equidistributed (by positivity) (large₂.trans_lt config.lt_prime)).mono (by simp [div_eq_mul_inv])
  have weak : ((2⁻¹ : ℝ) ^ A) ^ (k / 7) ≤ 2⁻¹ ^ (inverseParameter d C * k) := by
    rw [← pow_mul, half_pow_le_iff]
    linarith [Nat.mul_le_mul_right (k / 7) hA,
      Nat.mul_le_mul_left (inverseParameter d C) (by omega : k ≤ 240 * (k / 7))]
  calc _ ≤ (#𝓡 + 1) * (8 * 2 ^ height d C) ^ #I * (2⁻¹ : ℝ) ^ (inverseParameter d C * k) :=
        expansion_over_lists inverse weyl (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) weak
          (one_le_pow₀ one_le_two) (tail_le tall) hk hψ card all
    _ ≤ 2 ^ (k + (3 + height d C) * #I) * 2⁻¹ ^ (inverseParameter d C * k) := by
        rw [pow_add, pow_mul 2, pow_add]
        gcongr
        · linarith [few_add_lt (k := k) (by omega)]
        · norm_num
    _ ≤ 2⁻¹ ^ ((C + 1) * k) := two_pow_mul_half_pow_le <| by
        linarith [Nat.mul_le_mul_right k room, Nat.mul_le_mul_left (3 + height d C) config.card_le_mul]
    _ ≤ _ := half_pow_le_rpow hC' k

end ShamirLeakage.Expansion
