import ShamirLeakage.Inverse.Statement
import ShamirLeakage.Relations.Term

/-!
# The expansion when there is only one relation (Section 14.1, Step 4)

Write each function as its projection onto the relation's phase plus a remainder, and multiply out. The term with no
remainder is the relation's term. A term with a few remainders vanishes, by independence. A term with many is
negligible, since otherwise the inverse statement would find a second relation.
-/

noncomputable section

namespace ShamirLeakage.Expansion

open Finset Polynomial

variable {p : ℕ} [Fact p.Prime] {I T : Finset (ZMod p)} {d k C : ℕ} {δ η L : ℝ} {φ : ZMod p → ZMod p → ℂ}

/-- The average is linear in each party's function. -/
theorem productMean_add (a b : ZMod p → ZMod p → ℂ) :
    productMean I k (a + b) = ∑ T ∈ I.powerset, productMean I k fun z => if z ∈ T then a z else b z := by
  simp only [productMean_eq_mean, Pi.add_apply, prod_add, cex_sum]
  refine sum_congr rfl fun T hT => mean_congr fun f _ => ?_
  simp only [ite_apply, prod_ite, filter_mem_eq_inter, inter_eq_right.2 (mem_powerset.1 hT), sdiff_eq_filter]

/-- The parties whose functions have correlation less than `η` with their phases in `R`. -/
def misses (η : ℝ) (φ : ZMod p → ZMod p → ℂ) (R : Relation I d k) : Finset (ZMod p) :=
  {z ∈ I | ‖corr (φ z) (R.poly z)‖ < η}

/-- **Statement (14.2):** the inverse statement for functions with any bound `K`. -/
def ScaledInverse (I : Finset (ZMod p)) (d k : ℕ) (δ η : ℝ) : Prop :=
  ∀ K : ℝ, 0 < K → ∀ χ : ZMod p → ZMod p → ℂ, (∀ z x, ‖χ z x‖ ≤ K) → K ^ #I * δ ≤ ‖productMean I k χ‖ →
    ∃ R : Relation I d k, #(misses (K * η) χ R) ≤ k / 6

theorem scaledInverse (inverse : InverseHolds d C k) (config : IsConfiguration I d k) :
    ScaledInverse I d k (2⁻¹ ^ (C * k)) (2⁻¹ ^ (240 * C * (d + 1))) := by
  intro K pos χ bounded large
  have scale : ‖(K : ℂ)⁻¹‖ = K⁻¹ := by simp [pos.le]
  obtain ⟨R, few⟩ := inverse p I config (fun z x => (K : ℂ)⁻¹ * χ z x)
    (fun z x => by rw [norm_mul, scale, inv_mul_le_iff₀ pos, mul_one]; exact bounded z x) (by
      simp only [productMean_eq_mean, prod_mul_distrib, prod_const, cex_const_mul]
      rwa [norm_mul, norm_pow, scale, inv_pow K, le_inv_mul_iff₀ (by positivity), ← productMean_eq_mean])
  refine ⟨R, card_le_of_imp few fun z _ missed => ?_⟩
  simp only [corr_eq_mean, mul_assoc (K : ℂ)⁻¹, cex_const_mul]
  rwa [norm_mul, scale, inv_mul_lt_iff₀ pos, ← corr_eq_mean]

variable (R : Relation I d k)

/-- The paper's `χ^T`: remainders at the parties of `T`, and projections elsewhere. -/
def hybrid (φ : ZMod p → ZMod p → ℂ) (T : Finset (ZMod p)) (z : ZMod p) : ZMod p → ℂ :=
  if z ∈ T then φ z - R.project φ z else R.project φ z

theorem corr_sub (a b : ZMod p → ℂ) (P : (ZMod p)[X]) : corr (a - b) P = corr a P - corr b P := by
  simp only [corr_eq_mean, Pi.sub_apply, sub_mul, cex_sub]

/-- A term with a few remainders vanishes, by independence. -/
theorem productMean_hybrid_of_few (ne : T.Nonempty) (sub : T ⊆ I) (few : #T + 2 * (k / 100) ≤ k) :
    productMean I k (hybrid R φ T) = 0 := by
  obtain ⟨z, hz⟩ := ne
  rw [R.productMean_eq_term few fun z _ hz => ?_]
  · refine expect_eq_zero fun f _ => prod_eq_zero (sub hz) ?_
    simp only [hybrid, ite_eq_left hz, corr_sub, R.corr_project]
    split_ifs with root <;> simp [Relation.project, root]
  · ext x
    rw [Relation.project, hybrid, ite_eq_right hz, R.corr_project, Relation.project]
    split_ifs <;> rfl

variable (weyl : Equidistributed p d η) (hη : 0 < η) (hL : 1 ≤ L) (hφ : ∀ z x, ‖φ z x‖ ≤ L)
include weyl hη hL hφ

/-- What correlates with a hybrid correlates with the function itself, and a remainder does not correlate with the old
phase. -/
theorem correlates_of_hybrid {z : ZMod p} {P : (ZMod p)[X]} (phase : IsPhase d P)
    (large : 2 * L * η ≤ ‖corr (hybrid R φ T z) P‖) : η ≤ ‖corr (φ z) P‖ ∧ (z ∈ T → R.poly z ≠ P) := by
  have : η ≤ L * η := le_mul_of_one_le_left hη.le hL
  have cases : corr (R.project φ z) P = corr (φ z) P ∨ R.poly z ≠ P ∧ ‖corr (R.project φ z) P‖ ≤ L * η := by
    obtain rfl | ne := eq_or_ne (R.poly z) P
    · exact .inl (R.corr_project φ z)
    unfold Relation.project
    split_ifs
    · exact .inl rfl
    refine .inr ⟨ne, ?_⟩
    rw [corr_eq_mean]
    simp only [mul_assoc, cex_const_mul, norm_mul, ← corr_eq_mean]
    exact mul_le_mul (norm_corr_le (hφ z) _) (weyl.corr_le (R.isPhase z) phase ne) (norm_nonneg _) (by linarith)
  unfold hybrid at large
  split_ifs at large with mem <;> obtain same | ⟨ne, small⟩ := cases
  · rw [corr_sub, same, sub_self, norm_zero] at large
    linarith
  · rw [corr_sub] at large
    exact ⟨by linarith [large.trans (norm_sub_le _ _)], fun _ => ne⟩
  · exact ⟨by linarith [same ▸ large], fun h => (mem h).elim⟩
  · linarith

/-- If every relation that the functions correlate with is equivalent to `R`, then its term is nearly the average. -/
theorem norm_sub_term_le (inverse : ScaledInverse I d k δ η) (hδ : 0 ≤ δ)
    (only : ∀ R' : Relation I d k, #(misses η φ R') ≤ k / 6 → R.Equivalent R') :
    ‖productMean I k φ - R.term φ‖ ≤ (4 * L) ^ #I * δ := by
  have negligible (T) (hT : T ∈ I.powerset.erase ∅) : ‖productMean I k (hybrid R φ T)‖ ≤ (2 * L) ^ #I * δ := by
    rw [mem_erase, mem_powerset] at hT
    obtain few | many := le_or_gt (#T + 2 * (k / 100)) k
    · rw [productMean_hybrid_of_few R (nonempty_iff_ne_empty.2 hT.1) hT.2 few, norm_zero]
      positivity
    have bounded (z x) : ‖hybrid R φ T z x‖ ≤ 2 * L := by
      have : ‖R.project φ z x‖ ≤ L := by
        unfold Relation.project
        split_ifs <;> simp [hφ, norm_corr_le (hφ z)]
      unfold hybrid
      split_ifs
      exacts [(norm_sub_le _ _).trans (by linarith [hφ z x]), by linarith]
    refine le_of_not_gt fun large => ?_
    obtain ⟨R', few⟩ := inverse (2 * L) (by positivity) _ bounded large.le
    have hit (z) := correlates_of_hybrid (T := T) (z := z) R weyl hη hL hφ (R'.isPhase z)
    -- The new relation is equivalent to `R`, and yet the two differ on most of `T`.
    have same : R.Equivalent R' :=
      only R' <| card_le_of_imp few fun z _ => lt_imp_lt_of_le_imp_le fun le => (hit z le).1
    have : #{z ∈ I | z ∈ T} ≤ k / 6 + k / 50 :=
      card_le_of_imp_or few same fun z _ mem => (lt_or_ge _ _).imp_right fun le => (hit z le).2 mem
    rw [filter_mem_eq_inter, inter_eq_right.2 hT.2] at this
    omega
  have expand : productMean I k φ = R.term φ + ∑ T ∈ I.powerset.erase ∅, productMean I k (hybrid R φ T) := by
    have := productMean_add (I := I) (k := k) (φ - R.project φ) (R.project φ)
    rwa [sub_add_cancel, ← add_sum_erase _ _ (empty_mem_powerset I)] at this
  rw [expand, add_sub_cancel_left, show 4 * L = 2 * (2 * L) by ring, mul_pow, mul_assoc]
  refine (norm_sum_le_of_le _ negligible).trans ?_
  rw [sum_const, nsmul_eq_mul]
  gcongr
  exact_mod_cast card_erase_le.trans_eq (card_powerset I)

omit weyl in
/-- The term of a relation that the functions do not correlate with is negligible. -/
theorem norm_term_le_of_misses (le_one : η ≤ 1) (many : k / 6 < #(misses η φ R)) :
    ‖R.term φ‖ ≤ L ^ #I * η ^ (k / 7) := by
  have pos : 0 < L := by positivity
  set weak := {z ∈ I | R.modulus.eval z ≠ 0 ∧ ‖corr (φ z) (R.poly z)‖ < η}
  have : #(misses η φ R) ≤ #weak + k / 100 := card_le_of_imp_or (le_refl #weak) R.card_roots_le (by tauto)
  refine (R.norm_term_le φ).trans ?_
  rw [← div_le_iff₀' (by positivity), ← prod_const, ← prod_div_distrib]
  refine (prod_le_pow_of_small (T := weak) (fun z => div_nonneg ?_ pos.le) (fun z => (div_le_one pos).2 ?_)
    (filter_subset _ _) fun z hz => ?_).trans (pow_le_pow_of_le_one hη.le le_one (by omega))
  · split_ifs
    exacts [Law.ex_nonneg _ _ fun _ => norm_nonneg _, norm_nonneg _]
  · split_ifs
    exacts [Law.ex_le_const _ (hφ z), norm_corr_le (hφ z) _]
  · rw [ite_eq_right (mem_filter.1 hz).2.1]
    exact (div_le_self (norm_nonneg _) hL).trans (mem_filter.1 hz).2.2.le

/-- **Inequality (14.5).** The expansion holds for functions that correlate with at most one class of relations. -/
theorem expansion_of_unique (inverse : ScaledInverse I d k δ η) (le_one : η ≤ 1) (hδ : η ^ (k / 7) ≤ δ)
    {𝓡 : Finset (Relation I d k)} (distinct : ∀ R ∈ 𝓡, ∀ R' ∈ 𝓡, R.Equivalent R' → R = R')
    (complete : ∀ R : Relation I d k, #(misses η φ R) ≤ k / 6 → ∃ R' ∈ 𝓡, R.Equivalent R')
    (unique : ∀ R R' : Relation I d k, #(misses η φ R) ≤ k / 6 → #(misses η φ R') ≤ k / 6 → R.Equivalent R') :
    ‖productMean I k φ - ∑ R ∈ 𝓡, R.term φ‖ ≤ (#𝓡 + 1) * ((4 * L) ^ #I * δ) := by
  classical
  have nonneg : 0 ≤ δ := le_trans (by positivity) hδ
  have grow : L ^ #I * δ ≤ (4 * L) ^ #I * δ := by gcongr; linarith
  have others {𝓢} (sub : 𝓢 ⊆ 𝓡) (none : ∀ R ∈ 𝓢, k / 6 < #(misses η φ R)) :
      ‖∑ R ∈ 𝓢, R.term φ‖ ≤ #𝓡 * ((4 * L) ^ #I * δ) := by
    refine (norm_sum_le_of_le _ fun R hR => (norm_term_le_of_misses R hη hL hφ le_one (none R hR)).trans <|
      (mul_le_mul_of_nonneg_left hδ (by positivity)).trans grow).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_card sub)) (by positivity)
  by_cases! none : ∀ R : Relation I d k, k / 6 < #(misses η φ R)
  · -- With no relation, the average and all the terms are negligible.
    have : ‖productMean I k φ‖ ≤ L ^ #I * δ := le_of_not_gt fun large => by
      obtain ⟨R, few⟩ := inverse L (by positivity) φ hφ large.le
      exact (none R).not_ge <| card_le_of_imp few fun z _ missed => missed.trans_le (le_mul_of_one_le_left hη.le hL)
    linarith [norm_sub_le (productMean I k φ) (∑ R ∈ 𝓡, R.term φ), others subset_rfl fun R _ => none R]
  -- With one relation, its term is nearly the average, and the other terms are negligible.
  obtain ⟨R₀, few⟩ := none
  obtain ⟨R, mem, same⟩ := complete R₀ few
  have only (R') (h : #(misses η φ R') ≤ k / 6) : R.Equivalent R' := same.symm.trans (unique R₀ R' few h)
  rw [← add_sum_erase _ _ mem, ← sub_sub]
  refine (norm_sub_le _ _).trans ?_
  linarith [norm_sub_term_le R weyl hη hL hφ inverse nonneg only, others (erase_subset R 𝓡) fun R' hR' =>
    lt_of_not_ge fun few => ne_of_mem_erase hR' (distinct R mem R' (mem_of_mem_erase hR') (only R' few)).symm]

end ShamirLeakage.Expansion
