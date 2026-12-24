import Shared.Probability.Concentration.Moments
import ShamirLeakage.Inverse.Pair
import ShamirLeakage.Relations.Few

/-!
# There are few pairs, and different pairs rarely give the same relation (Lemma 16.4)
-/

noncomputable section

namespace ShamirLeakage.Inverse

open Finset Polynomial

variable {p : ℕ} [Fact p.Prime] {I : Finset (ZMod p)} {Z h : (ZMod p)[X]} {d k ℓ : ℕ} {P P' : Pair I Z d k (k / 200)}

/-- Almost all the entries of the pair come from the lists `𝓛`. -/
def Pair.IsListed (𝓛 : ZMod p → Finset ((ZMod p)[X] × (ZMod p)[X])) (P : Pair I Z d k (k / 200)) : Prop :=
  #{z ∈ I | (P.R z, P.S z) ∉ 𝓛 z} ≤ k / 4

/-- The two pairs are not far apart. -/
def Pair.Equivalent (P P' : Pair I Z d k (k / 200)) : Prop := #{z ∈ I | ¬(P.R z = P'.R z ∧ P.S z = P'.S z)} ≤ k / 2

/-- The coefficient vectors of a pair, with those of `R` scaled so that all are nearly dual. -/
def Pair.vector (P : Pair I Z d k (k / 200)) : Bool × ℕ → ZMod p → ZMod p
  | (true, j) => fun z => (P.R z).coeff j * Z.eval z
  | (false, j) => fun z => (P.S z).coeff j

namespace Setting

variable (setting : Setting I Z d k)
include setting

theorem nearlyDual_vector (P : Pair I Z d k (k / 200)) (i : Bool × ℕ) : NearlyDual I k (P.vector i) P.modulus := by
  refine ⟨P.modulus_ne_zero, P.modulus_le.trans (by omega), ?_⟩
  match i with
  | (false, 0) => exact Orthogonal.zero.congr fun z _ _ => (P.isPhase_S z).2
  | (false, j + 1) => exact (P.orthogonal_S _).mono dvd_rfl (by rw [add_mul]; omega)
  | (true, 0) => exact Orthogonal.zero.congr fun z _ _ => by simp [Pair.vector, (P.isPhase_R z).2]
  | (true, 1) => exact Orthogonal.zero.congr fun z _ _ => by simp [Pair.vector, P.no_linear_term]
  | (true, j + 2) => exact (P.orthogonal_R _).mul_eval dvd_rfl (by rw [add_mul, setting.natDegree_eq]; omega)

/-- **Lemma 16.4(a).** The pairs with entries from short lists fall into few classes. -/
theorem few_pairs (count : ListsGiveFew I k ℓ) (hd : 2 * (d + 2) ≤ ℓ) {𝓛 : ZMod p → Finset ((ZMod p)[X] × (ZMod p)[X])}
    (short : ∀ z, #(𝓛 z) ≤ ℓ) :
    ∃ 𝓕 : Finset (Pair I Z d k (k / 200)), IsTransversal Pair.Equivalent (Pair.IsListed 𝓛) 𝓕 ∧ #𝓕 ≤ few k := by
  refine exists_transversal (by simp [Pair.Equivalent]) (fun _ _ h => by simpa only [Pair.Equivalent, eq_comm] using h)
    fun 𝓕 listed distinct => count _ _ 𝓕 (univ ×ˢ range (d + 2)) Pair.vector
      (fun i z => (𝓛 z).image fun RS => if i.1 then RS.1.coeff i.2 * Z.eval z else RS.2.coeff i.2) (by simpa)
      (fun _ _ z => card_image_le.trans (short z)) (fun P hP i _ => ⟨⟨_, setting.nearlyDual_vector P i⟩, ?_⟩)
      fun P hP P' hP' near => distinct P hP P' hP' ?_
  · exact card_le_of_imp (listed P hP) fun z _ =>
      mt fun mem => mem_image.2 ⟨_, mem, by obtain ⟨_ | _, j⟩ := i <;> rfl⟩
  refine (card_le_of_roots (k := k) P.modulus_ne_zero P'.modulus_ne_zero (P.modulus_le.trans (by omega))
    (P'.modulus_le.trans (by omega)) fun z hz hq hq' => ?_).trans (by omega)
  have same (b : Bool) (j : ℕ) (hj : j ≤ d + 1) : P.vector (b, j) z = P'.vector (b, j) z := by
    have := near (b, j) (mem_product.2 ⟨mem_univ b, mem_range.2 (by omega)⟩)
    exact (setting.nearlyDual_vector P _).eq_of_not_far (setting.nearlyDual_vector P' _) (by omega) hz hq hq'
  exact not_not.2 ⟨(ext_iff_natDegree_le (P.isPhase_R z).1 (P'.isPhase_R z).1).2 fun j hj =>
      mul_right_cancel₀ (setting.eval_ne z hz) (same true j hj),
    (ext_iff_natDegree_le (P.isPhase_S z).1 (P'.isPhase_S z).1).2 fun j hj => same false j (by omega)⟩

/-- **Lemma 16.4(b).** Equivalent pairs give equivalent relations. -/
theorem relation_equivalent (same : P.Equivalent P') (hh : h ∈ (directions Z k).support) :
    (setting.relation P h).Equivalent (setting.relation P' h) := by
  by_contra far
  have far := Relation.far_of_not_equivalent far
  have : #{z ∈ I | (setting.relation P h).poly z ≠ (setting.relation P' h).poly z} ≤ k / 2 :=
    card_le_of_imp same fun z _ => mt fun eq => by simp only [setting.relation_poly _ hh, Pair.delta, eq]
  omega

/-- At a party where two pairs differ, at most one direction gives them the same `Δ`. -/
theorem eq_of_delta_eq {z y y' : ZMod p} (ne : y ≠ y') (hy : P.delta z y = P'.delta z y)
    (hy' : P.delta z y' = P'.delta z y') : P.R z = P'.R z ∧ P.S z = P'.S z := by
  suffices same : P.R z = P'.R z from ⟨same, by simpa [Pair.delta, same] using hy⟩
  by_contra differ
  have phase := (P.isPhase_R z).sub (P'.isPhase_R z)
  have top : (P.R z - P'.R z).coeff (P.R z - P'.R z).natDegree ≠ 0 := leadingCoeff_ne_zero.2 (sub_ne_zero.2 differ)
  have bound := phase.1
  rcases deg : (P.R z - P'.R z).natDegree with _ | _ | j <;> rw [deg] at top bound
  · exact top phase.2
  · simp [P.no_linear_term, P'.no_linear_term] at top
  have coeff {y} (hy : P.delta z y = P'.delta z y) :
      ((j + 1 : ℕ) + 1) * (P.R z - P'.R z).coeff (j + 1 + 1) * y = (P'.S z - P.S z).coeff (j + 1) := by
    have := congrArg (coeff · (j + 1)) hy
    rw [← coeff_taylor_sub deg.le]
    simp only [Pair.delta, map_sub, coeff_add, coeff_sub, coeff_C, ite_eq_right j.succ_ne_zero] at this ⊢
    linear_combination this
  exact ne (mul_left_cancel₀ (mul_ne_zero (setting.cast_ne_zero (by omega)) top) ((coeff hy).trans (coeff hy').symm))

/-- **Lemma 16.4(c).** Inequivalent pairs give inequivalent relations, in almost every direction. -/
theorem pr_relation_equivalent_le (far : ¬P.Equivalent P') :
    (directions Z k).pr (fun h => (setting.relation P h).Equivalent (setting.relation P' h)) ≤
      2 ^ #I * (p : ℝ)⁻¹ ^ (k / 4) := by
  set collides := fun z y => ¬(P.R z = P'.R z ∧ P.S z = P'.S z) ∧ P.delta z y = P'.delta z y
  have rare (z) : (unif (ZMod p)).pr (collides z) ≤ (p : ℝ)⁻¹ :=
    pr_le_inv_of_unique fun y y' hy hy' => by_contra fun ne => hy.1 (setting.eq_of_delta_eq ne hy.2 hy'.2)
  calc _ ≤ (directions Z k).pr fun h => k / 4 ≤ #{z ∈ I | collides z (h.eval z)} := by
        refine Law.pr_mono_support _ fun h hh near => ?_
        have : #{z ∈ I | ¬(P.R z = P'.R z ∧ P.S z = P'.S z)} ≤ #{z ∈ I | collides z (h.eval z)} + k / 50 := by
          refine le_trans (card_le_card fun z => ?_) ((card_union_le _ _).trans (Nat.add_le_add_left near _))
          simp only [mem_filter, mem_union, setting.relation_poly _ hh, collides]
          tauto
        unfold Pair.Equivalent at far
        omega
    _ ≤ (#I).choose (k / 4) * (p : ℝ)⁻¹ ^ (k / 4) := Law.pr_le_card_le_choose_mul _ _ _ fun T sub size =>
        size ▸ setting.pr_forall_le sub (by omega) fun z _ => rare z
    _ ≤ _ := by
        gcongr
        exact_mod_cast Nat.choose_le_two_pow _ _

end Setting

end ShamirLeakage.Inverse
