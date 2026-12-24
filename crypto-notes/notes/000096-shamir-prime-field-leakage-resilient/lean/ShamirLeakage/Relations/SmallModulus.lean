import ShamirLeakage.Relations.Bias
import ShamirLeakage.Relations.Correct
import ShamirLeakage.Relations.Term

/-!
# Large terms have small moduli (Lemma 12.2 and Corollary 12.3)

A large term says that the relation's sum is biased, once the shares at the roots `Y` of its modulus are held fixed.
From the top degree down, each coefficient vector is then orthogonal to the multiples of `Z_Y` times a small polynomial.
The factor `Z_Y` is removed once, at the end, where the paper removes it at each step.
-/

namespace ShamirLeakage

open Finset Polynomial Bias

variable {p : ℕ} [Fact p.Prime] {I : Finset (ZMod p)} {d k : ℕ} {ψ : ZMod p → ZMod p → ℂ}

/-- If the coefficients above degree `j` are already orthogonal, those terms of the sum do not notice multiples of `B`,
so the rest of the sum is biased along them. -/
theorem Relation.exists_biased_truncation (R : Relation I d k) (hψ : ∀ z x, ‖ψ z x‖ ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (large : δ ≤ ‖R.term ψ‖) {B : (ZMod p)[X]} {j s κ : ℕ} (roots : ∀ z ∈ I, R.modulus.eval z = 0 → B.eval z = 0)
    (hs : B.natDegree + s = k - κ) (high : ∀ l, j < l → Orthogonal I (fun z => (R.poly z).coeff l) B (l * k - κ)) :
    ∃ T : ZMod p → (ZMod p)[X], (∀ z, (T z).natDegree ≤ j) ∧ (∀ z, (T z).coeff j = (R.poly z).coeff j) ∧
      BiasedAlong I k T B s (δ ^ 2) := by
  obtain ⟨T, coeff⟩ : ∃ T : ZMod p → (ZMod p)[X], ∀ z l, (T z).coeff l = if l ≤ j then (R.poly z).coeff l else 0 :=
    ⟨fun z => ∑ l ∈ range (j + 1), monomial l ((R.poly z).coeff l), by simp [coeff_monomial, Nat.lt_succ_iff]⟩
  refine ⟨T, fun z => natDegree_le_iff_coeff_eq_zero.2 fun l hl => by rw [coeff, ite_eq_right hl.not_ge], by simp [coeff],
    biasedAlong (by omega) (b := fun f => phase I (fun z => R.poly z - T z) f *
      ∏ z ∈ I, if R.modulus.eval z = 0 then e (-(R.poly z).eval (f.eval z)) * ψ z (f.eval z) else 1)
      (fun f => ?_) (fun f hf w hw dvd => ?_) hδ (large.trans ?_)⟩
  · rw [norm_mul, phase, AddChar.norm_apply, one_mul]
    exact norm_prod_le_one fun z => by split_ifs <;> simp [hψ]
  · have orthogonal (l) : Orthogonal I (fun z => (R.poly z - T z).coeff l) B (l * k - κ) := by
      obtain low | above := le_or_gt l j
      · simpa [coeff, low] using Orthogonal.zero
      · simpa [coeff, above.not_ge] using high l above
    simp only [phase, sum_eval_add_eq orthogonal hf dvd (hs ▸ hw)]
    obtain ⟨g, rfl⟩ := dvd
    refine congrArg _ (prod_congr rfl fun z hz => ?_)
    split_ifs with root
    exacts [by simp [roots z hz root], rfl]
  · rw [R.term_eq, norm_mul, productMean_eq_mean]
    refine (mul_le_of_le_one_left (norm_nonneg _) (norm_prod_le_one fun z => ?_)).trans_eq
      (congrArg norm (mean_congr fun f _ => ?_))
    · split_ifs
      exacts [norm_one.le, norm_corr_le (hψ z) _]
    rw [mul_right_comm]
    simp only [phase, ← map_add_eq_mul, eval_sub, sum_sub_distrib, sub_add_cancel]
    simp only [map_sum_eq_prod, ← prod_mul_distrib, phases]
    exact prod_congr rfl fun z _ => by split_ifs <;> simp [← mul_assoc, e_mul_e_neg]

/-- **Lemma 12.2.** If the term is much larger than `p ^ (-(ρ + 1) / 2 ^ d)`, the modulus can have degree `2 d² ρ`. -/
theorem Relation.exists_small_modulus (R : Relation I d k) (hψ : ∀ z x, ‖ψ z x‖ ≤ 1) {a : ℝ} (pos : 0 < a) (le : a ≤ 1)
    (large : 2 * a ≤ ‖R.term ψ‖) {ρ ν : ℕ} (rare : (p : ℝ)⁻¹ ^ (ρ + 1) ≤ a ^ 2 ^ d)
    (room : 2 * (d * (d * ρ) + d * d) ≤ ν) (hν : ν ≤ k / 100) (hp : k < p) :
    ∃ (Q : (ZMod p)[X]) (R' : Relation I d k), Q.Monic ∧ Q.natDegree ≤ d * (d * ρ) ∧
      R.Equivalent R' ∧ R'.modulus = Q * Q ∧ R'.IsAdmissible ν := by
  have few := R.card_roots_le
  set Y := {z ∈ I | R.modulus.eval z = 0}
  -- After `m` steps, the top `m` coefficient vectors have a common small modulus.
  have steps (m) (hm : m ≤ d) : ∃ Q : (ZMod p)[X], Q ≠ 0 ∧ Q.natDegree ≤ m * (d * ρ) ∧ ∀ l, d < l + m →
      Orthogonal I (fun z => (R.poly z).coeff l) (Q * vanishing Y) (l * k - 2 * (m * (d * ρ) + m * d)) := by
    induction m with
    | zero => exact ⟨1, one_ne_zero, by simp, fun l hl => Orthogonal.zero.congr fun z _ _ =>
        coeff_eq_zero_of_natDegree_lt ((R.isPhase z).1.trans_lt hl)⟩
    | succ m ih =>
      obtain ⟨Q, ne, deg, high⟩ := ih (by omega)
      obtain ⟨j, hj⟩ : ∃ j, j + 1 + m = d := ⟨d - m - 1, by omega⟩
      have : m * (d * ρ) + d * ρ ≤ d * (d * ρ) := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hm
      have : m * d + d ≤ d * d := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hm
      have : j * ρ + ρ ≤ d * ρ := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
      have : (Q * vanishing Y).natDegree ≤ Q.natDegree + #Y := natDegree_vanishing Y ▸ natDegree_mul_le
      obtain ⟨s, hs⟩ := Nat.le.dest (show (Q * vanishing Y).natDegree ≤ k - 2 * (m * (d * ρ) + m * d) by omega)
      obtain ⟨T, low, top, biased⟩ := R.exists_biased_truncation hψ (by positivity) large (j := j + 1)
        (fun z hz root => by simp [Y, hz, root]) hs fun l hl => high l (by omega)
      obtain ⟨q, hq, small, orthogonal⟩ := biased.orthogonal_top pos le
        (rare.trans (pow_le_pow_of_le_one pos.le le (Nat.pow_le_pow_right two_pos (show j ≤ d by omega)))) low
        (mul_ne_zero ne (vanishing_ne_zero Y)) (by omega) (by omega) (by omega)
      simp only [add_mul m, one_mul]
      refine ⟨Q * q, mul_ne_zero ne hq, natDegree_mul_le.trans (by omega), fun l hl => ?_⟩
      rw [mul_right_comm]
      obtain rfl | above : l = j + 1 ∨ d < l + m := by omega
      · exact (orthogonal.mono dvd_rfl (by rw [add_mul j]; omega)).congr fun z _ _ => (top z).symm
      · exact (high l above).mono (dvd_mul_right _ _) (by omega)
  obtain ⟨Q, ne, deg, orthogonal⟩ := steps d le_rfl
  -- Make it monic, and remove the factor `Z_Y` by changing the polynomials at the parties of `Y`.
  have same := natDegree_mul_leadingCoeff_inv Q ne
  have monic := monic_mul_leadingCoeff_inv ne
  obtain ⟨R', modulus, admissible, entries⟩ := exists_corrected_relation (U := Y) (filter_subset _ I) R.isPhase
    monic.ne_zero (by omega) hν fun l => by
      obtain rfl | pos := l.eq_zero_or_pos
      · exact Orthogonal.zero.congr fun z _ _ => (R.isPhase z).2
      · exact (orthogonal l (by omega)).mono (mul_dvd_mul_right (dvd_mul_right _ _) _) (by omega)
  exact ⟨_, R', monic, by omega, equivalent_iff.2 fun z _ hq _ => (entries z (by simp [Y, hq])).symm,
    modulus, admissible⟩

/-- There are at most `p ^ (2 n)` monic polynomials of degree at most `n`. -/
theorem exists_finset_monic (n : ℕ) :
    ∃ 𝓜 : Finset (ZMod p)[X], #𝓜 ≤ p ^ n * p ^ n ∧ ∀ Q : (ZMod p)[X], Q.Monic → Q.natDegree ≤ n → Q ∈ 𝓜 := by
  refine ⟨(range (n + 1) ×ˢ univ).image fun x : ℕ × (Fin n → ZMod p) => ((degreeLTEquiv _ n).symm x.2).val + X ^ x.1,
    card_image_le.trans ?_, fun Q monic deg => ?_⟩
  · simpa using Nat.mul_le_mul_right (p ^ n) (show n + 1 ≤ p ^ n from Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
  have low : Q - X ^ Q.natDegree ∈ degreeLT (ZMod p) n := mem_degreeLT_iff_coeff.2 fun j hj => by
    obtain rfl | lt := (deg.trans hj).eq_or_lt
    · simp [monic.leadingCoeff]
    · simp [coeff_eq_zero_of_natDegree_lt lt, coeff_X_pow, lt.ne']
  exact mem_image.2 ⟨(Q.natDegree, degreeLTEquiv _ n ⟨_, low⟩), by simpa [Nat.lt_succ_iff],
    by simp only [LinearEquiv.symm_apply_apply, sub_add_cancel]⟩

/-- **Step 1.** The paper's `ρ`: about `2 ^ d C k / log p` field elements take prescribed values as rarely as we need.
That is `o(k)` elements, and they have only `2 ^ O(k)` values. -/
theorem Bias.exists_rank {C G : ℕ} (hG : 0 < G) (large : 2 ^ (16 * 8 ^ d * (C + 1) * G) ≤ k) (hp : k < p) :
    ∃ ρ, 2 ^ ((C + 1) * k * 2 ^ d) ≤ p ^ (ρ + 1) ∧ 2 * (d * (d * ρ) + d * d) ≤ k / G ∧
      p ^ (d * (d * ρ)) * p ^ (d * (d * ρ)) ≤ 2 ^ (16 * 8 ^ d * (C + 1) * k) := by
  have hk := Nat.lt_two_pow_self.trans_le large
  have eight : 8 ^ d = 2 ^ d * 2 ^ d * 2 ^ d := by rw [← mul_pow, ← mul_pow]; rfl
  have square : d * d ≤ 2 ^ d * 2 ^ d := Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
  obtain ⟨ρ, lower, upper⟩ : ∃ ρ, p ^ ρ ≤ 2 ^ ((C + 1) * k * 2 ^ d) ∧ 2 ^ ((C + 1) * k * 2 ^ d) < p ^ (ρ + 1) :=
    ⟨_, Nat.pow_log_le_self p (by positivity), Nat.lt_pow_succ_log_self (Fact.out : p.Prime).one_lt _⟩
  refine ⟨ρ, upper.le, ?_, ?_⟩
  · have := (Nat.pow_le_pow_left (large.trans hp.le) ρ).trans lower
    rw [← pow_mul, Nat.pow_le_pow_iff_right one_lt_two, eight] at this
    have first : 16 * (2 ^ d * 2 ^ d) * G * ρ ≤ k :=
      Nat.le_of_mul_le_mul_left (c := (C + 1) * 2 ^ d) (by linarith) (by positivity)
    have second : 16 * (2 ^ d * 2 ^ d) * G ≤ k :=
      (Nat.le_mul_of_pos_right _ (by positivity : 0 < (C + 1) * 2 ^ d)).trans (by rw [eight] at hk; linarith)
    rw [Nat.le_div_iff_mul_le hG]
    linarith [Nat.mul_le_mul_right (G * ρ) square, Nat.mul_le_mul_right G square, k.zero_le]
  · calc _ = (p ^ ρ) ^ (2 * (d * d)) := by ring
      _ ≤ (2 ^ ((C + 1) * k * 2 ^ d)) ^ (16 * (2 ^ d * 2 ^ d)) :=
        (Nat.pow_le_pow_left lower _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
      _ = _ := by rw [← pow_mul, eight]; congr 1; ring

/-- **Corollary 12.3.** A large term has a modulus of degree `o(k)`, from a fixed set of `2 ^ O(k)` polynomials. -/
theorem exists_small_moduli {C G : ℕ} (hG : 100 ≤ G) (large : 2 ^ (16 * 8 ^ d * (C + 1) * G) ≤ k) (hp : k < p) :
    ∃ 𝓠 : Finset (ZMod p)[X], #𝓠 ≤ 2 ^ (16 * 8 ^ d * (C + 1) * k) ∧
      ∀ (I : Finset (ZMod p)) (R : Relation I d k) (ψ : ZMod p → ZMod p → ℂ), (∀ z x, ‖ψ z x‖ ≤ 1) →
        (2⁻¹ : ℝ) ^ (C * k) ≤ ‖R.term ψ‖ → ∃ R', R.Equivalent R' ∧ R'.modulus ∈ 𝓠 ∧ R'.IsAdmissible (k / G) := by
  have hk : 0 < k := lt_of_lt_of_le (by positivity) large
  obtain ⟨ρ, rare, room, values⟩ := exists_rank (by omega) large hp
  obtain ⟨𝓜, card, all⟩ := exists_finset_monic (p := p) (d * (d * ρ))
  refine ⟨𝓜.image fun Q => Q * Q, (card_image_le.trans card).trans values, fun I R ψ hψ large => ?_⟩
  obtain ⟨Q, R', monic, deg, same, modulus, admissible⟩ := R.exists_small_modulus hψ (a := 2⁻¹ ^ ((C + 1) * k))
    (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    (le_trans (by simpa only [pow_one] using two_pow_mul_half_pow_le (a := 1) (by rw [add_mul]; omega)) large)
    (by rw [← pow_mul, inv_pow, ← Nat.cast_pow]; exact inv_le_half_pow rare) room
    (Nat.div_le_div_left hG (by norm_num)) hp
  exact ⟨R', same, modulus ▸ mem_image_of_mem _ (all Q monic deg), admissible⟩

end ShamirLeakage
