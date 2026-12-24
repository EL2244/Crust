import ProjectedQuotients.LongSampleNames
/-! The closed form for `s = 2` and the closed-form bound on `ε₁`. -/
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex Pr_mono Pr_false IsGenerator)

lemma ch_j {n a m : ℕ} (h : m + 1 ≤ a) : n.choose (m + 1) * a.choose m ≤ n * (n.choose m * a.choose (m + 1)) := by
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.add_one_pos m)
  calc _ = n.choose (m + 1) * (m + 1) * a.choose m := by ring
    _ = (n - m) * (n.choose m * (a.choose m * 1)) := by rw [Nat.choose_succ_right_eq]; ring
    _ ≤ n * (n.choose m * (a.choose m * (a - m))) := by gcongr <;> omega
    _ = _ := by rw [← Nat.choose_succ_right_eq]; ring

lemma ch_u {n k A : ℕ} (hA : A ≤ n) : ∀ u, k + u ≤ A → A.choose k ≤ n ^ u * (A - u).choose k
  | 0, _ => by simp
  | u + 1, h => by
    refine (ch_u hA u (by omega)).trans ?_
    rw [pow_succ, mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    have := Nat.choose_mul_succ_eq (A - (u + 1)) k
    rw [show A - (u + 1) + 1 = A - u by omega] at this
    calc _ ≤ (A - u).choose k * (A - u - k) := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ _ := by rw [← this, mul_comm]; exact Nat.mul_le_mul_right _ (by omega)

lemma ch_i {n k a : ℕ} : ∀ i, k + i ≤ a →
    (n.choose (k + i) / a.choose (k + i) : ℝ) ≤ n ^ i * (n.choose k / a.choose k)
  | 0, _ => by simp
  | i + 1, h => by
    have h1 : (0 : ℝ) < a.choose (k + i) := by exact_mod_cast Nat.choose_pos (by omega)
    have h2 : (0 : ℝ) < a.choose (k + i + 1) := by exact_mod_cast Nat.choose_pos (by omega)
    rw [pow_succ', mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ch_i i (by omega)) (by positivity))
    rw [← add_assoc, ← mul_div_assoc, div_le_div_iff₀ h2 h1, mul_assoc]
    exact_mod_cast ch_j (by omega)

lemma LL_le {Q n d As i u j : ℕ} (h1 : i < j) (h2 : j ≤ 2 * i + 1) (h3 : d + j + u ≤ As) :
    LL Q n d As i u ≤ Lj Q n d As i u j :=
  csInf_le ((Set.finite_Ioc _ _).image _).bddBelow ⟨j, ⟨h1, by omega⟩, rfl⟩

lemma w0_two {Q n : ℕ} (h4 : 4 ≤ Q) (hn : n ≤ Q) : w0 Q n 2 ≤ 1.2841 := by
  have h4 : (4 : ℝ) ≤ Q := by exact_mod_cast h4
  have hn : (n : ℝ) ≤ Q := by exact_mod_cast hn
  refine (Real.exp_le_exp.2 (show (n : ℝ) / Q ^ 2 ≤ 1 / 4 by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)).trans ?_
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by norm_num) ?_
  rw [← Real.exp_nat_mul]
  norm_num
  linarith [Real.exp_one_lt_d9]

/-- `𝖫_* ≤ 7 (r+1) C(n,k) / C(A,k)` for `s = 2` -/
theorem Lstar_le {Q n d As r : ℕ} (h4 : 4 ≤ Q) (hn : n ≤ Q) (hAn : As ≤ n) (hA : d + 1 + r ≤ As) {cap : ℝ}
    (hc : 0 ≤ cap) :
    ∑ t ∈ types r, Lw Q n d 2 As cap t ≤ 7 * (r + 1) * (n.choose (d + 1) / As.choose (d + 1)) := by
  have hQ : (4 : ℝ) ≤ Q := by exact_mod_cast h4
  have hn' : (n : ℝ) ≤ Q := by exact_mod_cast hn
  have w := w0_two h4 hn
  have w' : 0 < w0 Q n 2 := Real.exp_pos _
  set c : ℝ := n.choose (d + 1) / As.choose (d + 1)
  have c0 : 0 ≤ c := by positivity
  have key : ∀ t ∈ types r, Lw Q n d 2 As cap t ≤ 2 * 1.2841 * c * (1 ^ t.2 / t.2.factorial) := by
    rintro ⟨i, u⟩ ht
    have ht : i + u ≤ r := (mem_filter.1 ht).2
    have h1 : (0 : ℝ) < (As - u).choose (d + 1) := by exact_mod_cast Nat.choose_pos (by omega)
    have h2 : (0 : ℝ) < As.choose (d + 1) := by exact_mod_cast Nat.choose_pos (by omega)
    have a1 : (n.choose (d + 1) / (As - u).choose (d + 1) : ℝ) ≤ Q ^ u * c := by
      rw [← mul_div_assoc, div_le_div_iff₀ h1 h2, mul_right_comm, mul_comm]
      gcongr
      exact_mod_cast ch_u (hAn.trans hn) u (by omega)
    have a2 : ((Q : ℝ) ^ (i + 1) - 1) / (Q - 1) ≤ 2 * Q ^ i := by
      rw [div_le_iff₀ (by linarith), pow_succ]
      nlinarith [pow_pos (show (0 : ℝ) < Q by linarith) i]
    have a3 : LL Q n d As i u ≤ 2 * Q ^ i * (Q ^ i * (Q ^ u * c)) := by
      refine (LL_le (j := i + 1) (by omega) (by omega) (by omega)).trans ?_
      rw [Lj, show 2 * i + 2 - (i + 1) = i + 1 by omega, show d + (i + 1) = d + 1 + i by omega]
      refine mul_le_mul a2 ((ch_i i (by omega)).trans ?_) (by positivity) (by positivity)
      gcongr
    refine (mul_le_mul a3 (min_le_right _ _) (le_min hc (wt_nonneg ..)) (by positivity)).trans ?_
    calc _ ≤ 2 * (Q : ℝ) ^ i * (Q ^ i * (Q ^ u * c)) * (1.2841 * Q ^ u / u.factorial / Q ^ (2 * (i + u))) := by
          unfold wt; gcongr
      _ = _ := by field_simp; ring
  refine (sum_le_sum key).trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun _ _ _ => by positivity).trans ?_)
  rw [sum_product]
  simp only [← mul_sum]
  rw [sum_const, card_range, nsmul_eq_mul]
  have e := (Real.sum_le_exp_of_nonneg zero_le_one (r + 1)).trans Real.exp_one_lt_d9.le
  push_cast
  calc _ ≤ 2 * 1.2841 * c * ((r + 1) * 2.7182818286) := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg c0 (show (0 : ℝ) ≤ r + 1 by positivity)]

lemma ch_half {n a : ℕ} : ∀ b, a ≤ b → 2 * b ≤ n → n.choose a ≤ n.choose b := fun b h => by
  induction h with
  | refl => exact fun _ => le_rfl
  | step _ ih => exact fun h => (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

/-- the closed form bounds `ε₁` -/
theorem epsLong_closed {Q n d As r a e : ℕ} (hn : n ≤ Q) (hAn : 2 * As ≤ n) (hA : d + 1 + r < As) {ε : ℝ}
    (hε : 0 < ε) (a0 : 0 < a) (ha : a ≤ Q ^ e) (h0 : 0 ≤ ∑ t ∈ types r, Lw Q n d 2 As ε t) :
    epsLong Q n d 2 As r ε ε a (1 / Q ^ e) ≤
      (d + 1 + 2 * r) / a * (7 * (r + 1) / ε * (n.choose (d + 1) / As.choose (d + 1))) ^ 2 +
        2 * (r + 1) * bb n d As (r + 2) / (ε * Q ^ e) := by
  have h4 : 4 ≤ Q := by omega
  have hQ : (4 : ℝ) ≤ Q := by exact_mod_cast h4
  refine add_le_add ?_ ?_
  · rw [mul_comm, ← div_pow]
    refine mul_le_mul ?_ (pow_le_pow_left₀ (by positivity) ?_ 2) (by positivity) (by positivity)
    · have : (1 : ℝ) / Q ^ e ≤ 1 / a := one_div_le_one_div_of_le (by exact_mod_cast a0) (by exact_mod_cast ha)
      push_cast
      rw [show ((d : ℝ) + 1 + 2 * r) / a = (d + 2 * r) / a + 1 / a by ring]
      linarith
    · rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (Lstar_le h4 hn (by omega) hA.le hε.le) hε.le
  · have b0 : 0 ≤ bb n d As (r + 2) := by unfold bb; positivity
    have h1 : ∑ ν ∈ costs d As r, (Q : ℝ) ^ (2 * ν) / Q ^ (2 * ν) * bb n d As (ν + 2) ≤
        (r + 1) * bb n d As (r + 2) := by
      refine (sum_le_card_nsmul _ _ (bb n d As (r + 2)) fun ν hν => ?_).trans ?_
      · have := mem_range.1 (mem_filter.1 hν).1
        rw [div_self (by positivity), one_mul, bb, bb]
        refine div_le_div₀ (by positivity) ?_ ?_ ?_
        · exact_mod_cast ch_half _ (by omega) (by omega)
        · exact_mod_cast Nat.choose_pos (by omega)
        · exact_mod_cast Nat.choose_le_choose _ (by omega)
      · rw [nsmul_eq_mul]
        gcongr
        exact_mod_cast (card_filter_le _ _).trans (card_range _).le
    have h2 : ((Q : ℝ) / (Q - 1)) ^ 2 ≤ 2 := by
      rw [div_pow, div_le_iff₀ (pow_pos (by linarith) _)]; nlinarith
    calc _ ≤ 1 / Q ^ e / ε * 2 * ((r + 1) * bb n d As (r + 2)) := by
          refine mul_le_mul (by gcongr) h1 (sum_nonneg fun _ _ => by unfold bb; positivity) (by positivity)
      _ = _ := by ring

variable {B W : Type} [Field B] [Fintype W] {A : Type} [CommRing A] [Algebra B A]

lemma defect_alg (θ : A) (ψ : W → A) (v : A) (φ : Vec B W) :
    defect (fun i => AEval.of B A θ (ψ i)) (AEval.of B A θ v) φ =
      AEval.of B A θ (∑ i, aeval θ (φ.2 i) * ψ i - aeval θ φ.1 * v) := by
  rw [map_sub, map_sum]; rfl

lemma quo_alg [Finite A] {θ : A} (h : Gap B (AEval B A θ) 2) (ψ : W → A) (v : A) (a : B) (u : W → B) :
    quo (fun i => AEval.of B A θ (ψ i)) (AEval.of B A θ v) a u =
      AEval.of B A θ ((∑ i, u i • ψ i - v) * Ring.inverse (algebraMap B A a - θ)) := by
  have e : ∀ y : A, (C a - X : B[X]) • AEval.of B A θ y = AEval.of B A θ ((algebraMap B A a - θ) * y) :=
    fun y => by rw [← AEval.of_aeval_smul]; simp
  have hu : IsUnit (algebraMap B A a - θ) := by
    refine IsUnit.of_mul_eq_one ((AEval.of B A θ).symm (inv (C a - X : B[X]) (AEval.of B A θ 1)))
      ((AEval.of B A θ).injective ?_)
    rw [← e, LinearEquiv.apply_symm_apply, smul_inv (h.lin' a)]
  rw [quo, ← inv_smul (h.lin' a) (AEval.of B A θ (_ * _)), e, mul_left_comm, Ring.mul_inverse_cancel _ hu,
    mul_one, defect_alg]
  simp [Algebra.smul_def]

lemma quo_pair {R R' : Type} [AddCommGroup R] [Module B R] [Module B[X] R] [IsScalarTower B B[X] R] [Finite R]
    [AddCommGroup R'] [Module B R'] [Module B[X] R'] [IsScalarTower B B[X] R'] [Finite R'] (h : Gap B R 2)
    (h' : Gap B R' 2) (ψ : W → R) (v : R) (ψ' : W → R') (v' : R') (a : B) (u : W → B) :
    quo (fun i => (ψ i, ψ' i)) (v, v') a u = (quo ψ v a u, quo ψ' v' a u) := by
  rw [quo, defect_pair, ← inv_smul ((h.prod h').lin' a) (quo ψ v a u, quo ψ' v' a u), Prod.smul_mk, quo, quo,
    smul_inv (h.lin' a), smul_inv (h'.lin' a)]

lemma gap_adjoin {M : B[X]} {c : ℕ} (h : ∀ p : B[X], Irreducible p → p ∣ M → c ≤ p.natDegree) :
    Gap B (AEval B (AdjoinRoot M) (AdjoinRoot.root M)) c := fun p hp hd => h p hp (hd.trans (minpoly.dvd B _ (by
  ext v
  rw [aeval_lsmul]
  obtain ⟨y, rfl⟩ := (AEval.of B _ _).surjective v
  rw [← AEval.of_aeval_smul]
  simp)))
end ProjQuotientTest
