import HalvingChain
/-! The front rounds one by one (unpadded), and the fold's factor. -/
open Finset Polynomial
namespace HashRowRounds
variable {F : Type} [Field F]
/-- p holds off at most d coins -/
def Off (d : ℕ) (p : F → Prop) : Prop := ∃ B : Finset F, B.card ≤ d ∧ ∀ y ∉ B, p y

lemma deg_sum (n : ℕ) (d : ℕ → F) : (∑ i ∈ range (n + 1), monomial i (d i)).natDegree ≤ n :=
  natDegree_sum_le_of_forall_le _ _ fun _ hi => (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (mem_range.mp hi))

lemma off_sum (n : ℕ) (d : ℕ → F) (h : ¬ ∀ i ≤ n, d i = 0) : Off n fun y => ∑ i ∈ range (n + 1), d i * y ^ i ≠ 0 := by
  have hD : (∑ i ∈ range (n + 1), monomial i (d i) : F[X]) ≠ 0 := fun e => h fun i hi => by
    simpa [coeff_monomial, Nat.lt_succ_iff, hi] using congrArg (coeff · i) e
  simpa only [Off, eval_finset_sum, eval_monomial] using off_poly hD (deg_sum n d)

theorem skip_degree {a b c p q : F[X]} (κ : F) (ha : a.natDegree ≤ 63) (hb : b.natDegree ≤ 63) (hc : c.natDegree ≤ 63)
    (hp : p.natDegree ≤ 63) (hq : q.natDegree ≤ 63) : (a * b + c + (b + C κ) * p * q).natDegree ≤ 189 := by
  have h1 := natDegree_mul_le (p := a) (q := b)
  have h2 := natDegree_mul_le (p := (b + C κ) * p) (q := q)
  have h3 := natDegree_mul_le (p := b + C κ) (q := p)
  rw [natDegree_add_C] at h3
  exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (by omega) (by omega)) (by omega)

/-- the value of the skip round at z; σ_6(z) = ∏ (z - u) over the 64 points -/
def skip (D : Finset F) (R : ℕ → F) (z : F) : F := (∏ u ∈ D, (z - u)) *
  (∑ i ∈ range 64, R i * z ^ i + (∏ u ∈ D, (z - u) + 1) * ∑ i ∈ range 62, R (64 + i) * z ^ i)

theorem skip_sound {D : Finset F} (hD : D.card = 64) {h : F[X]} (hh : h.natDegree ≤ 189) (hu : ∃ u ∈ D, h.eval u ≠ 0)
    (R : ℕ → F) : Off 189 fun z => skip D R z ≠ h.eval z := by
  let σ : F[X] := ∏ u ∈ D, (X - C u)
  have hσ : σ.natDegree = 64 := by rw [← hD]; exact natDegree_finset_prod_X_sub_C_eq_card D id
  let g := σ * (∑ i ∈ range (63 + 1), monomial i (R i) + (σ + C 1) * ∑ i ∈ range (61 + 1), monomial i (R (64 + i)))
  have e : ∀ z, g.eval z = skip D R z := fun z => by simp [g, σ, skip, eval_finset_sum, eval_prod]
  have hg : g.natDegree ≤ 189 := by
    have h1 := natDegree_mul_le (p := σ + C 1) (q := ∑ i ∈ range (61 + 1), monomial i (R (64 + i)))
    have h2 := deg_sum 61 fun i => R (64 + i)
    have h3 := deg_sum 63 R
    rw [natDegree_add_C] at h1
    exact natDegree_mul_le.trans (by
      have := natDegree_add_le_of_degree_le (n := 125) (h3.trans (by omega)) (h1.trans (by omega))
      omega)
  obtain ⟨u, hu, hu'⟩ := hu
  have hne : g - h ≠ 0 := fun k => hu' (by
    rw [← sub_eq_zero.mp k, e, skip, prod_eq_zero hu (sub_self u), zero_mul])
  simpa only [Off, eval_sub, e, sub_ne_zero] using off_poly hne ((natDegree_sub_le _ _).trans (max_le hg hh))

theorem skip_complete {D : Finset F} (hD : D.card = 64) {h : F[X]} (hh : h.natDegree ≤ 189) (hu : ∀ u ∈ D, h.eval u = 0) :
    ∃ R, ∀ z, skip D R z = h.eval z := by
  let σ : F[X] := ∏ u ∈ D, (X - C u)
  have hσ : σ.natDegree = 64 := by rw [← hD]; exact natDegree_finset_prod_X_sub_C_eq_card D id
  have mσ : σ.Monic := monic_prod_of_monic _ _ fun u _ => monic_X_sub_C u
  obtain ⟨g, rfl⟩ : σ ∣ h := Finset.prod_dvd_of_coprime
    (fun a _ b _ hab => pairwise_coprime_X_sub_C Function.injective_id hab) fun u k => dvd_iff_isRoot.mpr (hu u k)
  have d1 : (σ + C 1).natDegree = 64 := by rw [natDegree_add_C, hσ]
  have m1 : (σ + C 1).Monic := mσ.add_of_left (degree_lt_degree (by rw [natDegree_C, hσ]; omega))
  have hg : g.natDegree ≤ 125 := by
    rcases eq_or_ne g 0 with rfl | h0
    · simp
    · rw [mσ.natDegree_mul' h0] at hh; omega
  have a : (g %ₘ (σ + C 1)).natDegree < 64 := by
    rw [← d1]; exact natDegree_modByMonic_lt g m1 fun k => by rw [k] at d1; simp at d1
  have b : (g /ₘ (σ + C 1)).natDegree < 62 := by rw [natDegree_divByMonic g m1]; omega
  refine ⟨fun i => if i < 64 then (g %ₘ (σ + C 1)).coeff i else (g /ₘ (σ + C 1)).coeff (i - 64), fun z => ?_⟩
  have e : eval z σ = ∏ u ∈ D, (z - u) := by simp [σ, eval_prod]
  conv_rhs => rw [← modByMonic_add_div g (σ + C 1), eval_mul, eval_add, eval_mul, eval_add, eval_C,
    eval_eq_sum_range' a, eval_eq_sum_range' b, e]
  rw [skip, sum_congr rfl fun i hi => by rw [if_pos (mem_range.mp hi)]]
  simp

variable [CharP F 2]
/-- An eq round at r for a cubic g (also at r = 0), with a rider Λ. -/
theorem cubic_sound (r c Λ g0 g1 g2 g3 : F) (hc : c ≠ (1 + r) * g0 + r * (g0 + g1 + g2 + g3) + Λ) (h1 h2 h3 : F) :
    Off 3 fun y => c + (r + y) * h1 + (r + y ^ 2) * h2 + (r + y ^ 3) * h3 ≠ g0 + g1 * y + g2 * y ^ 2 + g3 * y ^ 3 + Λ := by
  have t : (2 : F) = 0 := CharTwo.two_eq_zero
  obtain ⟨B, hB, h⟩ := off_sum 3 (fun i => [c + r * (h1 + h2 + h3) - g0 - Λ, h1 - g1, h2 - g2, h3 - g3].getD i 0) fun k => by
    have k0 := k 0 (by omega); have k1 := k 1 (by omega); have k2 := k 2 (by omega); have k3 := k 3 (by omega)
    simp only [List.getD_cons_zero, List.getD_cons_succ] at k0 k1 k2 k3
    exact hc (by linear_combination k0 - r * (k1 + k2 + k3) - r * (g0 + g1 + g2 + g3) * t)
  refine ⟨B, hB, fun y hy e => h y hy ?_⟩
  simp only [sum_range_succ, sum_range_zero, List.getD_cons_zero, List.getD_cons_succ]
  linear_combination e

theorem cubic_complete (r Λ g0 g1 g2 g3 y : F) : (1 + r) * g0 + r * (g0 + g1 + g2 + g3) + Λ +
    (r + y) * g1 + (r + y ^ 2) * g2 + (r + y ^ 3) * g3 = g0 + g1 * y + g2 * y ^ 2 + g3 * y ^ 3 + Λ := by
  linear_combination r * (g0 + g1 + g2 + g3) * (CharTwo.two_eq_zero : (2 : F) = 0)

/-- the products and the α terms on v = (a_0, b_0, a_1, b_1, a_2, b_2, p, q) -/
def prods (η κ : F) (v : Fin 8 → F) : F := v 0 * v 1 + η * (v 2 * v 3) + η ^ 2 * (v 4 * v 5) + (v 1 + κ) * v 6 * v 7
def lin (α : F) (v : Fin 8 → F) : F := α * v 0 + α ^ 2 * v 1 + α ^ 3 * v 2 + α ^ 4 * v 3 + α ^ 6 * v 4 + α ^ 7 * v 5 +
  α ^ 9 * v 6 + α ^ 10 * v 7
/-- The products round: v true, v' sent, L = Σ η^l c_l, w the lane w_3, x and x' the public words and their places. -/
theorem prods_sound (η κ c L w x x' : F) (v v' : Fin 8 → F) (hc : ¬ (c = prods η κ v + L ∧ w = 0 ∧ x = x')) :
    Off 10 fun α => c + prods η κ v' + lin α v' + α ^ 8 * x ≠ L + lin α v + α ^ 5 * w + α ^ 8 * x' := by
  obtain ⟨B, hB, h⟩ := off_sum 10 (fun i => [c + prods η κ v' - L, v' 0 - v 0, v' 1 - v 1, v' 2 - v 2, v' 3 - v 3, -w,
      v' 4 - v 4, v' 5 - v 5, x - x', v' 6 - v 6, v' 7 - v 7].getD i 0) fun k => by
    have e : v' = v := by
      ext i
      rw [← sub_eq_zero]
      fin_cases i
      exacts [k 1 (by omega), k 2 (by omega), k 3 (by omega), k 4 (by omega), k 6 (by omega), k 7 (by omega),
        k 9 (by omega), k 10 (by omega)]
    have k0 : c + prods η κ v' - L = 0 := k 0 (by omega)
    rw [e] at k0
    exact hc ⟨by linear_combination k0 - prods η κ v * (CharTwo.two_eq_zero : (2 : F) = 0),
      neg_eq_zero.mp (k 5 (by omega)), sub_eq_zero.mp (k 8 (by omega))⟩
  refine ⟨B, hB, fun y hy e => h y hy ?_⟩
  simp only [sum_range_succ, sum_range_zero, List.getD_cons_zero, List.getD_cons_succ]
  simp only [lin] at e
  linear_combination e

theorem prods_complete (η κ L x α : F) (v : Fin 8 → F) :
    prods η κ v + L + prods η κ v + lin α v + α ^ 8 * x = L + lin α v + α ^ 5 * 0 + α ^ 8 * x := by
  linear_combination prods η κ v * (CharTwo.two_eq_zero : (2 : F) = 0)

/-- the first claim's factor in bits 6, 7: group 3 takes γ = α^8 times the weight of group 0 -/
theorem fold_factor (y z p q γ : F) : (1 + y) * (1 + z) * ((1 + p) * (1 + q)) + y * (1 + z) * (p * (1 + q)) +
    (1 + y) * z * ((1 + p) * q) + γ * ((1 + y) * (1 + z)) * (p * q) =
    (1 + y + p) * (1 + z + q) + (y * z + γ * (1 + y) * (1 + z)) * (p * q) := by
  linear_combination (y * p * (1 + z + q) + z * q * (1 + y + p) + y * z * p * q) * (CharTwo.two_eq_zero : (2 : F) = 0)
end HashRowRounds
