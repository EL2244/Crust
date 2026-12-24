import ShamirLeakage.Inverse.Pair
import ShamirLeakage.Relations.Linear
import ShamirLeakage.Relations.Term

/-!
# Recovering the linear terms (Section 16.6, Steps 2 and 3)

Derivatives do not see linear terms. But the term of a pair, as a function of the direction, is the product of the
parties' responses and of a factor that is constant on the cosets of a large subcode. So the responses have a large
average on some coset, and their Fourier expansion gives a linear relation: the linear terms that `R` lacks.
A union bound over the places where the Fourier coefficients are small takes the place of the paper's Lemma 16.1.
-/

noncomputable section

namespace ShamirLeakage.Inverse

open Finset Polynomial

variable {p : ℕ} [Fact p.Prime] {I : Finset (ZMod p)} {Z h w : (ZMod p)[X]} {d k ν : ℕ} {ψ : ZMod p → ZMod p → ℂ}

/-- If the Fourier coefficients are absolutely summable, the sea of small terms is negligible at every rate. So a
noticeable average comes from a linear relation at which fewer than `m` of the coefficients are small. -/
theorem exists_linear_relation {J : Finset (ZMod p)} {q : (ZMod p)[X]} (away : ∀ z ∈ J, q.eval z ≠ 0)
    {u : ZMod p → ZMod p → ℂ} (summable : ∀ z, ∑ a, ‖fourier (u z) a‖ ≤ 1) (ne : q ≠ 0) {y : ZMod p → ZMod p} {η : ℝ}
    (hη : 0 ≤ η) {m s : ℕ} (hm : m ≤ s)
    (large : 2 ^ #J * η ^ m < ‖𝔼 h ∼ randomMultiple q s, ∏ z ∈ J, u z (y z + h.eval z)‖) :
    ∃ ξ, Orthogonal J ξ q (q.natDegree + s) ∧ #{z ∈ J | ‖fourier (u z) (ξ z)‖ < η} < m := by
  by_contra! small
  have outside (T) (sub : T ⊆ J) (size : #T = m) : ∑ ξ ∈ dualWords J q s, ∏ z ∈ J \ T, ‖fourier (u z) (ξ z)‖ ≤ 1 :=
    (sum_dualWords_le away (w := fun z a => ‖fourier (u z) a‖) (fun _ _ => norm_nonneg _)
      (by rwa [Finset.sdiff_sdiff_eq_self sub, size])).trans <|
        prod_le_one₀ (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) fun z _ => summable z
  have sea := sum_small_terms_le (w := fun z a => ‖fourier (u z) a‖) (fun _ _ => norm_nonneg _) hη zero_le_one
    (fun ξ hξ => small ξ (mem_dualWords.1 hξ).2) outside
  rw [fourier_expansion ne] at large
  refine large.not_ge ((norm_sum_le _ _).trans ?_)
  simpa only [norm_prod, norm_mul, AddChar.norm_apply, mul_one] using sea

/-- The paper's `β(h)`: the factor of a pair's term that is left beside the responses. -/
def Pair.cofactor (P : Pair I Z d k ν) (ψ : ZMod p → ZMod p → ℂ) (h : (ZMod p)[X]) : ℂ :=
  productMean I k fun z x => if P.modulus.eval z = 0 then derivatives ψ h z x
    else e ((P.R z).eval (x + h.eval z)) * e (-(P.R z - P.S z).eval x)

theorem Pair.norm_cofactor_le (P : Pair I Z d k ν) (hψ : ∀ z x, ‖ψ z x‖ ≤ 1) (h : (ZMod p)[X]) : ‖P.cofactor ψ h‖ ≤ 1 :=
  norm_productMean_le_one fun z x => by
    split_ifs
    exacts [norm_derivatives_le hψ h z _, by simp]

/-- The cofactor is constant on the cosets of a large subcode of the directions. -/
theorem Pair.cofactor_add (P : Pair I Z d k ν) (hh : h ∈ degreeLT (ZMod p) k) (dvd : Z * P.modulus ∣ w)
    (hw : w ∈ degreeLT (ZMod p) (k - ν)) : P.cofactor ψ (h + w) = P.cofactor ψ h := by
  have split (h : (ZMod p)[X]) : P.cofactor ψ h =
      𝔼 f ∼ randomPoly (ZMod p) k, e (∑ z ∈ I, (P.R z).eval ((f + h).eval z)) *
        ∏ z ∈ I, if P.modulus.eval z = 0 then e (-(P.R z).eval ((f + h).eval z)) * derivatives ψ h z (f.eval z)
          else e (-(P.R z - P.S z).eval (f.eval z)) := by
    refine (productMean_eq_mean ..).trans (mean_congr fun f _ => ?_)
    simp only [map_sum_eq_prod, ← prod_mul_distrib]
    exact prod_congr rfl fun z _ => by split_ifs <;> simp [← mul_assoc, e_mul_e_neg]
  rw [split, split]
  refine mean_congr fun f hf => ?_
  rw [← add_assoc, sum_eval_add_eq P.orthogonal_R (Submodule.add_mem _ (mem_support_randomPoly.1 hf) hh) dvd hw]
  obtain ⟨g, rfl⟩ := dvd
  exact congrArg _ (prod_congr rfl fun z _ => by split_ifs with root <;> simp [derivatives, root])

variable (setting : Setting I Z d k) (P : Pair I Z d k (k / 200))

theorem Setting.term_relation (hh : h ∈ (directions Z k).support) : (setting.relation P h).term (derivatives ψ h) =
    P.cofactor ψ h * ∏ z ∈ I with P.modulus.eval z ≠ 0, P.response ψ z (h.eval z) := by
  simp only [Relation.term, Pair.cofactor, productMean_eq_mean, ← cex_mul_const, prod_filter, ← prod_mul_distrib,
    setting.relation_poly P hh, setting.relation_modulus P hh]
  refine mean_congr fun f _ => prod_congr rfl fun z _ => ?_
  by_cases root : P.modulus.eval z = 0
  · simp [root]
  rw [ite_eq_right root, ite_eq_right root, ite_eq_left root, P.corr_delta, P.eval_delta, mul_assoc, mul_comm, ← map_add_eq_mul,
    ← map_add_eq_mul]
  congr 2
  ring

/-- If a pair's term has a large average, there are linear terms `ξ` that form a linear relation, and with which
almost all the functions correlate with the phases of `R`. -/
theorem Setting.exists_linear_terms (hψ : ∀ z x, ‖ψ z x‖ ≤ 1) {η : ℝ} (hη : 0 ≤ η)
    (large : 2 ^ #I * η ^ (k / 40 + 1) < ‖𝔼 h ∼ directions Z k, (setting.relation P h).term (derivatives ψ h)‖) :
    ∃ ξ, Orthogonal I ξ (Z * P.modulus) (k - k / 200) ∧
      #{z ∈ I | P.modulus.eval z ≠ 0 ∧ ‖corr (ψ z) (P.R z + monomial 1 (ξ z))‖ < η} ≤ k / 40 := by
  have hk := setting.large
  have deg : (Z * P.modulus).natDegree ≤ k / 8 + k / 200 :=
    natDegree_mul_le.trans (Nat.add_le_add setting.natDegree_eq.le P.modulus_le)
  set μ := randomMultiple (Z * P.modulus) (k - k / 200 - (Z * P.modulus).natDegree)
  set coset := fun h : (ZMod p)[X] => 𝔼 w ∼ μ, ∏ z ∈ I with P.modulus.eval z ≠ 0, P.response ψ z (h.eval z + w.eval z)
  have subcode (w) (hw : w ∈ μ.support) : w ∈ (directions Z k).support :=
    setting.mem_directions.2 ⟨dvd_of_mul_right_dvd (dvd_of_mem_randomMultiple hw),
      mem_degreeLT_of_mem_randomMultiple hw (by omega)⟩
  have average : 𝔼 h ∼ directions Z k, (setting.relation P h).term (derivatives ψ h) =
      𝔼 h ∼ directions Z k, P.cofactor ψ h * coset h := by
    rw [← cex_const μ (Law.cex _ _), directions, ← mean_congr fun w hw => mean_add_multiple (subcode w hw) _,
      cex_comm]
    refine mean_congr fun h hh => (mean_congr fun w hw => ?_).trans (cex_const_mul _ _ _)
    have sum : h + w ∈ (directions Z k).support := by
      obtain ⟨dvd, low⟩ := setting.mem_directions.1 hh
      obtain ⟨dvd', low'⟩ := setting.mem_directions.1 (subcode w hw)
      exact setting.mem_directions.2 ⟨dvd_add dvd dvd', Submodule.add_mem _ low low'⟩
    rw [setting.term_relation P sum, P.cofactor_add (setting.mem_degreeLT hh) (dvd_of_mem_randomMultiple hw)
      (mem_degreeLT_of_mem_randomMultiple hw (by omega))]
    simp only [eval_add]
  obtain ⟨h, best⟩ := (directions Z k).exists_ex_le fun h => ‖P.cofactor ψ h * coset h‖
  rw [norm_mul] at best
  have large : 2 ^ #{z ∈ I | P.modulus.eval z ≠ 0} * η ^ (k / 40 + 1) < ‖coset h‖ :=
    calc _ ≤ 2 ^ #I * η ^ (k / 40 + 1) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (card_filter_le _ _)) (by positivity)
      _ < _ := (average ▸ large).trans_le <| (norm_cex_le _ _).trans <|
          best.trans (mul_le_of_le_one_left (norm_nonneg _) (P.norm_cofactor_le hψ h))
  obtain ⟨ξ, relation, few⟩ := exists_linear_relation
    (fun z hz => by simp [setting.eval_ne z (mem_filter.1 hz).1, (mem_filter.1 hz).2]) (P.sum_fourier_response_le hψ)
    (mul_ne_zero setting.ne_zero P.modulus_ne_zero) hη (by omega) large
  refine ⟨ξ, (relation.of_subset (filter_subset _ _) fun z hz hq => ?_).mono dvd_rfl (by omega),
    (card_le_card fun z hz => ?_).trans (Nat.le_of_lt_succ few)⟩
  · exact mem_filter.2 ⟨hz, ne_zero_of_dvd_ne_zero hq (eval_dvd (dvd_mul_left _ _))⟩
  · simp only [mem_filter] at hz ⊢
    exact ⟨⟨hz.1, hz.2.1⟩, (P.fourier_response_le hψ z _).1.trans_lt hz.2.2⟩

end ShamirLeakage.Inverse
